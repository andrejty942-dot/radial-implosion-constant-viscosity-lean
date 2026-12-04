module

public import RadialImplosion.Profile
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped Topology

namespace RadialImplosion

variable [ProfileNormalization]

noncomputable section

def centerStretch (θ : ℝ) : ℝ := Real.exp (-b θ * Real.log matchS) - 1 / 5

def centerTimeOfRadius (θ ξ : ℝ) : ℝ := (ξ - 1 / 5) / centerStretch θ

def centerProfileDensity (θ : ℝ) (Y : ℝ → Fin 3 → ℝ) (ξ : ℝ) : ℝ :=
  Real.exp (Y (centerTimeOfRadius θ ξ) 2 / 4)

def centerProfileSpeed (θ : ℝ) (Y : ℝ → Fin 3 → ℝ) (ξ : ℝ) : ℝ :=
  ξ * (Y (centerTimeOfRadius θ ξ) 0 / 16)

theorem centerStretch_pos {θ : ℝ} (hθ : θ ∈ parameterInterval) : 0 < centerStretch θ := by
  have hb : 0 < b θ := by linarith [(scale_bounds hθ).2.2.1]
  have hlog : Real.log matchS < 0 := Real.log_neg (by norm_num [matchS]) (by norm_num [matchS])
  have he := Real.one_lt_exp_iff.mpr (mul_pos_of_neg_of_neg (neg_neg_of_pos hb) hlog)
  unfold centerStretch
  linarith

/-- The radial state identities used by both the regular center and the
center shooting mesh imply the normalized profile equations. -/
theorem profile_equations_of_center_state {θ ξ : ℝ} {q W ℓ : ℝ → ℝ}
    (hξ : 0 < ξ) (hX : b θ + q ξ ≠ 0)
    (hℓ : HasDerivAt ℓ ((-(a θ + W ξ + 2 * q ξ) / (b θ + q ξ)) / ξ) ξ)
    (hW :
      let H := -(a θ + W ξ + 2 * q ξ) / (b θ + q ξ)
      let K := (1 - b θ) * q ξ + (b θ + q ξ) * W ξ
      let G := ξ ^ 2 * Real.exp ((1 - θ) * ℓ ξ) * K + Real.exp ((gamma - θ) * ℓ ξ) * H
      HasDerivAt W ((G / (2 * epsilon) - 2 * (W ξ - q ξ) - θ * H * W ξ) / ξ) ξ)
    (hnear : deriv (fun r => r * q r) =ᶠ[𝓝 ξ] W) :
    normalizedMassResidual θ (fun r => Real.exp (ℓ r)) (fun r => r * q r) ξ = 0 ∧
    normalizedMomentumResidual θ (fun r => Real.exp (ℓ r)) (fun r => r * q r) ξ = 0 := by
  let H := -(a θ + W ξ + 2 * q ξ) / (b θ + q ξ)
  let E := Real.exp (ℓ ξ)
  let R (r : ℝ) := Real.exp (ℓ r)
  let V (r : ℝ) := r * q r
  let K := (1 - b θ) * q ξ + (b θ + q ξ) * W ξ
  let G := ξ ^ 2 * Real.exp ((1 - θ) * ℓ ξ) * K + Real.exp ((gamma - θ) * ℓ ξ) * H
  let J := G / (2 * epsilon) - 2 * (W ξ - q ξ) - θ * H * W ξ
  have hR : deriv R ξ = E * (H / ξ) := hℓ.exp.deriv
  have hV₂ : deriv (deriv V) ξ = J / ξ := (hW.congr_of_eventuallyEq hnear).deriv
  have hV₁ : deriv V ξ = W ξ := hnear.self_of_nhds
  have hE : 0 < E := Real.exp_pos _
  constructor
  · change normalizedMassResidual θ R V ξ = 0
    unfold normalizedMassResidual
    rw [hR, hV₁]
    change (b θ * ξ + ξ * q ξ) * (E * (H / ξ)) + E * (a θ + W ξ + 2 * (ξ * q ξ) / ξ) = 0
    have hH : (b θ + q ξ) * H = -(a θ + W ξ + 2 * q ξ) := by
      unfold H
      rw [mul_comm, div_mul_cancel₀ _ hX]
    calc
      _ = E * ((b θ + q ξ) * H + (a θ + W ξ + 2 * q ξ)) := by
        field_simp [hξ.ne']
      _ = 0 := by rw [hH, neg_add_cancel, mul_zero]
  · change normalizedMomentumResidual θ R V ξ = 0
    unfold normalizedMomentumResidual profileViscosity
    rw [hR, hV₁, hV₂]
    simp only [Real.rpow_eq_pow]
    change (1 - b θ) * (ξ * q ξ) + (b θ * ξ + ξ * q ξ) * W ξ +
      E ^ (gamma - 2) * (E * (H / ξ)) - epsilon *
      (2 * E ^ (θ - 1) * (J / ξ + 2 * W ξ / ξ - 2 * (ξ * q ξ) / ξ ^ 2 +
      θ * (E * (H / ξ)) / E * W ξ)) = 0
    have hvis : J / ξ + 2 * W ξ / ξ - 2 * (ξ * q ξ) / ξ ^ 2 +
        θ * (E * (H / ξ)) / E * W ξ = G / (2 * epsilon * ξ) := by
      have hε : epsilon ≠ 0 := epsilon_pos.ne'
      unfold J
      field_simp [hE.ne', hξ.ne', hε] <;> ring
    have hpow (p : ℝ) : Real.exp (p * ℓ ξ) = E ^ p := by
      unfold E
      rw [mul_comm, ← Real.exp_mul]
    have hP : E ^ (gamma - 2) * E = E ^ (gamma - 1) := by
      rw [← Real.rpow_add_one hE.ne', show gamma - 2 + 1 = gamma - 1 by ring]
    have h₁ : E ^ (θ - 1) * E ^ (1 - θ) = 1 := by
      rw [← Real.rpow_add hE, show θ - 1 + (1 - θ) = 0 by ring, Real.rpow_zero]
    have h₂ : E ^ (θ - 1) * E ^ (gamma - θ) = E ^ (gamma - 1) := by
      rw [← Real.rpow_add hE, show θ - 1 + (gamma - θ) = gamma - 1 by ring]
    have hprod : E ^ (θ - 1) * G = ξ ^ 2 * K + E ^ (gamma - 1) * H := by
      unfold G
      rw [hpow, hpow]
      calc
        _ = ξ ^ 2 * (E ^ (θ - 1) * E ^ (1 - θ)) * K +
            (E ^ (θ - 1) * E ^ (gamma - θ)) * H := by ring
        _ = _ := by rw [h₁, h₂, mul_one]
    rw [hvis]
    have hε : epsilon ≠ 0 := epsilon_pos.ne'
    calc
      _ = ξ * K + E ^ (gamma - 1) * (H / ξ) - E ^ (θ - 1) * G / ξ := by
        unfold K
        rw [← hP]
        field_simp [hξ.ne', hε] <;> ring
      _ = 0 := by
        rw [hprod]
        field_simp [hξ.ne'] <;> ring

/-- The actual field used on the center mesh yields the two viscous
profile equations after undoing the affine change of radius and state. -/
theorem centerProfile_equations {θ ξ : ℝ} {Y : ℝ → Fin 3 → ℝ} {S : Set ℝ}
    (hθ : θ ∈ parameterInterval) (hS : IsOpen S) (hξ : 0 < ξ)
    (hx : centerTimeOfRadius θ ξ ∈ S)
    (hY : ∀ x ∈ S, HasDerivAt Y (centerField θ x (Y x)) x)
    (hX : b θ + Y (centerTimeOfRadius θ ξ) 0 / 16 ≠ 0) :
    normalizedMassResidual θ (centerProfileDensity θ Y) (centerProfileSpeed θ Y) ξ = 0 ∧
    normalizedMomentumResidual θ (centerProfileDensity θ Y) (centerProfileSpeed θ Y) ξ = 0 := by
  let k := centerStretch θ
  let x := centerTimeOfRadius θ
  let q (r : ℝ) := Y (x r) 0 / 16
  let W (r : ℝ) := Y (x r) 1
  let ℓ (r : ℝ) := Y (x r) 2 / 4
  let H := -(a θ + W ξ + 2 * q ξ) / (b θ + q ξ)
  let V := centerProfileSpeed θ Y
  have hk : k ≠ 0 := (centerStretch_pos hθ).ne'
  have hxDer (r : ℝ) : HasDerivAt x (1 / k) r := by
    change HasDerivAt (fun u : ℝ => (u - 1 / 5) / k) (1 / k) r
    simpa only [id_eq] using ((hasDerivAt_id r).sub_const (1 / 5)).div_const k
  have hradius (r : ℝ) : 1 / 5 + k * x r = r := by
    change 1 / 5 + k * ((r - 1 / 5) / k) = r
    field_simp [hk] <;> ring
  have hcoord (r : ℝ) (hr : x r ∈ S) (j : Fin 3) :
      HasDerivAt (fun u => Y (x u) j) (centerField θ (x r) (Y (x r)) j * (1 / k)) r :=
    (hasDerivAt_pi.mp (hY (x r) hr) j).comp r (hxDer r)
  have hV (r : ℝ) (hr : 0 < r) (hs : x r ∈ S) : HasDerivAt V (W r) r := by
    have hq := (hcoord r hs 0).div_const 16
    have hq' : HasDerivAt q ((W r - q r) / r) r := by
      apply hq.congr_deriv
      unfold centerField
      change 16 * (W r - q r) * (k / (1 / 5 + k * x r)) * (1 / k) / 16 = _
      rw [hradius]
      field_simp [hk, hr.ne']
    apply ((hasDerivAt_id r).mul hq').congr_deriv
    change 1 * q r + r * ((W r - q r) / r) = W r
    field_simp [hr.ne'] <;> ring
  have hℓ : HasDerivAt ℓ (H / ξ) ξ := by
    apply ((hcoord ξ hx 2).div_const 4).congr_deriv
    unfold centerField
    change 4 * H * (k / (1 / 5 + k * x ξ)) * (1 / k) / 4 = _
    rw [hradius]
    field_simp [hk, hξ.ne']
  let K := (1 - b θ) * q ξ + (b θ + q ξ) * W ξ
  let G := ξ ^ 2 * Real.exp ((1 - θ) * ℓ ξ) * K + Real.exp ((gamma - θ) * ℓ ξ) * H
  let J := G / (2 * epsilon) - 2 * (W ξ - q ξ) - θ * H * W ξ
  have hW : HasDerivAt W (J / ξ) ξ := by
    apply (hcoord ξ hx 1).congr_deriv
    unfold centerField
    change (( ((1 / 5 + k * x ξ) ^ 2 * Real.exp ((1 - θ) * ℓ ξ) * K +
      Real.exp ((gamma - θ) * ℓ ξ) * H) / (2 * epsilon) -
      2 * (W ξ - q ξ) - θ * H * W ξ) * (k / (1 / 5 + k * x ξ))) * (1 / k) = J / ξ
    rw [hradius]
    change J * (k / ξ) * (1 / k) = J / ξ
    field_simp [hk, hξ.ne']
  have hnear : deriv V =ᶠ[𝓝 ξ] W := by
    have hc : Continuous x := (continuous_id.sub continuous_const).div_const k
    filter_upwards [hc.continuousAt.eventually (hS.mem_nhds hx), eventually_gt_nhds hξ] with r hs hr
    exact (hV r hr hs).deriv
  exact profile_equations_of_center_state hξ hX hℓ hW hnear

end

end RadialImplosion
