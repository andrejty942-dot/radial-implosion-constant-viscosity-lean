module

public import RadialImplosion.CenterProfile
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section

open scoped ContDiff

namespace RadialImplosion

variable [ProfileNormalization]

noncomputable section

/-- The shooting coordinates of a radial profile at a positive radius. -/
def profileState (R V : ℝ → ℝ) (r : ℝ) : Fin 3 → ℝ :=
  ![16 * (V r / r), deriv V r, 4 * Real.log (R r)]

/-- The common ODE for profile states, with the radius as independent variable. -/
def profileStateField (θ r : ℝ) (Y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (centerStretch θ)⁻¹ • centerField θ (centerTimeOfRadius θ r) Y

theorem profileStateField_contDiffAt {θ r : ℝ} {Y : Fin 3 → ℝ}
    (hθ : θ ∈ parameterInterval) (hr : 0 < r) (hX : b θ + Y 0 / 16 ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (profileStateField θ)) (r, Y) := by
  have hk := (centerStretch_pos hθ).ne'
  have hstretch : Real.exp (-b θ * Real.log matchS) - 1 / 5 = centerStretch θ := rfl
  have hrad (u : ℝ) : 1 / 5 + centerStretch θ * centerTimeOfRadius θ u = u := by
    unfold centerTimeOfRadius
    field_simp [hk]
    ring
  have hcoord (i : Fin 3) : ContDiffAt ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) => p.2 i) (r, Y) :=
    (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp (r, Y)
      contDiff_snd.contDiffAt
  have hH : ContDiffAt ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) =>
      -(a θ + p.2 1 + 2 * (p.2 0 / 16)) / (b θ + p.2 0 / 16)) (r, Y) := by
    apply ContDiffAt.div
    · fun_prop
    · fun_prop
    · exact hX
  have hscale : ContDiffAt ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) => centerStretch θ / p.1) (r, Y) :=
    contDiffAt_const.div contDiff_fst.contDiffAt hr.ne'
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;>
    (simp only [profileStateField, Function.uncurry, Pi.smul_apply, smul_eq_mul, centerField,
       hstretch, hrad, Matrix.cons_val_zero', Matrix.cons_val_succ']; fun_prop)

/-- The mass and momentum equations determine the derivative of each
shooting coordinate wherever the regular profile system is defined. -/
theorem profileState_hasDerivAt {θ r : ℝ} {R V : ℝ → ℝ}
    (hθ : θ ∈ parameterInterval) (hr : 0 < r) (hRpos : 0 < R r)
    (hX : b θ + V r / r ≠ 0)
    (hR : DifferentiableAt ℝ R r) (hV : DifferentiableAt ℝ V r)
    (hW : DifferentiableAt ℝ (deriv V) r)
    (hmass : normalizedMassResidual θ R V r = 0)
    (hmomentum : normalizedMomentumResidual θ R V r = 0) :
    HasDerivAt (profileState R V) (profileStateField θ r (profileState R V r)) r := by
  let q := V r / r
  let W := deriv V r
  let E := R r
  let H := -(a θ + W + 2 * q) / (b θ + q)
  let K := (1 - b θ) * q + (b θ + q) * W
  let G := r ^ 2 * Real.exp ((1 - θ) * Real.log E) * K +
    Real.exp ((gamma - θ) * Real.log E) * H
  have hE : 0 < E := hRpos
  have he : epsilon ≠ 0 := epsilon_pos.ne'
  have hmass' : (b θ * r + r * q) * deriv R r + E * (a θ + W + 2 * q) = 0 := by
    have hq : r * q = V r := mul_div_cancel₀ _ hr.ne'
    rw [hq]
    convert hmass using 1
    unfold normalizedMassResidual q W E
    ring
  have hℓ : deriv R r / E = H / r := by
    apply (eq_div_iff hr.ne').mpr
    symm
    apply (div_eq_iff (show b θ + q ≠ 0 from hX)).mpr
    change -(a θ + W + 2 * q) = (deriv R r / E * r) * (b θ + q)
    field_simp [hE.ne']
    linear_combination -hmass'
  have hR' : deriv R r = E * (H / r) := by
    exact (div_eq_iff hE.ne').mp hℓ |>.trans (mul_comm _ _)
  have hpow (p : ℝ) : Real.exp (p * Real.log E) = E ^ p := by
    rw [Real.rpow_def_of_pos hE, mul_comm]
  have hpress : E ^ (gamma - 2) * E = E ^ (gamma - 1) := by
    rw [← Real.rpow_add_one hE.ne', show gamma - 2 + 1 = gamma - 1 by ring]
  have hm : r * K + E ^ (gamma - 1) * (H / r) = epsilon * (2 * E ^ (θ - 1) *
      (deriv (deriv V) r + 2 * W / r - 2 * q / r + θ * (H / r) * W)) := by
    unfold normalizedMomentumResidual profileViscosity at hmomentum
    rw [hR', ← show E = R r from rfl] at hmomentum
    have hdiv : θ * (E * (H / r)) / E = θ * (H / r) := by field_simp [hE.ne']
    rw [hdiv] at hmomentum
    have hq : V r = r * q := (mul_div_cancel₀ _ hr.ne').symm
    rw [hq] at hmomentum
    have hpress' : E ^ (gamma - 2) * (E * (H / r)) = E ^ (gamma - 1) * (H / r) := by
      rw [← mul_assoc, hpress]
    rw [hpress'] at hmomentum
    dsimp only [K]
    field_simp [hr.ne'] at hmomentum ⊢
    linear_combination hmomentum
  have hpowSum : E ^ (1 - θ) * E ^ (gamma - 1) = E ^ (gamma - θ) := by
    rw [← Real.rpow_add hE, show 1 - θ + (gamma - 1) = gamma - θ by ring]
  have hpowInv : E ^ (1 - θ) * E ^ (θ - 1) = 1 := by
    rw [← Real.rpow_add hE, show 1 - θ + (θ - 1) = 0 by ring, Real.rpow_zero]
  have hG : G = 2 * epsilon * (r * deriv (deriv V) r + 2 * (W - q) + θ * H * W) := calc
    G = r * E ^ (1 - θ) * (r * K + E ^ (gamma - 1) * (H / r)) := by
      dsimp only [G]
      rw [hpow, hpow, ← hpowSum]
      field_simp [hr.ne']
    _ = _ := by
      rw [hm]
      have ha : r * E ^ (1 - θ) * (epsilon * (2 * E ^ (θ - 1) *
          (deriv (deriv V) r + 2 * W / r - 2 * q / r + θ * (H / r) * W))) =
          r * (E ^ (1 - θ) * E ^ (θ - 1)) * (2 * epsilon) *
            (deriv (deriv V) r + 2 * W / r - 2 * q / r + θ * (H / r) * W) := by ring
      rw [ha, hpowInv]
      field_simp [hr.ne']
      ring
  have hdW : deriv (deriv V) r = (G / (2 * epsilon) - 2 * (W - q) - θ * H * W) / r := by
    rw [hG]
    field_simp [he, hr.ne']
    ring
  let k := centerStretch θ
  have hk := (centerStretch_pos hθ).ne'
  have hk' : k ≠ 0 := hk
  have hrad : 1 / 5 + k * centerTimeOfRadius θ r = r := by
    dsimp [k, centerTimeOfRadius]
    field_simp [hk]
    ring
  have hq : HasDerivAt (fun y => V y / y) ((W - q) / r) r := by
    apply (hV.hasDerivAt.fun_div (hasDerivAt_id r) hr.ne').congr_deriv
    dsimp [q, W]
    field_simp [hr.ne']
  have hlog : HasDerivAt (fun y => Real.log (R y)) (H / r) r := by
    apply ((Real.hasDerivAt_log hE.ne').comp r hR.hasDerivAt).congr_deriv
    rw [← hℓ]
    ring
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · apply (hq.const_mul 16).congr_deriv
    change 16 * ((W - q) / r) = k⁻¹ * (16 * (W - 16 * q / 16) *
      (k / (1 / 5 + k * centerTimeOfRadius θ r)))
    rw [hrad]
    field_simp [hk', hr.ne']
  · apply hW.hasDerivAt.congr_deriv
    rw [hdW]
    unfold profileStateField centerField profileState
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.head_cons,
      Matrix.tail_cons, mul_div_cancel_left₀ _ (by norm_num : (16 : ℝ) ≠ 0),
      mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
    change (G / (2 * epsilon) - 2 * (W - q) - θ * H * W) / r =
      k⁻¹ * ((((1 / 5 + k * centerTimeOfRadius θ r) ^ 2 * Real.exp ((1 - θ) * Real.log E) * K +
        Real.exp ((gamma - θ) * Real.log E) * H) / (2 * epsilon) - 2 * (W - q) - θ * H * W) *
        (k / (1 / 5 + k * centerTimeOfRadius θ r)))
    rw [hrad]
    change _ = k⁻¹ * ((G / (2 * epsilon) - 2 * (W - q) - θ * H * W) * (k / r))
    field_simp [hk', hr.ne']
  · apply (hlog.const_mul 4).congr_deriv
    unfold profileStateField centerField profileState
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, mul_div_cancel_left₀ _ (by norm_num : (16 : ℝ) ≠ 0)]
    change 4 * (H / r) = k⁻¹ * (4 * H * (k / (1 / 5 + k * centerTimeOfRadius θ r)))
    rw [hrad]
    field_simp [hk', hr.ne']

end

end RadialImplosion
