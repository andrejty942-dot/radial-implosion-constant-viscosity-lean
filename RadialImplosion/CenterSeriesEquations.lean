module

public import RadialImplosion.CenterProfile
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped Topology

namespace RadialImplosion

noncomputable section

def centerSeriesJc (c κ v S : ℝ) : ℝ :=
  c * (1 + c) - 2 * κ * v + κ * S + v * S - 2 * v ^ 2

variable [ProfileNormalization]

def centerSeriesEc (θ c κ lam v S ℓ : ℝ) : ℝ :=
  lam - ((1 / (2 * epsilon) : ℝ) * Real.exp ((gamma - θ) * ℓ) - θ * (c + S - 2 * v)) /
    (κ + v)

/-- The forcing term in the Appendix A series equation is the momentum
forcing in the center profile equation after `q=c+v`, `W=c+S-2v`, and
`H=-S/(κ+v)`. -/
theorem centerSeries_force_identity {θ c κ lam v S ℓ z : ℝ}
    (hκ : κ = b θ + c) (hc : 1 - b θ + c = 0)
    (hden : κ + v ≠ 0) :
    (1 / (2 * epsilon) : ℝ) * z * Real.exp ((1 - θ) * ℓ) * centerSeriesJc c κ v S +
        (centerSeriesEc θ c κ lam v S ℓ - lam) * S =
      (z * Real.exp ((1 - θ) * ℓ) *
          ((1 - b θ) * (c + v) + (b θ + (c + v)) * (c + S - 2 * v)) +
        Real.exp ((gamma - θ) * ℓ) * (-S / (κ + v))) / (2 * epsilon) -
        θ * (-S / (κ + v)) * (c + S - 2 * v) := by
  have hJ : (1 - b θ) * (c + v) + (b θ + (c + v)) * (c + S - 2 * v) =
      centerSeriesJc c κ v S := by
    rw [hκ]
    dsimp [centerSeriesJc]
    calc
      _ = c * (1 + c) - 2 * (b θ + c) * v + (b θ + c) * S + v * S -
          2 * v ^ 2 + (1 - b θ + c) * v := by ring
      _ = _ := by rw [hc]; ring
  unfold centerSeriesEc
  rw [hJ]
  field_simp [hden, epsilon_pos.ne']
  <;> ring

def centerSeriesDecay (θ : ℝ) : ℝ :=
  (1 / (2 * epsilon) - θ * centerSlope θ) / centerTransport θ

/-- The three regular equations in (z=\xi^2) give the original viscous
profile equations at every positive radius in the interval of existence. -/
theorem centerSeries_profile_equations {θ ξ : ℝ} {v S ℓ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hξ : 0 < ξ) (hξI : ξ ^ 2 ∈ I)
    (hden : centerTransport θ + v (ξ ^ 2) ≠ 0)
    (hv : DifferentiableOn ℝ v I) (hS : DifferentiableOn ℝ S I)
    (hℓ : DifferentiableOn ℝ ℓ I)
    (hvEq : ∀ z ∈ I, 2 * z * deriv v z + 3 * v z = S z)
    (hℓEq : ∀ z ∈ I, 2 * z * deriv ℓ z = -S z / (centerTransport θ + v z))
    (hSEq : ∀ z ∈ I, 2 * z * deriv S z + centerSeriesDecay θ * S z =
      (1 / (2 * epsilon)) * z * Real.exp ((1 - θ) * ℓ z) *
        centerSeriesJc (centerSlope θ) (centerTransport θ) (v z) (S z) +
      centerSeriesEc θ (centerSlope θ) (centerTransport θ) (centerSeriesDecay θ)
        (v z) (S z) (ℓ z) * S z) :
    normalizedMassResidual θ (fun r => Real.exp (ℓ (r ^ 2)))
      (fun r => r * (centerSlope θ + v (r ^ 2))) ξ = 0 ∧
    normalizedMomentumResidual θ (fun r => Real.exp (ℓ (r ^ 2)))
      (fun r => r * (centerSlope θ + v (r ^ 2))) ξ = 0 := by
  let c := centerSlope θ
  let κ := centerTransport θ
  let q (r : ℝ) := c + v (r ^ 2)
  let W (r : ℝ) := c + S (r ^ 2) - 2 * v (r ^ 2)
  let e (r : ℝ) := ℓ (r ^ 2)
  let H := -(a θ + W ξ + 2 * q ξ) / (b θ + q ξ)
  let K := (1 - b θ) * q ξ + (b θ + q ξ) * W ξ
  let G := ξ ^ 2 * Real.exp ((1 - θ) * e ξ) * K + Real.exp ((gamma - θ) * e ξ) * H
  have hκ : κ = b θ + c := rfl
  have hc : 1 - b θ + c = 0 := by unfold c b centerSlope; ring
  have hsum : a θ + W ξ + 2 * q ξ = S (ξ ^ 2) := by
    dsimp [q, W, c, centerSlope]
    ring
  have hq : b θ + q ξ = κ + v (ξ ^ 2) := by rw [hκ]; dsimp only [q]; ring
  have hH : H = -S (ξ ^ 2) / (κ + v (ξ ^ 2)) := by
    dsimp only [H]
    rw [hsum, hq]
  have hWq (r : ℝ) : W r - q r = S (r ^ 2) - 3 * v (r ^ 2) := by
    dsimp only [W, q]
    ring
  have hchain {f : ℝ → ℝ} {r B : ℝ} (hr : 0 < r) (hrI : r ^ 2 ∈ I)
      (hf : DifferentiableOn ℝ f I) (h : 2 * r ^ 2 * deriv f (r ^ 2) = B) :
      HasDerivAt (fun y => f (y ^ 2)) (B / r) r := by
    have hd := ((hf _ hrI).differentiableAt (hI.mem_nhds hrI)).hasDerivAt
    have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * r) r := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 r
    have hh : HasDerivAt (fun y => f (y ^ 2)) (deriv f (r ^ 2) * (2 * r)) r :=
      hd.comp_of_eq r hp rfl
    apply hh.congr_deriv
    calc
      _ = (2 * r ^ 2 * deriv f (r ^ 2)) / r := by field_simp [hr.ne'] <;> ring
      _ = _ := by rw [h]
  have hdv (r : ℝ) (hr : 0 < r) (hrI : r ^ 2 ∈ I) :
      HasDerivAt (fun y => v (y ^ 2)) ((W r - q r) / r) r :=
    hchain hr hrI hv (by rw [hWq]; linarith only [hvEq (r ^ 2) hrI])
  have hnear : deriv (fun r => r * q r) =ᶠ[𝓝 ξ] W := by
    have hrI : ∀ᶠ r : ℝ in 𝓝 ξ, r ^ 2 ∈ I :=
      (continuous_id.pow 2).continuousAt.eventually (hI.mem_nhds hξI)
    filter_upwards [eventually_gt_nhds hξ, hrI] with r hr hi
    have hD := (((hasDerivAt_id r).fun_mul ((hdv r hr hi).const_add c)).deriv)
    simp only [id_eq, one_mul] at hD
    rw [hD]
    change q r + r * ((W r - q r) / r) = W r
    field_simp [hr.ne'] <;> ring
  have hdℓ : HasDerivAt e (H / ξ) ξ := hchain hξ hξI hℓ (by rw [hH]; exact hℓEq _ hξI)
  have hforce : 2 * ξ ^ 2 * deriv S (ξ ^ 2) = G / (2 * epsilon) - θ * H * W ξ := by
    have hF := centerSeries_force_identity (lam := centerSeriesDecay θ) (z := ξ ^ 2)
      (S := S (ξ ^ 2)) (ℓ := ℓ (ξ ^ 2)) hκ hc hden
    calc
      _ = (1 / (2 * epsilon) : ℝ) * (ξ ^ 2) * Real.exp ((1 - θ) * ℓ (ξ ^ 2)) *
          centerSeriesJc c κ (v (ξ ^ 2)) (S (ξ ^ 2)) +
        (centerSeriesEc θ c κ (centerSeriesDecay θ) (v (ξ ^ 2)) (S (ξ ^ 2)) (ℓ (ξ ^ 2)) -
          centerSeriesDecay θ) * S (ξ ^ 2) := by
            linear_combination hSEq (ξ ^ 2) hξI
      _ = _ := by simpa only [G, K, q, W, e, hH] using hF
  have hW : HasDerivAt W ((G / (2 * epsilon) - 2 * (W ξ - q ξ) - θ * H * W ξ) / ξ) ξ := by
    have hdS := hchain hξ hξI hS hforce
    apply ((hdS.const_add c).fun_sub ((hdv ξ hξ hξI).const_mul 2)).congr_deriv
    field_simp [hξ.ne'] <;> ring
  exact profile_equations_of_center_state hξ (by rw [hq]; exact hden) hdℓ hW hnear

end

end RadialImplosion
