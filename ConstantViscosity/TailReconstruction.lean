import ConstantViscosity.TailCancellation
import Mathlib.Analysis.Calculus.MeanValue

open RadialImplosion Set
open scoped ContDiff

namespace ConstantViscosity

noncomputable section

attribute [local irreducible] tailPoly

def tailSeed (p : Parameter) : C(Icc (0 : ℝ) tailH, ℝ) where
  toFun := rpsEval (tailPoly p 28).2.2 ∘ Subtype.val
  continuous_toFun := (RealTaylorSeries.eval_smooth (tailPoly p 28).2.2).continuous.comp
    continuous_subtype_val

theorem tailSeed_speed_eq (p : Parameter) {s : ℝ} (hs : s ∈ Icc 0 tailH) :
    tailArcSpeed tailH_pos.le (p 2) (tailSeed p) s = rpsEval (tailPoly p 28).2.1 s := by
  let w := (tailSeed p) ∘ projIcc 0 tailH tailH_pos.le
  let ψ := rpsEval (tailPoly p 28).2.1
  let v := tailArcSpeed tailH_pos.le (p 2) (tailSeed p)
  have hw : Continuous w := (tailSeed p).continuous.comp continuous_projIcc
  have hv₀ : v 0 = p 2 := tailSpeed_zero _ _
  have hψ₀ : ψ 0 = p 2 := (tailPolynomial_traces p).2
  have hdiff (r : ℝ) (hr : r ∈ Icc 0 tailH) :
      HasDerivWithinAt (v - ψ) 0 (Icc 0 tailH) r := by
    have hv : HasDerivAt v (w r) r := tailSpeed_hasDerivAt hw
    have hψ : HasDerivAt ψ (rpsEval (tailPoly p 28).2.2 r) r :=
      tailPolynomial_speed_hasDerivAt p r
    have hw' : w r = rpsEval (tailPoly p 28).2.2 r := by
      change rpsEval (tailPoly p 28).2.2 ((projIcc 0 tailH tailH_pos.le r : Icc 0 tailH) : ℝ) = _
      rw [projIcc_of_mem tailH_pos.le hr]
    exact ((hv.sub hψ).congr_deriv (by rw [hw', sub_self])).hasDerivWithinAt
  have h := (convex_Icc (0 : ℝ) tailH).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff (fun _ _ => norm_zero.le) ⟨le_rfl, tailH_pos.le⟩ hs
  have hnorm : ‖v s - ψ s‖ ≤ 0 := by
    simpa only [Pi.sub_apply, hv₀, hψ₀, sub_self, sub_zero, zero_mul] using h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

/-- Integrating the certified scalar mass residual controls the difference
between the polynomial log density and the exact reconstruction. -/
theorem tailSeed_log_error {p : Parameter} (hp : p ∈ tailBox)
    (hD : ∀ s ∈ Icc 0 tailH,
      0 < tailMassDenominator 0 (tailArcSpeed tailH_pos.le (p 2) (tailSeed p)) s)
    {s : ℝ} (hs : s ∈ Icc 0 tailH) :
    |rpsEval (tailPoly p 28).1 s - tailArcLog tailH_pos.le 0 (p 1) (p 2) (tailSeed p) s| ≤
      s * (TailStartVerification.tailDefectBudget 0 : ℝ) := by
  let ℓ := rpsEval (tailPoly p 28).1
  let ψ := rpsEval (tailPoly p 28).2.1
  let w := rpsEval (tailPoly p 28).2.2
  let ψr := tailArcSpeed tailH_pos.le (p 2) (tailSeed p)
  let ℓr := tailArcLog tailH_pos.le 0 (p 1) (p 2) (tailSeed p)
  let W := (tailSeed p) ∘ projIcc 0 tailH tailH_pos.le
  have hW : Continuous W := (tailSeed p).continuous.comp continuous_projIcc
  have hW_eq (r : ℝ) (hr : r ∈ Icc 0 tailH) : W r = w r := by
    change rpsEval (tailPoly p 28).2.2 ((projIcc 0 tailH tailH_pos.le r : Icc 0 tailH) : ℝ) = _
    rw [projIcc_of_mem tailH_pos.le hr]
  have hψr (r : ℝ) : HasDerivAt ψr (W r) r := tailSpeed_hasDerivAt hW
  have hψc : Continuous ψr := continuous_iff_continuousAt.mpr fun r => (hψr r).continuousAt
  have hb : b 0 ≠ 0 := by norm_num [b_zero]
  have hℓ₀ : ℓ 0 = 0 := (tailPolynomial_traces p).1
  have hr₀ : ℓr 0 = 0 := by simp [ℓr, tailArcLog]
  have hℓr (r : ℝ) (hr : r ∈ Icc 0 tailH) :
      HasDerivAt ℓr (tailF 0 r (ψ r) (w r)) r := by
    have hψ_eq : ψr r = ψ r := tailSeed_speed_eq p hr
    rw [← hψ_eq, ← hW_eq r hr]
    exact (tailLogDensity_hasDerivAt (logA := p 1) hr.1 hψc hb (fun z hz =>
      (hD z ⟨hz.1, hz.2.trans hr.2⟩).ne') (hψr r)).sub_const (p 1)
  have hdiff (r : ℝ) (hr : r ∈ Icc 0 tailH) :
      HasDerivWithinAt (ℓ - ℓr) (deriv ℓ r - tailF 0 r (ψ r) (w r)) (Icc 0 tailH) r := by
    have hℓd : HasDerivAt ℓ (deriv ℓ r) r :=
      ((RealTaylorSeries.eval_smooth (tailPoly p 28).1).differentiable (by simp) r).hasDerivAt
    exact (hℓd.sub (hℓr r hr)).hasDerivWithinAt
  have h := (convex_Icc (0 : ℝ) tailH).norm_image_sub_le_of_norm_hasDerivWithin_le hdiff
    (fun r hr => by
      rw [Real.norm_eq_abs]
      change |deriv (rpsEval (tailPoly p 28).1) r -
        tailF 0 r (rpsEval (tailPoly p 28).2.1 r) (rpsEval (tailPoly p 28).2.2 r)| ≤ _
      rw [← TailStartVerification.tailPolynomialResidual_mass]
      exact tailPolynomialResidual_le hp 0 hr) ⟨le_rfl, tailH_pos.le⟩ hs
  simpa only [Real.norm_eq_abs, Pi.sub_apply, hℓ₀, hr₀, sub_self, sub_zero,
    abs_of_nonneg hs.1, mul_comm] using h

/-- The two differential residual bounds give the defect of the polynomial
seed in the fixed-point equation once the log-density derivative is bounded. -/
theorem tailSeed_defect {p : Parameter} (hp : p ∈ tailBox) {L : ℝ} (hL : 0 ≤ L)
    (hD : ∀ s ∈ Icc 0 tailH,
      0 < tailMassDenominator 0 (tailArcSpeed tailH_pos.le (p 2) (tailSeed p)) s)
    (hForce : ∀ s ∈ Icc 0 tailH,
      let _ : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
      let ψ := rpsEval (tailPoly p 28).2.1 s
      let w := rpsEval (tailPoly p 28).2.2 s
      let ℓ := rpsEval (tailPoly p 28).1 s
      let ℓr := tailArcLog tailH_pos.le 0 (p 1) (p 2) (tailSeed p) s
      |tailRelativeForce 0 (p 1) s ℓ ψ w - tailRelativeForce 0 (p 1) s ℓr ψ w| ≤ L * |ℓ - ℓr|)
    {s : ℝ} (hs : s ∈ Icc 0 tailH) :
    let _ : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
    let W := rpsEval (tailPoly p 28).2.2
    |(s ^ 2 * deriv W s / tailStiffness 0 (p 1) + W s) -
        tailNonlinearValue tailH_pos.le 0 (p 1) (p 2) (tailSeed p) s| ≤
      (TailStartVerification.tailDefectBudget 1 : ℝ) +
        L * tailH * (TailStartVerification.tailDefectBudget 0 : ℝ) := by
  let _ : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
  let ψ := rpsEval (tailPoly p 28).2.1 s
  let W := rpsEval (tailPoly p 28).2.2
  let ℓ := rpsEval (tailPoly p 28).1 s
  let ℓr := tailArcLog tailH_pos.le 0 (p 1) (p 2) (tailSeed p) s
  let f := s ^ 2 * deriv W s / tailStiffness 0 (p 1) + W s
  let g := tailRelativeForce 0 (p 1) s ℓ ψ (W s)
  let h := tailRelativeForce 0 (p 1) s ℓr ψ (W s)
  have heq : tailNonlinearValue tailH_pos.le 0 (p 1) (p 2) (tailSeed p) s = h := by
    unfold tailNonlinearValue
    rw [tailSeed_speed_eq p hs]
    change tailRelativeForce 0 (p 1) s ℓr ψ
      (W ((projIcc 0 tailH tailH_pos.le s : Icc 0 tailH) : ℝ)) = _
    rw [projIcc_of_mem tailH_pos.le hs]
  have hM : |f - g| ≤ (TailStartVerification.tailDefectBudget 1 : ℝ) := by
    simpa only [TailStartVerification.tailPolynomialResidual_momentum p rfl s] using
      tailPolynomialResidual_le hp 1 hs
  have he : 0 ≤ (TailStartVerification.tailDefectBudget 0 : ℝ) := by
    norm_num [TailStartVerification.tailDefectBudget]
  have hlog := tailSeed_log_error hp hD hs
  have hpert : |g - h| ≤ L * tailH * (TailStartVerification.tailDefectBudget 0 : ℝ) := by
    refine (hForce s hs).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlog.trans (mul_le_mul_of_nonneg_right hs.2 he)) hL
  change |f - _| ≤ _
  rw [heq, ← sub_add_sub_cancel f g h]
  exact (abs_add_le _ _).trans (add_le_add hM hpert)

end

end ConstantViscosity
