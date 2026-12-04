import ConstantViscosity.AlternateMeshCertificate
import ConstantViscosity.AnnularLocalization
import ConstantViscosity.CenterTaylor
import ConstantViscosity.MatchingDeterminant
import ConstantViscosity.PhysicalTheorems
import ConstantViscosity.ResidualSmoothness
import ConstantViscosity.SecantBounds
import ConstantViscosity.StepDerivativeBounds
import ConstantViscosity.StepSlopeBounds
import ConstantViscosity.TubePositivity

open MeasureTheory Metric RadialImplosion Set
open RadialImplosion.Center
open RadialImplosion.Numeric (canonicalMatchingEquiv)
open scoped BigOperators ContDiff Interval

namespace ConstantViscosity

/-- The strict parameter bounds on the complex disk in the center construction. -/
theorem center_parameter_bounds_strict {e : ℂ}
    (he : ‖e - (centerEpsilonReference : ℂ)‖ ≤ 0.001) :
    ‖centerEta e‖ < 0.931 ∧ 1.54 < (centerDecay e).re := by
  refine ⟨?_, (center_parameter_bounds he).2⟩
  have hc : ‖(centerEpsilonReference : ℂ)‖ = centerEpsilonReference :=
    Complex.norm_of_nonneg (by norm_num [centerEpsilonReference])
  have hsub := norm_sub_norm_le (centerEpsilonReference : ℂ) e
  rw [hc, norm_sub_rev] at hsub
  have hcenter : (0.5387 : ℝ) ≤ centerEpsilonReference := by
    norm_num [centerEpsilonReference]
  have hnorm : (0.5377 : ℝ) ≤ ‖e‖ := by linarith
  unfold centerEta
  rw [norm_inv, norm_mul, Complex.norm_two]
  exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2 * 0.5377)
    (mul_le_mul_of_nonneg_left hnorm (by norm_num))).trans_lt (by norm_num)

/-- The geometric inverse bound for the velocity perturbation at the center. -/
theorem center_inverse_norm_bound {S : CenterSeries} (hS : ‖S‖ ≤ 0.04) :
    ‖centerSeriesInverse (3 / 5) (centerWeightedVelocity S)‖ ≤
      ((3 / 5 : ℝ) - 0.008)⁻¹ ∧ ((3 / 5 : ℝ) - 0.008)⁻¹ < 1.7 := by
  let P := centerSeriesConstant ((3 / 5 : ℂ)⁻¹)
  let z := -(P * centerWeightedVelocity S)
  have hP : ‖P‖ = (5 / 3 : ℝ) := by
    change ‖centerSeriesConstant ((3 / 5 : ℂ)⁻¹)‖ = _
    rw [centerSeriesConstant_norm, norm_inv, norm_div]
    norm_num
  have hz : ‖z‖ ≤ (5 / 3 : ℝ) * 0.008 := by
    change ‖-(P * centerWeightedVelocity S)‖ ≤ _
    rw [norm_neg, ← hP]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (centerWeightedVelocity_norm hS) (norm_nonneg _))
  refine ⟨?_, by norm_num⟩
  change ‖P * Ring.inverse (1 - z)‖ ≤ _
  calc
    _ ≤ ‖P‖ * ‖Ring.inverse (1 - z)‖ := norm_mul_le _ _
    _ ≤ (5 / 3 : ℝ) * (1 - (5 / 3 : ℝ) * 0.008)⁻¹ := by
      rw [hP]
      exact mul_le_mul_of_nonneg_left
        (centerSeries_inverse_one_sub_norm hz (by norm_num)) (by norm_num)
    _ = _ := by norm_num

/-- A strict operator bound on series whose constant coefficient vanishes. -/
theorem center_resolvent_norm_bound {decay : ℂ} (hDecay : 1.54 < decay.re) :
    (2 + decay.re)⁻¹ < (1 : ℝ) / 3.54 ∧
      ∀ (f : CenterSeries) (hf : PowerSeries.coeff 0 (f : PowerSeries ℂ) = 0),
        ‖centerSeriesResolvent hDecay.le f hf‖ ≤ (2 + decay.re)⁻¹ * ‖f‖ := by
  refine ⟨?_, ?_⟩
  · simpa only [one_div] using one_div_lt_one_div_of_lt
      (by norm_num : (0 : ℝ) < 3.54) (show (3.54 : ℝ) < 2 + decay.re by linarith)
  let multiplier (n : ℕ) : ℂ := if n = 0 then 0 else (2 * (n : ℂ) + decay)⁻¹
  have hpos : 0 < 2 + decay.re := by linarith
  have hmultiplier (n : ℕ) : ‖multiplier n‖ ≤ (2 + decay.re)⁻¹ := by
    by_cases hn : n = 0
    · simpa [multiplier, hn] using inv_nonneg.mpr hpos.le
    · simp only [multiplier, ite_eq_right hn, norm_inv]
      apply inv_anti₀ hpos
      have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hreal : 2 + decay.re ≤ (2 * (n : ℂ) + decay).re := by
        simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
          show (2 : ℂ).re = 2 by norm_num, mul_zero, sub_zero]
        linarith
      exact hreal.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  intro f hf
  have heq : centerSeriesResolvent hDecay.le f hf =
      centerSeriesDiagonal multiplier hmultiplier f := by
    apply Subtype.ext
    ext n
    by_cases hn : n = 0
    · subst n
      simp [centerSeriesResolvent, multiplier, hf]
    · simp [centerSeriesResolvent, multiplier, hn, div_eq_mul_inv, mul_comm]
  rw [heq]
  exact centerSeriesDiagonal_norm multiplier hmultiplier f

/-- The normalized exterior density and radii used to prescribe the
annulus in the scaled variables. -/
theorem annular_localization_scaling {α β a r₁ r₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a) (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂) :
    0 < a / α ∧ α * (a / α) = a ∧ 0 < β * r₁ ∧ β * r₁ < β * r₂ ∧
      ∀ z : SpaceTime,
        (radius (dilateSpace β z).2 ≤ β * r₁ ↔ radius z.2 ≤ r₁) ∧
        (β * r₂ ≤ radius (dilateSpace β z).2 ↔ r₂ ≤ radius z.2) ∧
        (radius (dilateSpace β z).2 < β * r₁ ∨ β * r₂ < radius (dilateSpace β z).2 ↔
          radius z.2 < r₁ ∨ r₂ < radius z.2) := by
  have hdensity : α * (a / α) = a := by field_simp
  refine ⟨div_pos ha hα, hdensity, mul_pos hβ hr₁, mul_lt_mul_of_pos_left hr₂ hβ, ?_⟩
  intro z
  simp only [dilateSpace, radius_dilate hβ.le, mul_le_mul_iff_right₀, mul_lt_mul_iff_right₀,
    hβ, true_and]

/-- The order-fourteen Taylor identity in Section 3 on either shooting arc. -/
theorem published_v2_step_taylor (k : ArcKind) (i : Fin k.count)
    {x : ℝ × State} (hx : x ∈ stepInput k i) (j : Fin 3) :
    let y (u : ℝ) := stepCurve k i x u j
    y 1 = (∑ n ∈ Finset.range 15, timeCoefficient (Icc 0 1) 0 y n) +
      ∫ u in (0 : ℝ)..1, 15 * (1 - u) ^ 14 * timeCoefficient (Icc 0 1) u y 15 := by
  intro y
  have hy : ContDiffOn ℝ (14 + 1 : ℕ) y (Icc 0 1) :=
    ((contDiffOn_pi.mp (stepCurve_spec k i hx).2.2.1) j).of_le (by simp)
  have h := short_flow_integral_remainder y 14 hy
  have hcoeff : taylorWithinEval y 14 (Icc 0 1) 0 1 =
      ∑ n ∈ Finset.range 15, timeCoefficient (Icc 0 1) 0 y n := by
    simp [taylorWithinEval, taylorWithin, PolynomialModule.eval_single,
      taylorCoeffWithin, timeCoefficient, div_eq_mul_inv, mul_comm]
  rw [hcoeff, ← intervalIntegral.integral_const_mul] at h
  rw [add_comm, ← sub_eq_iff_eq_add]
  simpa only [timeCoefficient, Nat.cast_ofNat, Nat.reduceAdd, mul_assoc,
    show (14 : ℝ) + 1 = 15 by norm_num] using h

/-- Proposition 4 with the exact center and far-field inputs. The bound uses
the exact dyadic transport certificate, and the zero lies in the three
parameter intervals printed by the main verification run. -/
theorem exists_published_v2_shooting_match :
    ∃ w : Parameter → TailFunctions, ContDiffOn ℝ ∞ w tailBox ∧ ClosedTailProfiles w ∧
      let F : MatchPoint → MatchPoint := matchResidual (canonicalArc .center centerInput)
        (canonicalArc .tail (fun p => exactTailInput p (w p))) terminalMap referenceParameter
      let D := closedBall (0 : MatchPoint) matchingRadius
      let L := canonicalMatchingEquiv.toContinuousLinearMap
      ContDiffOn ℝ ∞ F D ∧
      (∃ V, IsOpen V ∧ D ⊆ V ∧ ∃ G, ContDiffOn ℝ 1 G V ∧ EqOn G F D ∧
        ∀ U ∈ D, F U - L U = F 0 + ∫ s in (0 : ℝ)..1, (fderiv ℝ G (s • U) - L) U) ∧
      (∀ U ∈ D, ‖canonicalMatchingEquiv.symm (F U - L U)‖ < 1.118e-9) ∧
      ∃ U ∈ D, F U = 0 ∧ (referenceParameter + U.1) 0 ∈ epsilonInterval ∧
        (referenceParameter + U.1) 2 < 0 ∧ publishedShootingIntervals (referenceParameter + U.1) := by
  obtain ⟨w, hw, _, hclosed, hinput⟩ := exists_certified_tail_parameter_smooth
  let input (p : Parameter) := exactTailInput p (w p)
  let D := closedBall (0 : MatchPoint) matchingRadius
  have hC {x : MatchPoint} (hx : x ∈ D) := canonical_residual_smoothAt input hinput
    step_field_lipschitz_bounds hx
  obtain ⟨V, hV, hDV, G, hG, hEq⟩ := canonical_residual_neighborhood input hinput
    step_field_lipschitz_bounds
  have hball (p : Parameter) (hp : p ∈ tailBox) :
      w p ∈ closedBall (tailSeed p) 1 ∧ dist (w p) (tailSeed p) < 1.43e-18 :=
    ⟨mem_closedBall.2 ((hclosed p hp).1.le.trans (by norm_num)), (hclosed p hp).1⟩
  obtain ⟨_, hdefect, hroot⟩ := exact_shooting_certificate hball hw.continuousOn
    centerArcSteps_jacobian tailArcSteps_jacobian
  refine ⟨w, hw, hclosed, (fun _ hx => (hC hx).contDiffWithinAt hx),
    ⟨V, hV, hDV, G, hG, hEq, fun U hU => ?_⟩, hdefect, hroot⟩
  have hseg (s : ℝ) (hs : s ∈ Icc 0 1) : s • U ∈ V := by
    apply hDV (mem_closedBall_zero_iff.mpr ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg U) hs.2).trans (mem_closedBall_zero_iff.mp hU)
  have hFTC := residual_finite_increments hV hG canonicalMatchingEquiv.toContinuousLinearMap U hseg
  rwa [hEq hU, hEq (mem_closedBall_zero_iff.mpr (by norm_num [matchingRadius]))] at hFTC

end ConstantViscosity
