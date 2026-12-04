import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Metric Set

namespace ConstantViscosity

/-- The finite-increment identity in Section 3, for a line segment in an
open set on which the residual is continuously differentiable. -/
theorem residual_finite_increments
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {V : Set E} {residual : E → F} (hV : IsOpen V) (hF : ContDiffOn ℝ 1 residual V)
    (L : E →L[ℝ] F) (x : E) (hx : ∀ s ∈ Icc (0 : ℝ) 1, s • x ∈ V) :
    residual x - L x = residual 0 + ∫ s in (0 : ℝ)..1, (fderiv ℝ residual (s • x) - L) x := by
  have hseg : MapsTo (fun s : ℝ => s • x) (uIcc 0 1) V := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hx
  have hline : Continuous (fun s : ℝ => s • x) := continuous_id.smul continuous_const
  let g (s : ℝ) : F := residual (s • x) - L (s • x)
  let g' (s : ℝ) : F := (fderiv ℝ residual (s • x) - L) x
  have hd (s : ℝ) (hs : s ∈ uIcc 0 1) : HasDerivAt g (g' s) s := by
    have hsx := hseg hs
    have h := ((hF _ hsx).contDiffAt (hV.mem_nhds hsx)).differentiableAt (by simp)
    have hpath : HasDerivAt (fun s : ℝ => s • x) x s := by
      simpa using (hasDerivAt_id s).smul_const x
    exact ((h.hasFDerivAt.sub L.hasFDerivAt).comp_hasDerivAt s hpath)
  have hc : ContinuousOn g' (uIcc 0 1) := by
    have hC := ((hF.continuousOn_fderiv_of_isOpen hV (by simp)).comp hline.continuousOn hseg).sub
      (continuousOn_const (c := L))
    exact (ContinuousLinearMap.apply ℝ F x).continuous.comp_continuousOn hC
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  change (∫ s in (0 : ℝ)..1, (fderiv ℝ residual (s • x) - L) x) = g 1 - g 0 at h
  rw [h]
  simp [g, add_sub_cancel]

/-- The same identity on the closed shooting cube, using the derivative
within that cube at its boundary. -/
theorem residual_finite_increments_on_ball
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {r : ℝ} (hr : 0 < r) {residual : E → F}
    (hF : ContDiffOn ℝ 1 residual (closedBall 0 r))
    (L : E →L[ℝ] F) {x : E} (hx : x ∈ closedBall 0 r) :
    residual x - L x = residual 0 +
      ∫ s in (0 : ℝ)..1, (fderivWithin ℝ residual (closedBall 0 r) (s • x) - L) x := by
  let S := closedBall (0 : E) r
  have hU : UniqueDiffOn ℝ S := by
    apply uniqueDiffOn_convex (convex_closedBall _ _)
    exact ⟨0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 hr)⟩
  have hseg : MapsTo (fun s : ℝ => s • x) (Icc 0 1) S := by
    intro s hs
    have h := mem_closedBall_zero_iff.mp hx
    exact mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg x) hs.2).trans h)
  let g (s : ℝ) : F := residual (s • x) - L (s • x)
  let g' (s : ℝ) : F := (fderivWithin ℝ residual S (s • x) - L) x
  have hline : Continuous (fun s : ℝ => s • x) := continuous_id.smul continuous_const
  have hg : ContinuousOn g (Icc 0 1) :=
    (hF.continuousOn.comp hline.continuousOn hseg).sub (L.continuous.comp hline).continuousOn
  have hd (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : HasDerivWithinAt g (g' s) (Ici s) s := by
    have h₀ : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
    have ht := hseg h₀
    have h := (hF.differentiableOn (by simp) _ ht).hasFDerivWithinAt
    have hpath : HasDerivAt (fun t : ℝ => t • x) x s := by
      simpa using (hasDerivAt_id s).smul_const x
    exact ((h.sub L.hasFDerivAt.hasFDerivWithinAt).comp_hasDerivWithinAt s
      hpath.hasDerivWithinAt hseg).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  have hc : ContinuousOn g' (Icc (0 : ℝ) 1) := by
    have hh := ((hF.continuousOn_fderivWithin hU (by simp)).comp hline.continuousOn hseg).sub
      (continuousOn_const (c := L))
    exact (ContinuousLinearMap.apply ℝ F x).continuous.comp_continuousOn hh
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hg
    (fun s hs => (hd s ⟨hs.1.le, hs.2⟩).mono Ioi_subset_Ici_self)
    (hc.intervalIntegrable_of_Icc zero_le_one)
  change (∫ s in (0 : ℝ)..1, (fderivWithin ℝ residual S (s • x) - L) x) = g 1 - g 0 at h
  rw [h]
  simp [g, add_sub_cancel]

/-- The finite-increment formula between two inputs of a short flow.
Derivatives at boundary points are taken within the original box. -/
theorem finite_increments_on_segment
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {S : Set E} (hU : UniqueDiffOn ℝ S) {f : E → F} (hF : ContDiffOn ℝ 1 f S)
    {x d : E} (hseg : MapsTo (fun s : ℝ => x + s • d) (Icc 0 1) S) :
    f (x + d) - f x = ∫ s in (0 : ℝ)..1, fderivWithin ℝ f S (x + s • d) d := by
  let g (s : ℝ) : F := f (x + s • d)
  let g' (s : ℝ) : F := fderivWithin ℝ f S (x + s • d) d
  have hline : Continuous (fun s : ℝ => x + s • d) := continuous_const.add (continuous_id.smul continuous_const)
  have hg : ContinuousOn g (Icc 0 1) := hF.continuousOn.comp hline.continuousOn hseg
  have hd (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : HasDerivWithinAt g (g' s) (Ici s) s := by
    have ht := hseg (Ico_subset_Icc_self hs)
    have h := (hF.differentiableOn (by simp) _ ht).hasFDerivWithinAt
    have hpath : HasDerivAt (fun t : ℝ => x + t • d) d s := by
      simpa using ((hasDerivAt_id s).smul_const d).const_add x
    exact (h.comp_hasDerivWithinAt s hpath.hasDerivWithinAt hseg).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)
  have hc : ContinuousOn g' (Icc (0 : ℝ) 1) := by
    have hh := (hF.continuousOn_fderivWithin hU (by simp)).comp hline.continuousOn hseg
    exact (ContinuousLinearMap.apply ℝ F d).continuous.comp_continuousOn hh
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hg
    (fun s hs => (hd s ⟨hs.1.le, hs.2⟩).mono Ioi_subset_Ici_self)
    (hc.intervalIntegrable_of_Icc zero_le_one)
  simpa [g, g'] using h.symm

end ConstantViscosity
