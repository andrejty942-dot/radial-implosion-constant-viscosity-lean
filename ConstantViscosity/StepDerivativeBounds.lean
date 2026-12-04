import ConstantViscosity.StepFlowSmoothness
import ConstantViscosity.StepSlopeBounds

open Filter LeanCert.Core Metric RadialImplosion Set
open scoped ContDiff NNReal Topology

namespace ConstantViscosity

private theorem norm_fderivWithin_le_of_smooth_lipschitzOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {S : Set E} {C : ℝ≥0}
    (hS : Convex ℝ S) (hI : (interior S).Nonempty) (hf : ContDiffOn ℝ 1 f S)
    (hL : LipschitzOnWith C f S) {x : E} (hx : x ∈ S) :
    ‖fderivWithin ℝ f S x‖ ≤ (C : ℝ) := by
  have hclos : x ∈ closure (interior S) := by
    rw [hS.closure_interior_eq_closure_of_nonempty_interior hI]
    exact subset_closure hx
  letI : NeBot (𝓝[interior S] x) := mem_closure_iff_nhdsWithin_neBot.mp hclos
  have hd := (hf.continuousOn_fderivWithin (uniqueDiffOn_convex hS hI) le_rfl).norm
  have ht := (hd x hx).mono interior_subset
  apply isClosed_Iic.mem_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [mem_Iic, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz)]
  exact norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hz) hL

/-- The two estimates in the variational bound of Section 3, for the
exact short trajectories. At an input-box boundary derivatives are
taken within the box and agree with any smooth local extension. -/
theorem published_v2_step_derivative_bounds (k : ArcKind) (i : Fin k.count) :
    ∃ L B : ℝ≥0,
      (∀ e ∈ parameterBox.toSet, ∀ u ∈ Icc (0 : ℝ) 1,
        LipschitzOnWith L (stepRhs k i e u) (boxSet (k.tubeRow i).tube)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ boxSet (k.tubeRow i).tube,
        LipschitzOnWith B (fun e => stepRhs k i e u y) parameterBox.toSet) ∧
      ∀ (x : ℝ × State), x ∈ stepInput k i → ∀ u : StepTime,
        ‖fderivWithin ℝ (fun y => stepCurve k i (x.1, y) u) (boxSet (k.tubeRow i).initial) x.2‖ ≤
          Real.exp L ∧
        ‖derivWithin (fun e => stepCurve k i (e, x.2) u) parameterBox.toSet x.1‖ ≤
          Real.exp L * B := by
  have h := step_field_lipschitz_bounds k i
  have hs u := stepCurve_smooth_parameters h u
  obtain ⟨L, B, _, hL, hB⟩ := h
  refine ⟨L, B, hL, hB, fun x hx u => ?_⟩
  let D := boxSet (k.tubeRow i).initial
  let S := parameterBox.toSet
  let Cy : ℝ≥0 := ⟨Real.exp L, Real.exp_nonneg _⟩
  let Ce : ℝ≥0 := ⟨Real.exp L * B, by positivity⟩
  have hY : LipschitzOnWith Cy (fun y => stepCurve k i (x.1, y) u) D := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    change _ ≤ Real.exp L * dist y z
    simpa using stepCurve_dist_bounds hL hB (x := (x.1, y)) (y := (x.1, z))
      ⟨hx.1, hy⟩ ⟨hx.1, hz⟩ u.2
  have hE : LipschitzOnWith Ce (fun e => stepCurve k i (e, x.2) u) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro e he g hg
    change _ ≤ (Real.exp L * (B : ℝ)) * dist e g
    simpa [mul_assoc] using stepCurve_dist_bounds hL hB (x := (e, x.2)) (y := (g, x.2))
      ⟨he, hx.2⟩ ⟨hg, hx.2⟩ u.2
  have hs : ContDiffOn ℝ 1 (fun z => stepCurve k i z u) (stepInput k i) :=
    (hs u).of_le (by simp)
  have hsY : ContDiffOn ℝ 1 (fun y => stepCurve k i (x.1, y) u) D :=
    hs.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) (fun _ hy => ⟨hx.1, hy⟩)
  have hsE : ContDiffOn ℝ 1 (fun e => stepCurve k i (e, x.2) u) S :=
    hs.comp ((contDiff_id.prodMk contDiff_const).contDiffOn) (fun _ he => ⟨he, hx.2⟩)
  have hD : Convex ℝ D := convex_pi fun _ _ => convex_Icc _ _
  have hS : Convex ℝ S := convex_Icc _ _
  have hSI : (interior S).Nonempty := by
    rw [show S = Icc (0.5387308000335 : ℝ) 0.5387308200335 by
      simp [S, IntervalRat.toSet, parameterBox]]
    rw [interior_Icc]
    exact ⟨0.5387308100335, by norm_num⟩
  refine ⟨norm_fderivWithin_le_of_smooth_lipschitzOn hD (stepInitial_interior_nonempty k i)
    hsY hY hx.2, ?_⟩
  rw [norm_derivWithin_eq_norm_fderivWithin]
  exact norm_fderivWithin_le_of_smooth_lipschitzOn hS hSI hsE hE hx.1

end ConstantViscosity
