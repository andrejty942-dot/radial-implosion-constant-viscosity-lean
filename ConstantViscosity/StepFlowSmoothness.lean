import ConstantViscosity.BanachExpr
import ConstantViscosity.FixedPointSmoothness
import ConstantViscosity.StepFieldBounds
import Mathlib.Topology.MetricSpace.Thickening
import RadialImplosion.VariationalBounds

open Filter LeanCert.Core MeasureTheory Metric RadialImplosion Set
open RadialImplosion.Numeric (expressionSafe)
open scoped ContDiff Interval NNReal Topology

namespace ConstantViscosity

noncomputable section

abbrev StepTime := Icc (0 : ℝ) 1
abbrev StepFunctions := Fin 3 → C(StepTime, ℝ)

def stepValues (w : StepFunctions) (s : StepTime) : State := fun j => w j s

def stepBundle (k : ArcKind) (i : Fin k.count) (x : ℝ × State) : StepFunctions := by
  classical
  exact if hx : x ∈ stepInput k i then fun j => ⟨fun s => stepCurve k i x s j,
    continuousOn_iff_continuous_domRestrict.mp
      ((continuous_apply j).comp_continuousOn (stepCurve_spec k i hx).2.2.1.continuousOn)⟩
    else 0

@[simp]
theorem stepBundle_apply {k : ArcKind} {i : Fin k.count} {x : ℝ × State} (hx : x ∈ stepInput k i)
    (s : StepTime) (j : Fin 3) : stepBundle k i x j s = stepCurve k i x s j := by
  classical
  simp [stepBundle, hx]
  rfl

private def stepEnvOnMaps (k : ArcKind) (i : Fin k.count) (z : (ℝ × State) × StepFunctions) :
    ℕ → C(StepTime, ℝ)
  | 0 => ContinuousLinearMap.const (R := ℝ) StepTime z.1.1
  | 1 => ⟨fun s => scaledTime k i s, by
      have h : Continuous (scaledTime k i) := by unfold scaledTime; fun_prop
      exact h.comp continuous_subtype_val⟩
  | 2 => z.2 0
  | 3 => z.2 1
  | 4 => z.2 2
  | 5 => ContinuousMap.const StepTime (Real.log matchS)
  | _ => 0

private def stepFieldOnMaps (k : ArcKind) (i : Fin k.count) (z : (ℝ × State) × StepFunctions) :
    StepFunctions := fun j => (k.step : ℝ) • exprOnMaps (stepEnvOnMaps k i z) (fieldExpr k j)

private def stepTubePaths (k : ArcKind) (i : Fin k.count) : Set StepFunctions :=
  {w | ∀ s, stepValues w s ∈ boxSet (k.tubeRow i).tube}

private theorem stepEnvOnMaps_eq (k : ArcKind) (i : Fin k.count) (z : (ℝ × State) × StepFunctions)
    (s : StepTime) : (fun j => stepEnvOnMaps k i z j s) =
      realEnv z.1.1 (scaledTime k i s) (stepValues z.2 s) := by
  funext j
  rcases j with _ | _ | _ | _ | _ | _ | j <;> rfl

private theorem stepExprOnMaps_safe {k : ArcKind} {i : Fin k.count}
    {z : (ℝ × State) × StepFunctions} (he : z.1.1 ∈ parameterBox) (hD : z.2 ∈ stepTubePaths k i)
    (j : Fin 3) : expressionSafe (fun s : StepTime => fun n => stepEnvOnMaps k i z n s)
      univ (fieldExpr k j) := by
  have hEnv : (fun s : StepTime => fun n => stepEnvOnMaps k i z n s) =
      fun s : StepTime => realEnv z.1.1 (scaledTime k i s) (stepValues z.2 s) :=
    funext (stepEnvOnMaps_eq k i z)
  rw [hEnv]
  exact fieldExpr_safe_on (k := k) (i := i) (fun _ _ => he)
    (fun s _ => scaledTime_mem k i s.2) (fun s _ => hD s) j

private theorem stepFieldOnMaps_apply {k : ArcKind} {i : Fin k.count}
    {z : (ℝ × State) × StepFunctions} (he : z.1.1 ∈ parameterBox) (hD : z.2 ∈ stepTubePaths k i)
    (s : StepTime) (j : Fin 3) :
    stepFieldOnMaps k i z j s = stepRhs k i z.1.1 s (stepValues z.2 s) j := by
  change (k.step : ℝ) * exprOnMaps (stepEnvOnMaps k i z) (fieldExpr k j) s = _
  rw [exprOnMaps_apply _ (stepExprOnMaps_safe (z := z) he hD j), stepEnvOnMaps_eq]
  rfl

private def stepPicard (k : ArcKind) (i : Fin k.count) (z : (ℝ × State) × StepFunctions) :
    StepFunctions := fun j =>
  ContinuousLinearMap.const (R := ℝ) StepTime (z.1.2 j) +
    intervalPrimitive (by norm_num : (0 : ℝ) ≤ 1) (stepFieldOnMaps k i z j)

private theorem stepPicard_smoothAt {k : ArcKind} {i : Fin k.count}
    {z : (ℝ × State) × StepFunctions} (he : z.1.1 ∈ parameterBox) (hD : z.2 ∈ stepTubePaths k i) :
    ContDiffAt ℝ ∞ (stepPicard k i) z := by
  have henv (j : ℕ) : ContDiffAt ℝ ∞ (fun w => stepEnvOnMaps k i w j) z := by
    rcases j with _ | _ | _ | _ | _ | _ | j <;> simp only [stepEnvOnMaps] <;> fun_prop
  apply contDiffAt_pi.mpr
  intro j
  have hf := (exprOnMaps_smoothAt henv (fieldExpr k j)
    (stepExprOnMaps_safe (z := z) he hD j)).const_smul (k.step : ℝ)
  have hval : ContDiffAt ℝ ∞ (fun w : (ℝ × State) × StepFunctions =>
      ContinuousLinearMap.const (R := ℝ) StepTime (w.1.2 j)) z := by fun_prop
  exact hval.add ((intervalPrimitive (by norm_num : (0 : ℝ) ≤ 1)).contDiff.contDiffAt.comp z hf)

private theorem stepBundle_in_tube {k : ArcKind} {i : Fin k.count} {x : ℝ × State}
    (hx : x ∈ stepInput k i) : stepBundle k i x ∈ stepTubePaths k i := by
  intro s
  have he : stepValues (stepBundle k i x) s = stepCurve k i x s := by
    funext j
    exact stepBundle_apply hx s j
  rw [he]
  exact (stepCurve_spec k i hx).2.1 s.2

private theorem stepBundle_fixed {k : ArcKind} {i : Fin k.count} {x : ℝ × State}
    (hx : x ∈ stepInput k i) : stepPicard k i (x, stepBundle k i x) = stepBundle k i x := by
  funext j
  ext s
  rw [stepBundle_apply hx]
  let g := stepFieldOnMaps k i (x, stepBundle k i x) j
  let E := extendInterval (by norm_num : (0 : ℝ) ≤ 1) g
  change x.2 j + (∫ u in (0 : ℝ)..(s : ℝ), E u) = stepCurve k i x s j
  obtain ⟨hstart, _, hs, hODE⟩ := stepCurve_spec k i hx
  have hu (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) (s : ℝ)) :
      HasDerivAt (fun u => stepCurve k i x u j) (E r) r := by
    have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le.trans s.2.2⟩
    change HasDerivAt _ (g (projIcc 0 1 zero_le_one r)) _
    rw [projIcc_of_mem _ hr', stepFieldOnMaps_apply (z := (x, stepBundle k i x)) hx.1 (stepBundle_in_tube hx)]
    have he : stepValues (stepBundle k i x) ⟨r, hr'⟩ = stepCurve k i x r :=
      funext (stepBundle_apply hx ⟨r, hr'⟩)
    rw [he]
    exact (hasDerivWithinAt_pi.mp (hODE r hr') j).hasDerivAt
      (Icc_mem_nhds hr.1 (hr.2.trans_le s.2.2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le s.2.1
    (((continuous_apply j).comp_continuousOn hs.continuousOn).mono
      (Icc_subset_Icc_right s.2.2)) hu
    ((extendInterval_continuous zero_le_one g).intervalIntegrable _ _)]
  change x.2 j + (stepCurve k i x s j - stepCurve k i x 0 j) = stepCurve k i x s j
  rw [hstart]
  ring

private theorem stepTubePaths_nhds {k : ArcKind} {i : Fin k.count} {x : ℝ × State}
    (hx : x ∈ stepInput k i) : stepTubePaths k i ∈ 𝓝 (stepBundle k i x) := by
  let v := stepBundle k i x
  have hc : Continuous (stepValues v) := continuous_pi fun j => (v j).continuous
  have hinside : range (stepValues v) ⊆ interior (boxSet (k.tubeRow i).tube) := by
    rintro _ ⟨s, rfl⟩
    have h : stepValues v s = stepCurve k i x s := funext (stepBundle_apply hx s)
    rw [h]
    exact stepCurve_interior k i hx s.2
  obtain ⟨r, hr, hR⟩ := (isCompact_range hc).exists_thickening_subset_open isOpen_interior hinside
  apply mem_of_superset (ball_mem_nhds v hr)
  intro w hw s
  apply interior_subset
  apply hR
  apply (mem_thickening_iff).2
  refine ⟨stepValues v s, mem_range_self s, ?_⟩
  have hn : ‖stepValues w s - stepValues v s‖ ≤ ‖w - v‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
      ((w - v) j).norm_coe_le_norm s |>.trans (norm_le_pi_norm (w - v) j)
  exact (by simpa only [dist_eq_norm] using hn.trans_lt (mem_ball_iff_norm.mp hw))

private theorem stepPicard_contracts {k : ArcKind} {i : Fin k.count} {x : ℝ × State} {L : ℝ≥0}
    (hx : x ∈ stepInput k i)
    (hL : ∀ s ∈ Icc (0 : ℝ) 1, LipschitzOnWith L (stepRhs k i x.1 s) (boxSet (k.tubeRow i).tube)) :
    LipschitzOnWith L (fun w => stepPicard k i (x, w)) (stepTubePaths k i) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro w hw v hv
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro s
  let g := stepFieldOnMaps k i (x, w) j - stepFieldOnMaps k i (x, v) j
  have he : stepPicard k i (x, w) j - stepPicard k i (x, v) j =
      intervalPrimitive zero_le_one g := by
    simp only [stepPicard, g, ← map_sub, add_sub_add_left_eq_sub]
  rw [Pi.sub_apply, he, intervalPrimitive_apply]
  have hpoint (r : ℝ) (hr : r ∈ Ι (0 : ℝ) (s : ℝ)) :
      ‖extendInterval zero_le_one g r‖ ≤ (L : ℝ) * ‖w - v‖ := by
    have hr' : r ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le s.2.1] at hr
      exact ⟨hr.1.le, hr.2.trans s.2.2⟩
    let a : StepTime := ⟨r, hr'⟩
    change ‖g (projIcc 0 1 zero_le_one r)‖ ≤ _
    rw [projIcc_of_mem _ hr']
    change ‖stepFieldOnMaps k i (x, w) j a - stepFieldOnMaps k i (x, v) j a‖ ≤ _
    rw [stepFieldOnMaps_apply (z := (x, w)) hx.1 hw, stepFieldOnMaps_apply (z := (x, v)) hx.1 hv]
    have hn : ‖stepValues w a - stepValues v a‖ ≤ ‖w - v‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l =>
        ((w - v) l).norm_coe_le_norm a |>.trans (norm_le_pi_norm (w - v) l)
    have hbound := (hL r hr').dist_le_mul _ (hw a) _ (hv a)
    rw [dist_eq_norm, dist_eq_norm] at hbound
    exact (norm_le_pi_norm _ j).trans (hbound.trans (mul_le_mul_of_nonneg_left hn L.2))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  rw [sub_zero, abs_of_nonneg s.2.1] at h
  exact h.trans (mul_le_of_le_one_right (mul_nonneg L.2 (norm_nonneg _)) s.2.2)

/-- Quantitative comparison of the exact trajectories, with separate bounds
for an initial-state and a viscosity perturbation. -/
theorem stepCurve_dist_bounds {k : ArcKind} {i : Fin k.count} {L B : ℝ≥0}
    (hL : ∀ e ∈ parameterBox.toSet, ∀ u ∈ Icc (0 : ℝ) 1,
      LipschitzOnWith L (stepRhs k i e u) (boxSet (k.tubeRow i).tube))
    (hB : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ boxSet (k.tubeRow i).tube,
      LipschitzOnWith B (fun e => stepRhs k i e u y) parameterBox.toSet)
    {x y : ℝ × State} (hx : x ∈ stepInput k i) (hy : y ∈ stepInput k i)
    {u : ℝ} (hu : u ∈ Icc 0 1) :
    dist (stepCurve k i x u) (stepCurve k i y u) ≤
      Real.exp L * (dist x.2 y.2 + B * dist x.1 y.1) := by
  obtain ⟨hx₀, hxD, _, hxODE⟩ := stepCurve_spec k i hx
  obtain ⟨hy₀, hyD, _, hyODE⟩ := stepCurve_spec k i hy
  have h := dist_short_trajectories_le (η := (B : ℝ) * dist y.1 x.1) (mul_nonneg B.2 dist_nonneg)
    (fun s hs => hL x.1 hx.1 s (Ico_subset_Icc_self hs))
    (fun s hs z hz => (hB s (Ico_subset_Icc_self hs) z hz).dist_le_mul _ hy.1 _ hx.1)
    hxD hyD hxODE hyODE hu
  rw [hx₀, hy₀, dist_comm y.1 x.1] at h
  exact h

private theorem stepBundle_continuousOn {k : ArcKind} {i : Fin k.count} (h : StepFieldBounds k i) :
    ContinuousOn (stepBundle k i) (stepInput k i) := by
  obtain ⟨L, B, _, hL, hB⟩ := h
  let C : ℝ≥0 := ⟨Real.exp L * (1 + B), by positivity⟩
  apply (LipschitzOnWith.of_dist_le_mul (K := C) ?_).continuousOn
  intro x hx y hy
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro s
  rw [Pi.sub_apply, ContinuousMap.sub_apply, stepBundle_apply hx, stepBundle_apply hy]
  have h := stepCurve_dist_bounds hL hB hx hy s.2
  have hx₀ : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hy₀ : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  rw [dist_eq_norm] at h
  refine (norm_le_pi_norm _ j).trans (h.trans ?_)
  dsimp only [C]
  calc
    _ ≤ Real.exp L * (dist x y + B * dist x y) :=
      mul_le_mul_of_nonneg_left (add_le_add hy₀ (mul_le_mul_of_nonneg_left hx₀ B.2)) (Real.exp_nonneg _)
    _ = (C : ℝ) * dist x y := by
      change _ = (Real.exp L * (1 + (B : ℝ))) * dist x y
      ring

/-- The exact short flow has a smooth local extension in the initial
state and viscosity at every point of the checked input box. -/
theorem stepBundle_smooth_at {k : ArcKind} {i : Fin k.count} (h : StepFieldBounds k i)
    {x : ℝ × State} (hx : x ∈ stepInput k i) :
    ∃ η, ContDiffAt ℝ ∞ η x ∧ stepBundle k i =ᶠ[𝓝[stepInput k i] x] η := by
  have hc := stepBundle_continuousOn h
  obtain ⟨L, _, hL₁, hL, _⟩ := h
  exact exists_contDiffAt_of_contracting_fixedPoints (by simp) hx
    (stepPicard_smoothAt hx.1 (stepBundle_in_tube hx))
    (hc x hx) (fun _ hy => stepBundle_fixed hy)
    (stepTubePaths_nhds hx) (stepPicard_contracts hx (hL _ hx.1)) hL₁

theorem stepBundle_smoothOn {k : ArcKind} {i : Fin k.count} (h : StepFieldBounds k i) :
    ContDiffOn ℝ ∞ (stepBundle k i) (stepInput k i) := by
  intro x hx
  obtain ⟨η, hη, he⟩ := stepBundle_smooth_at h hx
  exact hη.contDiffWithinAt.congr_of_eventuallyEq he (he.eq_of_nhdsWithin hx)

theorem stepCurve_smooth_parameters {k : ArcKind} {i : Fin k.count}
    (h : StepFieldBounds k i) (u : StepTime) :
    ContDiffOn ℝ ∞ (fun x => stepCurve k i x u) (stepInput k i) := by
  apply contDiffOn_pi.mpr
  intro j
  have he : ContDiff ℝ ∞ (fun w : StepFunctions => w j u) :=
    (ContinuousMap.evalCLM (R := ℝ) u).contDiff.comp (contDiff_apply ℝ (fun _ : Fin 3 => C(StepTime, ℝ)) j)
  exact (he.comp_contDiffOn (stepBundle_smoothOn h)).congr (fun _ hx => (stepBundle_apply hx u j).symm)

theorem stepCurve_smooth_at {k : ArcKind} {i : Fin k.count}
    (h : StepFieldBounds k i) {x : ℝ × State} (hx : x ∈ stepInput k i) (u : StepTime) :
    ∃ η, ContDiffAt ℝ ∞ η x ∧ (fun z => stepCurve k i z u) =ᶠ[𝓝[stepInput k i] x] η := by
  obtain ⟨η, hη, h⟩ := stepBundle_smooth_at h hx
  refine ⟨fun z => stepValues (η z) u, contDiffAt_pi.mpr (fun j => ?_), ?_⟩
  · have he : ContDiff ℝ ∞ (fun w : StepFunctions => w j u) :=
      (ContinuousMap.evalCLM (R := ℝ) u).contDiff.comp (contDiff_apply ℝ (fun _ : Fin 3 => C(StepTime, ℝ)) j)
    exact he.contDiffAt.comp x hη
  · filter_upwards [h, self_mem_nhdsWithin] with z hz hz'
    funext j
    rw [stepValues, ← hz, stepBundle_apply hz']

end

end ConstantViscosity
