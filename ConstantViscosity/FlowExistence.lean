import ConstantViscosity.Tubes
import RadialImplosion.BoxProjection
import RadialImplosion.FlowExistence

open LeanCert.Core Set RadialImplosion RadialImplosion.Numeric
open scoped ContDiff NNReal

namespace ConstantViscosity

/-- Confinement of a smooth field in a box from a checked coordinate range. -/
theorem exists_box_step_interior {f : ℝ → State → State} {h : ℚ} {hh : 0 ≤ h}
    {initial tube slopes : StateBox} {y₀ : State} (hy₀ : y₀ ∈ boxSet initial)
    (hgap : ∀ i, checkTubeAxis ⟨0, h, hh⟩ (initial i) (tube i) (slopes i) = true)
    (hdiff : ContDiffOn ℝ ∞ (Function.uncurry fun u z => (h : ℝ) • f u z)
      (Icc (0 : ℝ) 1 ×ˢ boxSet tube))
    (hslopes : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z ∈ boxSet tube, f u z ∈ boxSet slopes) :
    ∃ y : ℝ → State, y 0 = y₀ ∧ MapsTo y (Icc 0 1) (interior (boxSet tube)) ∧
      ContDiffOn ℝ ∞ y (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y ((h : ℝ) • f u (y u)) (Icc 0 1) u := by
  have hboxComp (B : StateBox) : IsCompact (boxSet B) := isCompact_univ_pi fun _ => isCompact_Icc
  have hboxConv (B : StateBox) : Convex ℝ (boxSet B) := convex_pi fun _ _ => convex_Icc _ _
  obtain ⟨K, hK⟩ := (hdiff.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
    one_ne_zero ((convex_Icc (0 : ℝ) 1).prod (hboxConv tube))
    (isCompact_Icc.prod (hboxComp tube))
  have hLip : ∀ u ∈ Icc (0 : ℝ) 1, LipschitzOnWith K (fun z => (h : ℝ) • f u z) (boxSet tube) := by
    refine fun u hu => LipschitzOnWith.of_dist_le_mul ?_
    intro x hx y hy
    simpa [Function.uncurry, Prod.dist_eq, max_eq_right dist_nonneg] using
      hK.dist_le_mul (u, x) ⟨hu, hx⟩ (u, y) ⟨hu, hy⟩
  let V := (fun v : State => (h : ℝ) • v) '' boxSet slopes
  have hVC : IsCompact V := (hboxComp slopes).image (continuous_id.const_smul (h : ℝ))
  have hVConv : Convex ℝ V := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ a b ha hb hab
    refine ⟨a • v + b • w, hboxConv slopes hv hw ha hb hab, ?_⟩
    simp only [smul_add, smul_comm (h : ℝ) a, smul_comm (h : ℝ) b]
  obtain ⟨M, hM⟩ := (hVC.image continuous_norm).bddAbove
  let L : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hfield (u : ℝ) (hu : u ∈ Icc 0 1) (z : State) (hz : z ∈ boxSet tube) :
      (h : ℝ) • f u z ∈ V := ⟨_, hslopes u hu z hz, rfl⟩
  have hnorm (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (z : State) (hz : z ∈ boxSet tube) :
      ‖(h : ℝ) • f u z‖ ≤ (L : ℝ) :=
    (hM ⟨_, hfield u hu z hz, rfl⟩).trans (le_max_left _ _)
  have hpush (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (v : State) (hv : v ∈ V) :
      y₀ + u • v ∈ interior (boxSet tube) := by
    obtain ⟨w, hw, rfl⟩ := hv
    have hh' : 0 ≤ (h : ℝ) := by exact_mod_cast hh
    have hu' : u * (h : ℝ) ∈ (⟨0, h, hh⟩ : IntervalRat) := by
      constructor
      · simpa only [Rat.cast_zero] using mul_nonneg hu.1 hh'
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hu.2 hh'
    rw [boxSet, interior_pi_set (Set.toFinite univ)]
    intro i _
    change y₀ i + u * ((h : ℝ) * w i) ∈ interior (tube i).toSet
    rw [← mul_assoc]
    exact axis_push_mem (hgap i) hu' (hy₀ i (mem_univ i)) (hw i (mem_univ i))
  let lo (i : Fin 3) : ℝ := (tube i).lo
  let hi (i : Fin 3) : ℝ := (tube i).hi
  have hle (i : Fin 3) : lo i ≤ hi i := by
    dsimp [lo, hi]
    exact_mod_cast (tube i).le
  have hp (z : State) : boxProjection lo hi z ∈ boxSet tube :=
    fun i _ => boxProjection_mem lo hi hle z i
  obtain ⟨y, hzero, hTube, hODE⟩ := exists_solution_of_tube_projection
    (lipschitzWith_boxProjection lo hi) hp (fun _ hz => boxProjection_eq_self fun i => hz i (mem_univ i))
    hVConv hVC.isClosed hdiff.continuousOn hLip hnorm hfield hpush
  have hy : MapsTo y (Icc 0 1) (boxSet tube) := fun u hu => interior_subset (hTube hu)
  exact ⟨y, hzero, hTube, ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt hdiff hODE
    (fun _ hu => hy hu), hODE⟩

theorem exists_box_step {f : ℝ → State → State} {h : ℚ} {hh : 0 ≤ h}
    {initial tube slopes : StateBox} {y₀ : State} (hy₀ : y₀ ∈ boxSet initial)
    (hgap : ∀ i, checkTubeAxis ⟨0, h, hh⟩ (initial i) (tube i) (slopes i) = true)
    (hdiff : ContDiffOn ℝ ∞ (Function.uncurry fun u z => (h : ℝ) • f u z)
      (Icc (0 : ℝ) 1 ×ˢ boxSet tube))
    (hslopes : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z ∈ boxSet tube, f u z ∈ boxSet slopes) :
    ∃ y : ℝ → State, y 0 = y₀ ∧ MapsTo y (Icc 0 1) (boxSet tube) ∧
      ContDiffOn ℝ ∞ y (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y ((h : ℝ) • f u (y u)) (Icc 0 1) u := by
  obtain ⟨y, h₀, hT, hs, hd⟩ := exists_box_step_interior hy₀ hgap hdiff hslopes
  exact ⟨y, h₀, fun _ hu => interior_subset (hT hu), hs, hd⟩

noncomputable def scaledTime (k : ArcKind) (i : ℕ) (u : ℝ) : ℝ :=
  (k.nodeTime i : ℝ) + (k.step : ℝ) * u

theorem scaledTime_mem (k : ArcKind) (i : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    scaledTime k i u ∈ k.stepTime i := by
  have h : 0 ≤ (k.step : ℝ) := by exact_mod_cast k.step_nonneg
  change (k.nodeTime i : ℝ) ≤ _ ∧ _ ≤ ((k.nodeTime i + k.step : ℚ) : ℝ)
  unfold scaledTime
  push_cast
  constructor
  · linarith [mul_nonneg h hu.1]
  · linarith [mul_le_mul_of_nonneg_left hu.2 h]

/-- Each accepted interval row yields an actual smooth solution of its short ODE. -/
theorem exists_checked_short_flow_interior [ProfileNormalization] {k : ArcKind} {i : ℕ}
    {r : TubeRow} (hchecked : checkTubeRow k i r = true)
    (he : epsilon ∈ parameterBox) {y₀ : State} (hy₀ : y₀ ∈ boxSet r.initial) :
    ∃ y : ℝ → State, y 0 = y₀ ∧ MapsTo y (Icc 0 1) (interior (boxSet r.tube)) ∧ ContDiffOn ℝ ∞ y (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt y ((k.step : ℝ) • field k (scaledTime k i u) (y u)) (Icc 0 1) u := by
  let T := Icc (0 : ℝ) 1 ×ˢ boxSet r.tube
  let ρ (p : ℝ × State) := realEnv epsilon (scaledTime k i p.1) p.2
  let I := intervalEnv parameterBox (k.stepTime i) r.tube
  have hcert (j : Fin 3) : ∃ K, expressionJetHead I (fieldExpr k j) = some K ∧
      checkTubeAxis k.stepDuration (r.initial j) (r.tube j) K = true := by
    have h := List.all_eq_true.mp hchecked j (by simp)
    change (expressionJetHead I (fieldExpr k j)).any _ = true at h
    cases hh : expressionJetHead I (fieldExpr k j) with
    | none => simp [hh] at h
    | some K => exact ⟨K, rfl, by simpa [hh] using h⟩
  let slopes : StateBox := fun j => Classical.choose (hcert j)
  have hslopes (j : Fin 3) := Classical.choose_spec (hcert j)
  have hI : ∀ p ∈ T, ∀ j, ρ p j ∈ I j := fun p hp =>
    realEnv_mem he (scaledTime_mem k i hp.1) hp.2
  have hsound (j : Fin 3) := jetHead_sound hI (fieldExpr k j) (hslopes j).1
  have hRic (p : ℝ × State) (j : ℕ) : ContDiffAt ℝ ∞ (fun q => ρ q j) p := by
    rcases j with _ | _ | _ | _ | _ | _ | j <;> simp only [ρ, realEnv, scaledTime] <;> fun_prop
  have hdiff : ContDiffOn ℝ ∞
      (Function.uncurry fun u z => (k.step : ℝ) • field k (scaledTime k i u) z) T := by
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    apply contDiffAt_pi.mpr
    intro j
    have h := expression_contDiffAt hp (hRic p) (fieldExpr k j) (hsound j).1
    have eq : (fun q : ℝ × State => Expr.eval (ρ q) (fieldExpr k j)) =
        fun q => field k (scaledTime k i q.1) q.2 j := by
      funext q
      exact fieldExpr_eval k _ _ j
    rw [eq] at h
    exact h.const_smul (k.step : ℝ)
  apply exists_box_step_interior (hh := k.step_nonneg) (slopes := slopes) hy₀
    (fun j => (hslopes j).2) hdiff
  intro u hu z hz j _
  have h := (hsound j).2 (u, z) ⟨hu, hz⟩
  change Expr.eval (realEnv epsilon (scaledTime k i u) z) (fieldExpr k j) ∈ slopes j at h
  rwa [fieldExpr_eval] at h

theorem exists_checked_short_flow [ProfileNormalization] {k : ArcKind} {i : ℕ}
    {r : TubeRow} (hchecked : checkTubeRow k i r = true)
    (he : epsilon ∈ parameterBox) {y₀ : State} (hy₀ : y₀ ∈ boxSet r.initial) :
    ∃ y : ℝ → State, y 0 = y₀ ∧ MapsTo y (Icc 0 1) (boxSet r.tube) ∧ ContDiffOn ℝ ∞ y (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt y ((k.step : ℝ) • field k (scaledTime k i u) (y u)) (Icc 0 1) u := by
  obtain ⟨y, h₀, hT, hs, hd⟩ := exists_checked_short_flow_interior hchecked he hy₀
  exact ⟨y, h₀, fun _ hu => interior_subset (hT hu), hs, hd⟩

end ConstantViscosity
