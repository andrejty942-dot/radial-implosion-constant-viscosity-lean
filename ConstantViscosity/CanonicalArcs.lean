import ConstantViscosity.FlowExistence
import ConstantViscosity.ReferenceMesh
import RadialImplosion.VariationalBounds

open LeanCert.Core Metric RadialImplosion RadialImplosion.Numeric Set
open scoped ContDiff NNReal

namespace ConstantViscosity

noncomputable section

def stepInput (k : ArcKind) (i : Fin k.count) : Set (ℝ × State) :=
  parameterBox.toSet ×ˢ boxSet (k.tubeRow i).initial

private def stepDomain (k : ArcKind) (i : Fin k.count) : Set (ℝ × ℝ × State) :=
  parameterBox.toSet ×ˢ Icc 0 1 ×ˢ boxSet (k.tubeRow i).tube

/-- The parameter of a short step is the normalized viscosity in the profile equation. -/
def stepRhs (k : ArcKind) (i : ℕ) (e u : ℝ) (z : State) : State :=
  (k.step : ℝ) • fun j => Expr.eval (realEnv e (scaledTime k i u) z) (fieldExpr k j)

theorem stepRhs_eq [ProfileNormalization] (k : ArcKind) (i : ℕ) (u : ℝ) (z : State) :
    stepRhs k i epsilon u z = (k.step : ℝ) • field k (scaledTime k i u) z := by
  simp only [stepRhs, fieldExpr_eval]

/-- The interval tube test also checks every denominator of the field expression. -/
theorem fieldExpr_safe_on {k : ArcKind} {i : Fin k.count}
    {X : Type*} {D : Set X} {e t : X → ℝ} {y : X → State}
    (he : ∀ x ∈ D, e x ∈ parameterBox)
    (ht : ∀ x ∈ D, t x ∈ k.stepTime i)
    (hy : ∀ x ∈ D, y x ∈ boxSet (k.tubeRow i).tube) (j : Fin 3) :
    expressionSafe (fun x => realEnv (e x) (t x) (y x)) D (fieldExpr k j) := by
  let box := intervalEnv parameterBox (k.stepTime i) (k.tubeRow i).tube
  have h := List.all_eq_true.mp (k.tubeRow_checked i) j (List.mem_finRange j)
  change (expressionJetHead box (fieldExpr k j)).any _ = true at h
  cases hhead : expressionJetHead box (fieldExpr k j) with
  | none => simp [hhead] at h
  | some I =>
    exact (jetHead_sound (fun x hx => realEnv_mem (he x hx) (ht x hx) (hy x hx)) _ hhead).1

theorem step_joint_smooth (k : ArcKind) (i : Fin k.count) :
    ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × State => stepRhs k i x.1 x.2.1 x.2.2)
      (stepDomain k i) := by
  let ρ (x : ℝ × ℝ × State) := realEnv x.1 (scaledTime k i x.2.1) x.2.2
  have henv (x : ℝ × ℝ × State) (j : ℕ) :
      ContDiffAt ℝ ∞ (fun q => ρ q j) x := by
    rcases j with _ | _ | _ | _ | _ | _ | j <;> simp only [ρ, realEnv, scaledTime] <;> fun_prop
  have hsafe (j : Fin 3) : expressionSafe ρ (stepDomain k i) (fieldExpr k j) :=
    fieldExpr_safe_on (k := k) (i := i) (fun _ hx => hx.1) (fun _ hx => scaledTime_mem k i hx.2.1)
      (fun _ hx => hx.2.2) j
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.mpr
  intro j
  exact (expression_contDiffAt hx (henv x) _ (hsafe j)).const_smul (k.step : ℝ)

theorem step_joint_lipschitz (k : ArcKind) (i : Fin k.count) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun x : ℝ × ℝ × State => stepRhs k i x.1 x.2.1 x.2.2) (stepDomain k i) := by
  have hb : Convex ℝ (boxSet (k.tubeRow i).tube) := convex_pi fun _ _ => convex_Icc _ _
  have hc : IsCompact (boxSet (k.tubeRow i).tube) := isCompact_univ_pi fun _ => isCompact_Icc
  apply ((step_joint_smooth k i).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
    one_ne_zero
  · exact (convex_Icc _ _).prod ((convex_Icc _ _).prod hb)
  · exact isCompact_Icc.prod (isCompact_Icc.prod hc)

def IsStepCurve (k : ArcKind) (i : Fin k.count) (x : ℝ × State) (y : ℝ → State) : Prop :=
  y 0 = x.2 ∧ MapsTo y (Icc 0 1) (boxSet (k.tubeRow i).tube) ∧
    ContDiffOn ℝ ∞ y (Icc 0 1) ∧
    ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (stepRhs k i x.1 u (y u)) (Icc 0 1) u

private theorem stepCurve_exists (k : ArcKind) (i : Fin k.count) {x : ℝ × State}
    (hx : x ∈ stepInput k i) : ∃ y, IsStepCurve k i x y ∧
      MapsTo y (Icc 0 1) (interior (boxSet (k.tubeRow i).tube)) := by
  have he : x.1 ∈ parameterBox := hx.1
  have hpos : 0 < x.1 := by
    rw [IntervalRat.mem_def] at he
    exact (by norm_num [parameterBox] : (0 : ℝ) < parameterBox.lo).trans_le he.1
  let _ : ProfileNormalization := ⟨x.1, hpos⟩
  obtain ⟨y, h₀, hTube, hsmooth, hode⟩ := exists_checked_short_flow_interior (k.tubeRow_checked i) he hx.2
  refine ⟨y, ⟨h₀, fun _ hu => interior_subset (hTube hu), hsmooth, fun u hu => ?_⟩, hTube⟩
  change HasDerivWithinAt y (stepRhs k i epsilon u (y u)) (Icc 0 1) u
  rw [stepRhs_eq]
  exact hode u hu

def stepCurve (k : ArcKind) (i : Fin k.count) (x : ℝ × State) : ℝ → State := by
  classical
  exact if hx : x ∈ stepInput k i then (stepCurve_exists k i hx).choose else 0

theorem stepCurve_spec (k : ArcKind) (i : Fin k.count) {x : ℝ × State}
    (hx : x ∈ stepInput k i) : IsStepCurve k i x (stepCurve k i x) := by
  classical
  simpa only [stepCurve, dite_eq_left hx] using (stepCurve_exists k i hx).choose_spec.1

theorem stepCurve_interior (k : ArcKind) (i : Fin k.count) {x : ℝ × State}
    (hx : x ∈ stepInput k i) :
    MapsTo (stepCurve k i x) (Icc 0 1) (interior (boxSet (k.tubeRow i).tube)) := by
  classical
  simpa only [stepCurve, dite_eq_left hx] using (stepCurve_exists k i hx).choose_spec.2

/-- The same Grönwall estimate used for the previous mesh gives continuity
of the chosen exact endpoint in both the parameter and the initial state. -/
theorem stepEndpoint_continuousOn (k : ArcKind) (i : Fin k.count) :
    ContinuousOn (fun x => stepCurve k i x 1) (stepInput k i) := by
  obtain ⟨K, hK⟩ := step_joint_lipschitz k i
  let C : ℝ≥0 := ⟨Real.exp K * (1 + K), by positivity⟩
  apply (LipschitzOnWith.of_dist_le_mul (K := C) ?_).continuousOn
  intro x hx y hy
  obtain ⟨hx₀, hxTube, _, hxODE⟩ := stepCurve_spec k i hx
  obtain ⟨hy₀, hyTube, _, hyODE⟩ := stepCurve_spec k i hy
  have h := dist_short_endpoints_of_joint_lipschitz hK hx.1 hy.1 hxTube hyTube hxODE hyODE
  rw [hx₀, hy₀] at h
  have hp : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hs : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  refine h.trans ?_
  calc
    _ ≤ Real.exp K * (dist x y + K * dist x y) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hs (mul_le_mul_of_nonneg_left hp K.2)) (Real.exp_nonneg _)
    _ = (C : ℝ) * dist x y := by
      change _ = (Real.exp K * (1 + (K : ℝ))) * dist x y
      ring

def canonicalArc (k : ArcKind) (input : Parameter → State) : ShootingArc k.count where
  input := input
  center i := realVector (k.reference i).node
  frame i := (k.reference i).frameEquiv (k.reference_det_ne i)
  flow i p y := stepCurve k i (p 0, y) 1
  initial_frame := by
    apply LinearEquiv.ext
    intro v
    rw [ReferenceRow.frameEquiv_apply, Fin.val_zero, k.reference_initial_frame]
    have hId : realMatrix (1 : RatMatrix) = (1 : StateMatrix) :=
      (Rat.castHom ℝ).mapMatrix.map_one
    rw [hId, Matrix.one_mulVec, LinearEquiv.refl_apply]

theorem canonicalArc_node (k : ArcKind) (input : Parameter → State)
    (v : Fin (k.count + 1) → State) (i : Fin (k.count + 1)) :
    (canonicalArc k input).node v i =
      realVector (k.reference i).node + (realMatrix (k.reference i).frame).mulVec (v i) := by
  simp only [ShootingArc.node, canonicalArc, ReferenceRow.frameEquiv_apply]

theorem parameter_mem_of_displacement {δ : Parameter} (hδ : ‖δ‖ ≤ matchingRadius) :
    (referenceParameter + δ) 0 ∈ parameterBox := by
  have h := (norm_le_pi_norm δ (0 : Fin 3)).trans hδ
  rw [Real.norm_eq_abs, abs_le] at h
  rw [IntervalRat.mem_def]
  simp only [Pi.add_apply, referenceParameter, Matrix.cons_val_zero]
  norm_num [parameterBox, matchingRadius] at h ⊢
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem canonicalArc_step_input (k : ArcKind) (input : Parameter → State)
    {δ : Parameter} {v : Fin (k.count + 1) → State}
    (hδ : ‖δ‖ ≤ matchingRadius) (hv : ‖v‖ ≤ matchingRadius) (i : Fin k.count) :
    ((referenceParameter + δ) 0, (canonicalArc k input).node v i.castSucc) ∈ stepInput k i := by
  refine ⟨parameter_mem_of_displacement hδ, ?_⟩
  rw [canonicalArc_node]
  exact k.reference_node_mem i ((norm_le_pi_norm v i.castSucc).trans hv)

end

end ConstantViscosity
