import ConstantViscosity.CanonicalArcs
import RadialImplosionNumeric.ShortFlowRemainderCertificate

open LeanCert.Core RadialImplosion RadialImplosion.Numeric Set
open scoped NNReal

namespace ConstantViscosity

/-- Separate uniform Lipschitz bounds for the state and viscosity variables
of one normalized short step. The state constant makes its Picard map a contraction. -/
def StepFieldBounds (k : ArcKind) (i : Fin k.count) : Prop :=
  ∃ L B : ℝ≥0, L < 1 ∧
    (∀ e ∈ parameterBox.toSet, ∀ u ∈ Icc (0 : ℝ) 1,
      LipschitzOnWith L (stepRhs k i e u) (boxSet (k.tubeRow i).tube)) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ boxSet (k.tubeRow i).tube,
      LipschitzOnWith B (fun e => stepRhs k i e u y) parameterBox.toSet)

private theorem step_flowInputs_eq (e t : ℝ) (Y : RadialImplosion.State) :
    flowRealInputs e (Real.log matchS) t Y = realEnv e t Y := by
  funext j
  rcases j with _ | _ | _ | _ | _ | _ | j <;> rfl

/-- The two Lipschitz bounds for the field of a scaled step follow from
the state and viscosity derivatives on the very same tube. -/
theorem stepSlope_lipschitz (k : ArcKind) (i : Fin k.count)
    {C : ShortFlowFieldBounds} (hC : shortFlowFieldBounds (fieldExpr k) (intervalEnv parameterBox (k.stepTime i) (k.tubeRow i).tube) k.step = some C) :
    ∃ L B : ℝ≥0, (L : ℝ) = C.state ∧ (B : ℝ) = C.parameter ∧
      (∀ e ∈ parameterBox.toSet, ∀ u ∈ Icc (0 : ℝ) 1,
        LipschitzOnWith L (stepRhs k i e u) (boxSet (k.tubeRow i).tube)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ boxSet (k.tubeRow i).tube,
        LipschitzOnWith B (fun e => stepRhs k i e u y) parameterBox.toSet) := by
  have hC' : shortFlowFieldBounds (fieldExpr k)
      (intervalEnv parameterBox (k.stepTime i) (k.tubeRow i).tube) k.step = some C := hC
  have hnn := shortFlowFieldBounds_nonneg k.step_nonneg hC'
  let L : ℝ≥0 := ⟨(C.state : ℝ), by exact_mod_cast hnn.1⟩
  let B : ℝ≥0 := ⟨(C.parameter : ℝ), by exact_mod_cast hnn.2⟩
  let b := (k.tubeRow i).tube
  have h := shortFlowFieldLipschitz (t := k.nodeTime i) (c := Real.log matchS) (B := b)
    k.step_nonneg hC' (P := parameterBox) ?_ ?_
  · refine ⟨L, B, rfl, rfl, ?_⟩
    have hf (e u : ℝ) :
          checkedStepField (fieldExpr k) (k.nodeTime i) k.step (Real.log matchS) e u =
            stepRhs k i e u := by
      funext Y j
      simp only [checkedStepField, stepRhs, flowStepTime, scaledTime, step_flowInputs_eq,
        Pi.smul_apply, smul_eq_mul]
    constructor
    · intro e he u hu
      have hL := h.1 e he u hu
      rw [hf] at hL
      exact hL
    · intro u hu y hy
      have hB := h.2 u hu y hy
      have hEq : (fun e => checkedStepField (fieldExpr k) (k.nodeTime i) k.step (Real.log matchS) e u y) =
          fun e => stepRhs k i e u y := funext (fun e => congrFun (hf e u) y)
      rw [hEq] at hB
      exact hB
  · intro e he u hu Y hY
    rw [flowStepTime, ← scaledTime, step_flowInputs_eq]
    exact realEnv_mem he (scaledTime_mem k i hu) hY
  · intro e he u hu Y hY j
    rw [flowStepTime, ← scaledTime, step_flowInputs_eq]
    exact fieldExpr_safe_on (k := k) (i := i) (fun _ _ => he)
      (fun _ _ => scaledTime_mem k i hu) (fun _ _ => hY) j

theorem stepInitial_interior_nonempty (k : ArcKind) (i : Fin k.count) :
    (interior (boxSet (k.tubeRow i).initial)).Nonempty := by
  let v : RadialImplosion.State := fun j =>
    (((k.tubeRow i).initial j).lo + ((k.tubeRow i).initial j).hi : ℚ) / 2
  refine ⟨v, ?_⟩
  rw [boxSet, interior_pi_set (Set.toFinite (univ : Set (Fin 3)))]
  intro j _
  change v j ∈ interior (Icc (((k.tubeRow i).initial j).lo : ℝ) (((k.tubeRow i).initial j).hi : ℝ))
  rw [interior_Icc]
  have h : (((k.tubeRow i).initial j).lo : ℝ) < (((k.tubeRow i).initial j).hi : ℝ) := by
    exact_mod_cast k.initial_lower_lt_upper i j
  change (((k.tubeRow i).initial j).lo : ℝ) < v j ∧ v j < (((k.tubeRow i).initial j).hi : ℝ)
  dsimp [v]
  push_cast
  constructor <;> linarith

end ConstantViscosity
