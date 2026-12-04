import ConstantViscosity.CanonicalArcs
import RadialImplosionNumeric.ShortFlowRemainderCertificate

open LeanCert.Core RadialImplosion RadialImplosion.Numeric Set
open scoped NNReal

namespace ConstantViscosity

def stepSlopeCertificate (k : ArcKind) (i : ℕ) (r : TubeRow) : Option ShortFlowFieldBounds :=
  shortFlowFieldBounds (fieldExpr k) (intervalEnv parameterBox (k.stepTime i) r.tube) k.step

private def stepContractingChecked (k : ArcKind) : Bool :=
  let rows := k.tubeRows
  (List.range k.count).all fun i => rows[i]?.any fun r =>
    (stepSlopeCertificate k i r).any fun B => decide (B.state < 1)

set_option maxHeartbeats 0 in
private theorem stepContracting_check (k : ArcKind) : stepContractingChecked k = true := by
  cases k <;> decide +native

theorem stepSlopeCertificate_some (k : ArcKind) (i : Fin k.count) :
    ∃ B, stepSlopeCertificate k i (k.tubeRow i) = some B ∧ B.state < 1 := by
  obtain ⟨r, hr, _⟩ := grid_tube_row k i
  have h := List.all_eq_true.mp (stepContracting_check k) i.val (List.mem_range.mpr i.isLt)
  change k.tubeRows[i.val]?.any (fun r => (stepSlopeCertificate k i r).any
    (fun B => decide (B.state < 1))) = true at h
  rw [hr] at h
  simp only [Option.any_some] at h
  rw [ArcKind.tubeRow, hr, Option.getD_some]
  cases hB : stepSlopeCertificate k i r with
  | none => simp [hB] at h
  | some B => exact ⟨B, rfl, of_decide_eq_true (by simpa only [hB, Option.any_some] using h)⟩

end ConstantViscosity
