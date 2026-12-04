import ConstantViscosity.MeshFlows

open LeanCert.Core RadialImplosion Set

namespace ConstantViscosity

private def positiveRow (k : ArcKind) (i : ℕ) (r : TubeRow) : Prop :=
  match k with
  | .center | .alternateCenter => 0 < (4 / 5 : ℚ) + (r.tube 0).lo / 16
  | .tail | .alternateTail => (k.stepTime i).hi < 0 ∧ 4 * (k.stepTime i).hi < 5 * (r.tube 1).lo

private instance (k : ArcKind) (i : ℕ) (r : TubeRow) : Decidable (positiveRow k i r) := by
  cases k <;> unfold positiveRow <;> infer_instance

private def checkPositivity (k : ArcKind) : Bool :=
  let rows := k.tubeRows
  (List.range k.count).all fun i => rows[i]?.any fun r => decide (positiveRow k i r)

set_option maxHeartbeats 0 in
private theorem positivity_checked (k : ArcKind) : checkPositivity k = true := by
  cases k <;> decide +native

/-- Every point of every shooting tube, including its boundary, lies in the
positive-denominator region. -/
theorem transportDenominator_pos {k : ArcKind} {i : Fin k.count} {t : ℝ} {z : State}
    (ht : t ∈ k.stepTime i) (hz : z ∈ boxSet (k.tubeRow i).tube) :
    0 < transportDenominator k t z := by
  obtain ⟨r, hr, _⟩ := grid_tube_row k i
  have hrow := List.all_eq_true.mp (positivity_checked k) i.val (List.mem_range.mpr i.isLt)
  change k.tubeRows[i.val]?.any (fun r => decide (positiveRow k i r)) = true at hrow
  rw [hr] at hrow
  have hp := of_decide_eq_true hrow
  have hz' : z ∈ boxSet r.tube := by simpa only [ArcKind.tubeRow, hr, Option.getD_some] using hz
  have hC (h : 0 < (4 / 5 : ℚ) + (r.tube 0).lo / 16) : 0 < b 0 + z 0 / 16 := by
    have hlo := (hz' 0 (mem_univ _)).1
    have hq : (0 : ℚ) < 64 + 5 * (r.tube 0).lo := by linarith
    have hc : (0 : ℝ) < 64 + 5 * ((r.tube 0).lo : ℝ) := by exact_mod_cast hq
    rw [b_zero]
    linarith
  have hT (h : (k.stepTime i).hi < 0 ∧ 4 * (k.stepTime i).hi < 5 * (r.tube 1).lo) :
      0 < 1 + (-1 / t) * z 1 / b 0 := by
    have hneg : ((k.stepTime i).hi : ℝ) < 0 := by exact_mod_cast h.1
    have hc : 4 * ((k.stepTime i).hi : ℝ) < 5 * ((r.tube 1).lo : ℝ) := by
      exact_mod_cast h.2
    have htneg := ht.2.trans_lt hneg
    have hzn := (hz' 1 (mem_univ _)).1
    have hnum : t - (5 / 4) * z 1 < 0 := by linarith [ht.2]
    rw [b_zero, show 1 + (-1 / t) * z 1 / (4 / 5) =
        (t - (5 / 4) * z 1) / t by
          apply (eq_div_iff htneg.ne).2
          calc
            _ = t + (-1 / t * t) * z 1 / (4 / 5) := by ring
            _ = _ := by rw [div_mul_cancel₀ _ htneg.ne]; ring]
    exact div_pos_of_neg_of_neg hnum htneg
  cases k <;> first | exact hC hp | exact hT hp

end ConstantViscosity
