import ConstantViscosity.Matching
import ConstantViscosity.AlternateTransportData
import ConstantViscosity.Tubes
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

open Finset LeanCert.Core RadialImplosion RadialImplosion.Numeric Set

namespace ConstantViscosity

/-- The nominal node and its frame, read as exact dyadics. -/
structure ReferenceRow where
  node : RatState
  frame : RatMatrix

private def parseReference (line : String) : Option ReferenceRow := do
  let a ← parseDyadicRow line
  if a.size = 12 then
    some ⟨fun i => a[i.val]?.getD 0, fun i j => a[3 + 3 * i.val + j.val]?.getD 0⟩
  else none

private def parseReferences (s : String) : Array ReferenceRow :=
  (((s.trimAscii.toString.splitOn "\n").mapM parseReference).map List.toArray).getD #[]

private def centerReferenceRows : Array ReferenceRow := parseReferences centerReferenceData
private def tailReferenceRows : Array ReferenceRow := parseReferences tailReferenceData
private def alternateCenterReferenceRows : Array ReferenceRow := parseReferences alternateCenterReferenceData
private def alternateTailReferenceRows : Array ReferenceRow := parseReferences alternateTailReferenceData

private def ArcKind.referenceRows : ArcKind → Array ReferenceRow
  | .center => centerReferenceRows
  | .tail => tailReferenceRows
  | .alternateCenter => alternateCenterReferenceRows
  | .alternateTail => alternateTailReferenceRows

def ArcKind.reference (k : ArcKind) (i : ℕ) : ReferenceRow :=
  (k.referenceRows[i]?).getD ⟨0, 0⟩

def ArcKind.tubeRow (k : ArcKind) (i : Fin k.count) : TubeRow :=
  (k.tubeRows[i.val]?).getD ⟨fun _ => IntervalRat.singleton 0, fun _ => IntervalRat.singleton 0⟩

theorem ArcKind.tubeRow_checked (k : ArcKind) (i : Fin k.count) :
    checkTubeRow k i (k.tubeRow i) = true := by
  obtain ⟨row, hrow, hchecked⟩ := grid_tube_row k i
  simpa only [ArcKind.tubeRow, hrow, Option.getD_some] using hchecked

private def ReferenceRow.rowNorm (r : ReferenceRow) (i : Fin 3) : ℚ :=
  ∑ j : Fin 3, |r.frame i j|

private def referencePadding : ℚ := 2 / 100000000

private def ReferenceMeshValid (k : ArcKind) : Prop :=
  k.referenceRows.size = k.count + 1 ∧
  (k.reference 0).frame = 1 ∧
  (∀ i : Fin (k.count + 1), (k.reference i).frame.det ≠ 0 ∧
    ∀ j, (k.reference i).rowNorm j ≤ 2) ∧
  ∀ (i : Fin k.count) (j : Fin 3),
    ((k.tubeRow i).initial j).lo ≤ (k.reference i).node j - referencePadding ∧
    (k.reference i).node j + referencePadding ≤ ((k.tubeRow i).initial j).hi

private instance (k : ArcKind) : Decidable (ReferenceMeshValid k) := by
  unfold ReferenceMeshValid
  infer_instance

set_option maxHeartbeats 0 in
private theorem referenceMesh_checked (k : ArcKind) : ReferenceMeshValid k := by
  cases k <;> decide +native

theorem ArcKind.reference_initial_frame (k : ArcKind) :
    (k.reference 0).frame = 1 :=
  (referenceMesh_checked k).2.1

theorem ArcKind.initial_lower_lt_upper (k : ArcKind) (i : Fin k.count) (j : Fin 3) :
    ((k.tubeRow i).initial j).lo < ((k.tubeRow i).initial j).hi := by
  obtain ⟨hl, hu⟩ := (referenceMesh_checked k).2.2.2 i j
  have h : 0 < referencePadding := by norm_num [referencePadding]
  linarith

theorem ArcKind.reference_det_ne (k : ArcKind) (i : Fin (k.count + 1)) :
    (k.reference i).frame.det ≠ 0 :=
  ((referenceMesh_checked k).2.2.1 i).1

noncomputable def ReferenceRow.frameEquiv (row : ReferenceRow) (hn : row.frame.det ≠ 0) :
    State ≃ₗ[ℝ] State := by
  have hcast : (row.frame.det : ℝ) = (realMatrix row.frame).det :=
    (Rat.castHom ℝ).map_det row.frame
  have hreal : (realMatrix row.frame).det ≠ 0 := by
    rw [← hcast]
    exact_mod_cast hn
  exact (realMatrix row.frame).toLinearEquiv (Pi.basisFun ℝ (Fin 3))
    (isUnit_iff_ne_zero.mpr hreal)

theorem ReferenceRow.frameEquiv_apply (row : ReferenceRow) (hn : row.frame.det ≠ 0)
    (v : State) : row.frameEquiv hn v = (realMatrix row.frame).mulVec v := by
  simp [frameEquiv, Matrix.toLin_eq_toLin', Matrix.toLin'_apply]

private theorem ReferenceRow.frame_component_bound (row : ReferenceRow) {v : State}
    (hv : ‖v‖ ≤ matchingRadius) (hQ : ∀ i, row.rowNorm i ≤ 2) (i : Fin 3) :
    |(realMatrix row.frame).mulVec v i| ≤ 2 * matchingRadius := by
  have hrad : 0 ≤ matchingRadius := by norm_num [matchingRadius]
  have hx (j : Fin 3) : |v j| ≤ matchingRadius := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm v j).trans hv
  change |∑ j : Fin 3, (realMatrix row.frame i j) * v j| ≤ _
  calc
    _ ≤ ∑ j : Fin 3, |(realMatrix row.frame i j) * v j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 3, |(row.frame i j : ℝ)| * matchingRadius := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
    _ = (row.rowNorm i : ℝ) * matchingRadius := by
      simp [rowNorm, Finset.sum_mul, Rat.cast_abs]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hQ i) hrad

theorem ArcKind.reference_displacement_le (k : ArcKind) (i : Fin k.count) {v : State}
    (hv : ‖v‖ ≤ matchingRadius) :
    ‖(realMatrix (k.reference i).frame).mulVec v‖ ≤ 2 * matchingRadius := by
  have hQ : ∀ j, (k.reference i).rowNorm j ≤ 2 := ((referenceMesh_checked k).2.2.1 i.castSucc).2
  exact (pi_norm_le_iff_of_nonneg (by norm_num [matchingRadius])).mpr fun j => by
    rw [Real.norm_eq_abs]
    exact ReferenceRow.frame_component_bound (k.reference i) hv hQ j

/-- Each reference frame maps the whole shooting cube into its checked input box. -/
theorem ArcKind.reference_node_mem (k : ArcKind) (i : Fin k.count) {v : State}
    (hv : ‖v‖ ≤ matchingRadius) :
    realVector (k.reference i).node + (realMatrix (k.reference i).frame).mulVec v ∈
      boxSet (k.tubeRow i).initial := by
  let row := k.reference i
  have hQ : ∀ j, row.rowNorm j ≤ 2 := ((referenceMesh_checked k).2.2.1 i.castSucc).2
  intro j _
  change ((k.tubeRow i).initial j).lo ≤
      (row.node j : ℝ) + (realMatrix row.frame).mulVec v j ∧
    (row.node j : ℝ) + (realMatrix row.frame).mulVec v j ≤ ((k.tubeRow i).initial j).hi
  obtain ⟨hL, hU⟩ := (referenceMesh_checked k).2.2.2 i j
  have hpad : (referencePadding : ℝ) = 2 * matchingRadius := by
    norm_num [referencePadding, matchingRadius]
  have hL' : (((k.tubeRow i).initial j).lo : ℝ) ≤ (row.node j : ℝ) - 2 * matchingRadius := by
    rw [← hpad]
    exact_mod_cast hL
  have hU' : (row.node j : ℝ) + 2 * matchingRadius ≤ (((k.tubeRow i).initial j).hi : ℝ) := by
    rw [← hpad]
    exact_mod_cast hU
  obtain ⟨hl, hu⟩ := abs_le.mp (row.frame_component_bound hv hQ j)
  exact ⟨by linarith, by linarith⟩

end ConstantViscosity
