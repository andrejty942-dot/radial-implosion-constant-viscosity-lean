import ConstantViscosity.FlowFields
import ConstantViscosity.AlternateTubeData
import ConstantViscosity.TubeData
import ConstantViscosity.Transport
import RadialImplosion.FlowTube

open LeanCert.Core Set RadialImplosion RadialImplosion.Numeric

namespace ConstantViscosity

def ArcKind.count : ArcKind → ℕ
  | .center => 768
  | .tail => 4096
  | .alternateCenter => 896
  | .alternateTail => 4608

def ArcKind.start : ArcKind → ℚ
  | .center | .alternateCenter => 0
  | .tail | .alternateTail => -50

def ArcKind.step : ArcKind → ℚ
  | .center => 1 / 768
  | .tail => (50 - 5000 / 467) / 4096
  | .alternateCenter => 1 / 896
  | .alternateTail => (50 - 5000 / 467) / 4608

theorem ArcKind.step_nonneg (k : ArcKind) : 0 ≤ k.step := by
  cases k <;> norm_num [ArcKind.step]

def ArcKind.nodeTime (k : ArcKind) (i : ℕ) : ℚ := k.start + i * k.step

def ArcKind.stepTime (k : ArcKind) (i : ℕ) : IntervalRat :=
  ⟨k.nodeTime i, k.nodeTime i + k.step, le_add_of_nonneg_right k.step_nonneg⟩

def ArcKind.stepDuration (k : ArcKind) : IntervalRat :=
  ⟨0, k.step, k.step_nonneg⟩

def parameterBox : IntervalRat :=
  ⟨0.5387308000335, 0.5387308200335, by norm_num⟩

structure TubeRow where
  initial : StateBox
  tube : StateBox

private def intervalFrom (a : Array ℚ) (low high : ℕ) : IntervalRat :=
  let l := a[low]?.getD 0
  let h := a[high]?.getD 0
  ⟨min l h, max l h, (min_le_left _ _).trans (le_max_left _ _)⟩

private def parseTubeRows (s : String) : Option (Array TubeRow) := do
  let rows ← (s.trimAscii.toString.splitOn "\n").mapM fun line => do
    let a ← parseDyadicRow line
    if a.size = 12 then
      some ⟨fun i => intervalFrom a i (3 + i), fun i => intervalFrom a (6 + i) (9 + i)⟩
    else none
  return rows.toArray

def ArcKind.tubeRows : ArcKind → Array TubeRow
  | .center => (parseTubeRows centerTubeData).getD #[]
  | .tail => (parseTubeRows tailTubeData).getD #[]
  | .alternateCenter => (parseTubeRows alternateCenterTubeData).getD #[]
  | .alternateTail => (parseTubeRows alternateTailTubeData).getD #[]

def checkTubeAxis (duration initial tube slope : IntervalRat) : Bool :=
  let image := initial.add (duration.mul slope)
  decide (tube.lo < image.lo ∧ image.hi < tube.hi)

def checkTubeRow (k : ArcKind) (i : ℕ) (r : TubeRow) : Bool :=
  let env := intervalEnv parameterBox (k.stepTime i) r.tube
  (List.finRange 3).all fun j =>
    (expressionJetHead env (fieldExpr k j)).any
      (checkTubeAxis k.stepDuration (r.initial j) (r.tube j))

def checkGrid (k : ArcKind) : Bool :=
  decide (k.tubeRows.size = k.count) &&
    (List.range k.count).all (fun i => (k.tubeRows[i]?).any (checkTubeRow k i))

set_option maxHeartbeats 0 in
theorem grid_checked (k : ArcKind) : checkGrid k = true := by
  cases k <;> decide +native

theorem grid_tube_row (k : ArcKind) (i : Fin k.count) :
    ∃ r, k.tubeRows[i.val]? = some r ∧ checkTubeRow k i r = true := by
  have h := grid_checked k
  have hrow := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2) i
    (List.mem_range.mpr i.isLt)
  cases he : k.tubeRows[i.val]? with
  | none => simp [he] at hrow
  | some r => exact ⟨r, rfl, by simpa [he] using hrow⟩

theorem axis_push_mem {duration initial tube slope : IntervalRat} {u y w : ℝ}
    (hcheck : checkTubeAxis duration initial tube slope = true)
    (hu : u ∈ duration) (hy : y ∈ initial) (hw : w ∈ slope) :
    y + u * w ∈ interior tube.toSet := by
  have hgap : tube.lo < (initial.add (duration.mul slope)).lo ∧
      (initial.add (duration.mul slope)).hi < tube.hi := of_decide_eq_true hcheck
  have hmem := IntervalRat.mem_add hy (IntervalRat.mem_mul hu hw)
  rw [IntervalRat.toSet, interior_Icc]
  exact ⟨(by exact_mod_cast hgap.1 : (tube.lo : ℝ) < _).trans_le hmem.1,
    hmem.2.trans_lt (by exact_mod_cast hgap.2)⟩

theorem tube_inclusion [ProfileNormalization] {k : ArcKind} {i : ℕ} {r : TubeRow}
    (hcheck : checkTubeRow k i r = true) (he : epsilon ∈ parameterBox)
    {t u : ℝ} {y z : RadialImplosion.State} (ht : t ∈ k.stepTime i) (hu : u ∈ k.stepDuration)
    (hy : y ∈ boxSet r.initial) (hz : z ∈ boxSet r.tube) :
    y + u • field k t z ∈ interior (boxSet r.tube) := by
  rw [boxSet, interior_pi_set (Set.toFinite Set.univ)]
  intro j _
  change (y j + u * field k t z j) ∈ interior (r.tube j).toSet
  have h := List.all_eq_true.mp hcheck j (by simp)
  let env := intervalEnv parameterBox (k.stepTime i) r.tube
  change (expressionJetHead env (fieldExpr k j)).any _ = true at h
  cases hs : expressionJetHead env (fieldExpr k j) with
  | none => simp [hs] at h
  | some K =>
    simp only [hs, Option.any_some] at h
    have hK := (jetHead_sound (S := (univ : Set Unit))
      (ρ := fun _ => realEnv epsilon t z) (fun _ _ => realEnv_mem he ht hz) _ hs).2 () (mem_univ _)
    rw [fieldExpr_eval] at hK
    exact axis_push_mem h hu (hy j (mem_univ _)) hK

end ConstantViscosity
