import RadialImplosionNumeric.SchurEnclosure
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open LeanCert.Core

namespace RadialImplosion.Numeric

def determinantBox (A : MatrixBox) : IntervalRat :=
  let p := (A 0 0).mul (((A 1 1).mul (A 2 2)).sub ((A 1 2).mul (A 2 1)))
  let q := (A 0 1).mul (((A 1 2).mul (A 2 0)).sub ((A 1 0).mul (A 2 2)))
  let r := (A 0 2).mul (((A 1 0).mul (A 2 1)).sub ((A 1 1).mul (A 2 0)))
  (p.add q).add r

theorem mem_determinantBox {A : MatrixBox} {M : StateMatrix} (h : ∀ i j, M i j ∈ A i j) :
    M.det ∈ determinantBox A := by
  unfold determinantBox
  have hm := IntervalRat.mem_add (IntervalRat.mem_add
    (IntervalRat.mem_mul (h 0 0) (IntervalRat.mem_sub
      (IntervalRat.mem_mul (h 1 1) (h 2 2)) (IntervalRat.mem_mul (h 1 2) (h 2 1))))
    (IntervalRat.mem_mul (h 0 1) (IntervalRat.mem_sub
      (IntervalRat.mem_mul (h 1 2) (h 2 0)) (IntervalRat.mem_mul (h 1 0) (h 2 2)))))
    (IntervalRat.mem_mul (h 0 2) (IntervalRat.mem_sub
      (IntervalRat.mem_mul (h 1 0) (h 2 1)) (IntervalRat.mem_mul (h 1 1) (h 2 0))))
  convert hm using 1
  rw [Matrix.det_fin_three]
  ring

private def adjugateBox (A : MatrixBox) : MatrixBox := fun i j =>
  let r := j.succAbove
  let c := i.succAbove
  let m := ((A (r 0) (c 0)).mul (A (r 1) (c 1))).sub
    ((A (r 0) (c 1)).mul (A (r 1) (c 0)))
  if (i.val + j.val) % 2 = 0 then m else m.neg

private theorem mem_adjugateBox {A : MatrixBox} {M : StateMatrix} (h : ∀ i j, M i j ∈ A i j)
    (i j : Fin 3) : M.adjugate i j ∈ adjugateBox A i j := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_two]
  have hm := IntervalRat.mem_sub
    (IntervalRat.mem_mul (h (j.succAbove 0) (i.succAbove 0)) (h (j.succAbove 1) (i.succAbove 1)))
    (IntervalRat.mem_mul (h (j.succAbove 0) (i.succAbove 1)) (h (j.succAbove 1) (i.succAbove 0)))
  have sign : ((-1 : ℝ) ^ (j + i : ℕ)) = if (i.val + j.val) % 2 = 0 then 1 else -1 := by
    fin_cases i <;> fin_cases j <;> norm_num
  rw [sign]
  by_cases hs : (i.val + j.val) % 2 = 0
  · simpa only [adjugateBox, hs, if_true, one_mul, Matrix.submatrix_apply] using hm
  · simpa only [adjugateBox, hs, if_false, neg_one_mul, Matrix.submatrix_apply] using
      IntervalRat.mem_neg hm

/-- Interval adjugate divided by the determinant, only when zero is excluded. -/
def inverseAdjugateBox (A : MatrixBox) : Option MatrixBox :=
  let D := determinantBox A
  if h : D.containsZero then none
  else some (fun i j => (IntervalRat.invNonzero ⟨D, h⟩).mul (adjugateBox A i j))

theorem inverseAdjugateBox_sound {A : MatrixBox} {M : StateMatrix} {B : MatrixBox}
    (hM : ∀ i j, M i j ∈ A i j) (hB : inverseAdjugateBox A = some B) :
    (0 : ℝ) ∉ determinantBox A ∧ ∀ i j, (M⁻¹) i j ∈ B i j := by
  unfold inverseAdjugateBox at hB
  dsimp only at hB
  split at hB
  · contradiction
  rename_i hD
  have hzero : (0 : ℝ) ∉ determinantBox A := by
    intro h
    apply hD
    unfold IntervalRat.containsZero
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have hdet := mem_determinantBox hM
  have hn : M.det ≠ 0 := fun h => hzero (h ▸ hdet)
  injection hB with hB
  subst B
  refine ⟨hzero, fun i j => ?_⟩
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact IntervalRat.mem_mul (IntervalRat.mem_invNonzero (I := ⟨determinantBox A, hD⟩) hdet hn)
    (mem_adjugateBox hM i j)

def SchurInput.checkAdjugate (D : SchurInput) (C T : MatrixBox) (E F cap : RatState) : Bool :=
  (inverseAdjugateBox (D.matrixBox C T)).any fun P =>
    decide (∀ j, (boxMagnitude P).mulVec (D.rhsBound E F) j ≤ cap j)

private theorem schur_matrix_mem {D : SchurInput} {C T : StateMatrix} {Sc St : MatrixBox}
    (hC : ∀ i j, C i j ∈ Sc i j) (hT : ∀ i j, T i j ∈ St i j) (i j : Fin 3) :
    D.matrix C T i j ∈ D.matrixBox Sc St i j :=
  IntervalRat.mem_add (IntervalRat.mem_add
    (mem_intervalProduct (fun k l => IntervalRat.mem_singleton (D.center k l)) hC i j)
    (mem_intervalProduct (fun k l => IntervalRat.mem_singleton (D.tail k l)) hT i j))
    (IntervalRat.mem_singleton _)

theorem checkedAdjugate_bounds {D : SchurInput} {C T : StateMatrix} {Sc St : MatrixBox}
    {E F cap : RatState} (hC : ∀ i j, C i j ∈ Sc i j) (hT : ∀ i j, T i j ∈ St i j)
    (h : D.checkAdjugate Sc St E F cap = true) :
    (0 : ℝ) ∉ determinantBox (D.matrixBox Sc St) ∧
    ∀ x : State, (∀ j, |x j| ≤ (D.rhsBound E F j : ℝ)) →
      ∀ j, |((D.matrix C T)⁻¹).mulVec x j| ≤ (cap j : ℝ) := by
  unfold SchurInput.checkAdjugate at h
  cases hInv : inverseAdjugateBox (D.matrixBox Sc St) with
  | none => simp [hInv] at h
  | some B =>
    have hc : ∀ j, (boxMagnitude B).mulVec (D.rhsBound E F) j ≤ cap j := by
      simpa only [hInv, Option.any_some, decide_eq_true_eq] using h
    obtain ⟨hd, hB⟩ := inverseAdjugateBox_sound (schur_matrix_mem (D := D) hC hT) hInv
    exact ⟨hd, fun x hx j => (interval_abs_mulVec_le hB hx j).trans (by exact_mod_cast hc j)⟩

theorem checkedAdjugate_det_ne {D : SchurInput} {C T : StateMatrix} {Sc St : MatrixBox}
    {E F cap : RatState} (hC : ∀ i j, C i j ∈ Sc i j) (hT : ∀ i j, T i j ∈ St i j)
    (h : D.checkAdjugate Sc St E F cap = true) : (D.matrix C T).det ≠ 0 :=
  fun hz => (checkedAdjugate_bounds hC hT h).1 (hz ▸ mem_determinantBox (schur_matrix_mem hC hT))

theorem schur_adjugate_parameter_bound {D : SchurInput} {C T : StateMatrix} {Sc St : MatrixBox}
    {E F cap : RatState} {p ec et g : State}
    (hC : ∀ i j, C i j ∈ Sc i j) (hT : ∀ i j, T i j ∈ St i j)
    (hEc : ∀ i, |ec i| ≤ (E i : ℝ)) (hEt : ∀ i, |et i| ≤ (F i : ℝ))
    (hg : ∀ i, |g i| ≤ (D.localError i : ℝ))
    (hEq : (D.matrix C T).mulVec p = -(g + (realMatrix D.center).mulVec ec + (realMatrix D.tail).mulVec et))
    (hc : D.checkAdjugate Sc St E F cap = true) : ∀ i, |p i| ≤ (cap i : ℝ) := by
  let w := g + (realMatrix D.center).mulVec ec + (realMatrix D.tail).mulVec et
  have hw (i : Fin 3) : |(-w) i| ≤ (D.rhsBound E F i : ℝ) := by
    change |-(g i + (realMatrix D.center).mulVec ec i + (realMatrix D.tail).mulVec et i)| ≤ _
    rw [abs_neg]
    unfold SchurInput.rhsBound
    push_cast
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (hg i) (rat_abs_mulVec_le D.center hEc i))) (rat_abs_mulVec_le D.tail hEt i))
  have hdet := isUnit_iff_ne_zero.mpr (checkedAdjugate_det_ne hC hT hc)
  have hp : ((D.matrix C T)⁻¹).mulVec (-w) = p := by
    rw [← hEq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  simpa only [hp] using (checkedAdjugate_bounds hC hT hc).2 (-w) hw

end RadialImplosion.Numeric
