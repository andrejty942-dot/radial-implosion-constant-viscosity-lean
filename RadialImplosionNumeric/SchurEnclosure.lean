import RadialImplosionNumeric.TransportEnclosure

open LeanCert.Core

namespace RadialImplosion.Numeric

def boxMagnitude (M : MatrixBox) : RatMatrix := fun i j => (M i j).maxAbs
def ratAbsoluteMatrix (M : RatMatrix) : RatMatrix := fun i j => |M i j|

theorem interval_abs_mulVec_le {M : StateMatrix} {B : MatrixBox} {x : State} {cap : RatState}
    (hM : ∀ i j, M i j ∈ B i j) (hx : ∀ j, |x j| ≤ (cap j : ℝ)) (i : Fin 3) :
    |M.mulVec x i| ≤ ((boxMagnitude B).mulVec cap i : ℝ) := by
  apply (abs_matvec_le M x (realVector cap) hx i).trans
  simp only [Matrix.mulVec, dotProduct, absoluteMatrix, realVector, boxMagnitude, Rat.cast_sum, Rat.cast_mul]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (IntervalRat.abs_le_maxAbs (hM i j)) ((abs_nonneg (x j)).trans (hx j))

private theorem pointMatrix_mem (M : RatMatrix) (i j : Fin 3) : realMatrix M i j ∈ pointMatrix M i j :=
  IntervalRat.mem_singleton _

theorem rat_abs_mulVec_le (M : RatMatrix) {x : State} {cap : RatState}
    (hx : ∀ j, |x j| ≤ (cap j : ℝ)) (i : Fin 3) :
    |(realMatrix M).mulVec x i| ≤ ((ratAbsoluteMatrix M).mulVec cap i : ℝ) := by
  simpa only [dotProduct, Matrix.mulVec, Rat.cast_sum, Rat.cast_mul, Rat.cast_abs,
      realMatrix, realVector, absoluteMatrix, ratAbsoluteMatrix] using
    abs_matvec_le (realMatrix M) x (realVector cap) hx i

theorem transport_node_norm_le (A : ArcTransportInput) (cap : RatState) {i n : ℕ} (hi : i ≤ n)
    {p e : State} (hp : ∀ j, |p j| ≤ (cap j : ℝ))
    (he : ∀ j, |e j| ≤ transportErrorBound A.M A.error i j) :
    ‖(A.sensitivity i).mulVec p + e‖ ≤ ((A.compute cap n).2 : ℝ) := by
  obtain ⟨hS, hE⟩ := transport_enclosure A cap i
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro j
  rw [Real.norm_eq_abs]
  change |(A.sensitivity i).mulVec p j + e j| ≤ _
  have hnode : (((A.compute cap i).1.nodeBound cap : ℚ) : ℝ) ≤ ((A.compute cap n).2 : ℝ) := by
    exact_mod_cast nodeBound_le_running_max A cap hi
  apply le_trans (abs_add_le _ _)
  apply (add_le_add (interval_abs_mulVec_le hS hp j) ((he j).trans (hE j))).trans
  apply le_trans ?_ hnode
  have h : (((A.compute cap i).1.error j +
      (boxMagnitude (A.compute cap i).1.sensitivity).mulVec cap j : ℚ) : ℝ) ≤
      ((A.compute cap i).1.nodeBound cap : ℝ) := by
    exact_mod_cast le_maxCoordinate
      (fun l => (A.compute cap i).1.error l + (boxMagnitude (A.compute cap i).1.sensitivity).mulVec cap l) j
  simpa only [Rat.cast_add, add_comm] using h

structure SchurInput where
  center : RatMatrix
  tail : RatMatrix
  parameter : RatMatrix
  localError : RatState
  preconditioner : RatMatrix
  deriving Inhabited

def SchurInput.matrix (D : SchurInput) (C T : StateMatrix) : StateMatrix :=
  (realMatrix D.center) * C + (realMatrix D.tail) * T + realMatrix D.parameter

def SchurInput.matrixBox (D : SchurInput) (C T : MatrixBox) : MatrixBox := fun i j =>
  (((intervalProduct (pointMatrix D.center) C i j).add
    (intervalProduct (pointMatrix D.tail) T i j)).add (IntervalRat.singleton (D.parameter i j)))

def SchurInput.inverseDefect (D : SchurInput) (C T : MatrixBox) : MatrixBox := fun i j =>
  (IntervalRat.singleton (if i = j then 1 else 0)).sub
    (intervalProduct (pointMatrix D.preconditioner) (D.matrixBox C T) i j)

def SchurInput.rhsBound (D : SchurInput) (E F : RatState) : RatState := fun i =>
  D.localError i + (ratAbsoluteMatrix D.center).mulVec E i + (ratAbsoluteMatrix D.tail).mulVec F i

def SchurInput.rowBound (D : SchurInput) (C T : MatrixBox) : ℚ :=
  maxCoordinate ((boxMagnitude (D.inverseDefect C T)).mulVec (fun _ => 1))

def SchurInput.preconditionedRhs (D : SchurInput) (E F : RatState) : RatState :=
  (ratAbsoluteMatrix D.preconditioner).mulVec (D.rhsBound E F)

private theorem SchurInput.matrix_mem {D : SchurInput} {C T : StateMatrix} {Sc St : MatrixBox}
    (hC : ∀ i j, C i j ∈ Sc i j) (hT : ∀ i j, T i j ∈ St i j) (i j : Fin 3) :
    D.matrix C T i j ∈ D.matrixBox Sc St i j :=
  IntervalRat.mem_add (IntervalRat.mem_add (mem_intervalProduct (pointMatrix_mem D.center) hC i j)
    (mem_intervalProduct (pointMatrix_mem D.tail) hT i j)) (IntervalRat.mem_singleton _)

private theorem SchurInput.inverseDefect_mem {D : SchurInput} {C T : StateMatrix} {Sc St : MatrixBox}
    (hC : ∀ i j, C i j ∈ Sc i j) (hT : ∀ i j, T i j ∈ St i j) (i j : Fin 3) :
    ((1 : StateMatrix) - realMatrix D.preconditioner * D.matrix C T) i j ∈ D.inverseDefect Sc St i j := by
  simp only [Matrix.sub_apply, Matrix.one_apply, SchurInput.inverseDefect]
  have h : (if i = j then (1 : ℝ) else 0) ∈ IntervalRat.singleton (if i = j then 1 else 0) := by
    split_ifs <;> simp [IntervalRat.mem_def, IntervalRat.singleton]
  exact IntervalRat.mem_sub h (mem_intervalProduct (pointMatrix_mem D.preconditioner)
    (D.matrix_mem hC hT) i j)

/-- Turn the verified matrix residual `I - H S` into componentwise bounds
on the exact parameter displacement. `H` is a rational preconditioner. -/
theorem schur_parameter_bound {D : SchurInput} {C T : StateMatrix} {Sc St : MatrixBox}
    {E F cap : RatState} {U : ℚ} {p ec et g : State}
    (hC : ∀ i j, C i j ∈ Sc i j) (hT : ∀ i j, T i j ∈ St i j)
    (hEc : ∀ i, |ec i| ≤ (E i : ℝ)) (hEt : ∀ i, |et i| ≤ (F i : ℝ))
    (hg : ∀ i, |g i| ≤ (D.localError i : ℝ))
    (hEq : (D.matrix C T).mulVec p = -(g + (realMatrix D.center).mulVec ec + (realMatrix D.tail).mulVec et))
    (hq : D.rowBound Sc St < 1)
    (hU : ∀ i, D.preconditionedRhs E F i ≤ (1 - D.rowBound Sc St) * U)
    (hcap : ∀ i, D.preconditionedRhs E F i + D.rowBound Sc St * U ≤ cap i) :
    ∀ i, |p i| ≤ (cap i : ℝ) := by
  let H := realMatrix D.preconditioner
  let K : StateMatrix := 1 - H * D.matrix C T
  let w := g + (realMatrix D.center).mulVec ec + (realMatrix D.tail).mulVec et
  let q : ℝ := ↑(D.rowBound Sc St)
  let v (i : Fin 3) : ℝ := D.preconditionedRhs E F i
  have hw (i : Fin 3) : |w i| ≤ (D.rhsBound E F i : ℝ) := by
    change |g i + (realMatrix D.center).mulVec ec i + (realMatrix D.tail).mulVec et i| ≤ _
    unfold SchurInput.rhsBound
    push_cast
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (hg i) (rat_abs_mulVec_le D.center hEc i))) (rat_abs_mulVec_le D.tail hEt i))
  have heq : p = -(H.mulVec w) + K.mulVec p := by
    change p = -(H.mulVec w) + (1 - H * D.matrix C T).mulVec p
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hEq, Matrix.mulVec_neg]
    change p = -(H.mulVec w) + (p - -(H.mulVec w))
    abel
  have hrow (i : Fin 3) : ∑ j, |K i j| ≤ q := by
    have hb : (∑ j, |K i j|) ≤ (((boxMagnitude (D.inverseDefect Sc St)).mulVec (fun _ => 1) i : ℚ) : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, mul_one, Rat.cast_sum, boxMagnitude]
      exact Finset.sum_le_sum fun j _ => IntervalRat.abs_le_maxAbs (D.inverseDefect_mem hC hT i j)
    apply hb.trans
    change _ ≤ ((D.rowBound Sc St : ℚ) : ℝ)
    exact_mod_cast le_maxCoordinate ((boxMagnitude (D.inverseDefect Sc St)).mulVec (fun _ => 1)) i
  have hq₀ : 0 ≤ q := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hrow 0)
  have hq' : q < 1 := by
    change ((D.rowBound Sc St : ℚ) : ℝ) < 1
    exact_mod_cast hq
  have hp (i : Fin 3) : |p i| ≤ v i + q * ‖p‖ := by
    nth_rw 1 [heq]
    change |-(H.mulVec w i) + K.mulVec p i| ≤ _
    calc
      _ ≤ |H.mulVec w i| + |K.mulVec p i| := by simpa only [abs_neg] using abs_add_le (-(H.mulVec w i)) (K.mulVec p i)
      _ ≤ v i + q * ‖p‖ := by
        apply add_le_add (rat_abs_mulVec_le D.preconditioner hw i)
        have hb j : |p j| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm p j
        have hd := abs_matvec_le K p (fun _ => ‖p‖) hb i
        simp only [Matrix.mulVec, dotProduct, absoluteMatrix, ← Finset.sum_mul] at hd
        exact hd.trans (mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg _))
  have hU' (i : Fin 3) : v i ≤ (1 - q) * (U : ℝ) := by
    change ((D.preconditionedRhs E F i : ℚ) : ℝ) ≤ (1 - ↑(D.rowBound Sc St)) * (U : ℝ)
    exact_mod_cast hU i
  have hnorm : ‖p‖ ≤ (1 - q) * (U : ℝ) + q * ‖p‖ := (pi_norm_le_iff_of_nonempty p).mpr fun i => by
    rw [Real.norm_eq_abs]
    exact (hp i).trans (add_le_add (hU' i) le_rfl)
  have hsize : ‖p‖ ≤ (U : ℝ) := by
    exact le_of_mul_le_mul_left (show (1 - q) * ‖p‖ ≤ (1 - q) * U by linarith) (sub_pos.mpr hq')
  intro i
  have hc : v i + q * (U : ℝ) ≤ (cap i : ℝ) := by
    change ((D.preconditionedRhs E F i : ℚ) : ℝ) + ↑(D.rowBound Sc St) * (U : ℝ) ≤ (cap i : ℝ)
    exact_mod_cast hcap i
  exact (hp i).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hsize hq₀)).trans hc)

theorem schur_matrix_injective {D : SchurInput} {C T : StateMatrix} {Sc St : MatrixBox}
    (hC : ∀ i j, C i j ∈ Sc i j) (hT : ∀ i j, T i j ∈ St i j)
    (hq : D.rowBound Sc St < 1) : Function.Injective (D.matrix C T).mulVec := by
  intro x y hxy
  have hzero : (D.matrix C T).mulVec (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  let D₀ := {D with localError := 0}
  have hR : D₀.preconditionedRhs 0 0 = 0 := by
    have hz : D₀.rhsBound 0 0 = 0 := by
      funext i
      simp [SchurInput.rhsBound, D₀, Matrix.mulVec_zero]
    rw [SchurInput.preconditionedRhs, hz, Matrix.mulVec_zero]
  have hlinear : (D₀.matrix C T).mulVec (x - y) =
      -(0 + (realMatrix D₀.center).mulVec 0 + (realMatrix D₀.tail).mulVec 0) := by
    simpa [D₀, SchurInput.matrix, Matrix.mulVec_zero] using hzero
  have hb := schur_parameter_bound (D := D₀) (E := 0) (F := 0) (cap := 0) (U := 0)
    hC hT (fun _ => by simp) (fun _ => by simp) (fun _ => by simp [D₀]) hlinear hq
    (fun _ => by simp [hR]) (fun _ => by simp [hR])
  apply sub_eq_zero.mp
  funext i
  exact abs_eq_zero.mp (le_antisymm (by simpa using hb i) (abs_nonneg _))

end RadialImplosion.Numeric
