import ConstantViscosity.ReferenceMesh

open Finset LeanCert.Core RadialImplosion RadialImplosion.Numeric

namespace ConstantViscosity

private def terminalS : ℚ := 467 / 5000

private def terminalMatrix : RatMatrix :=
  ![![0, 16 * terminalS, 0],
    ![0, -terminalS / 4, -20 * terminalS ^ 2],
    ![4, 0, 0]]

private def terminalLogCoeff : RatState := ![0, 0, 12 / 5]

private theorem terminalMap_eq (p : Parameter) (z : State) :
    terminalMap p z = (realMatrix terminalMatrix).mulVec z +
      Real.log matchS • realVector terminalLogCoeff := by
  funext i
  fin_cases i <;>
    norm_num [terminalMap, tailTerminal, a_zero, b_zero, sigma_zero, terminalMatrix, terminalS,
      terminalLogCoeff, realMatrix, realVector, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      matchS, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem terminalMap_continuous (p : Parameter) : Continuous (terminalMap p) := by
  have hlin : Continuous (fun z : State => (realMatrix terminalMatrix).mulVec z) := by
    change Continuous ((realMatrix terminalMatrix).toLin' : State → State)
    exact LinearMap.continuous_of_finiteDimensional _
  rw [funext (terminalMap_eq p)]
  exact hlin.add continuous_const

private def centerFinalReference : ReferenceRow := ArcKind.center.reference 768
private def tailFinalReference : ReferenceRow := ArcKind.tail.reference 4096

private def terminalNominal (C T : ReferenceRow) : RatState :=
  terminalMatrix.mulVec T.node - C.node

private def terminalNominalBox (C T : ReferenceRow) (i : Fin 3) : IntervalRat :=
  (IntervalRat.singleton (terminalNominal C T i)).add
    (matchLogBox.mul (IntervalRat.singleton (terminalLogCoeff i)))

private def terminalFrameError (T : ReferenceRow) (D : SchurInput) : RatMatrix :=
  terminalMatrix * T.frame - D.tail

def TerminalAffineValid (C T : ReferenceRow) (D : SchurInput) : Prop :=
  D.center = -C.frame ∧ D.parameter = 0 ∧
  ∀ i, (terminalNominalBox C T i).maxAbs + (1 / 100000000 : ℚ) *
    (∑ j : Fin 3, |terminalFrameError T D i j|) ≤ D.localError i

instance (C T : ReferenceRow) (D : SchurInput) : Decidable (TerminalAffineValid C T D) := by
  unfold TerminalAffineValid
  infer_instance

private theorem terminalNominal_mem (C T : ReferenceRow) (i : Fin 3) :
    (realVector (terminalNominal C T) + Real.log matchS • realVector terminalLogCoeff) i ∈
      terminalNominalBox C T i := by
  exact IntervalRat.mem_add (IntervalRat.mem_singleton (terminalNominal C T i))
    (IntervalRat.mem_mul matchLog_mem (IntervalRat.mem_singleton (terminalLogCoeff i)))

private theorem terminal_defect_eq {C T : ReferenceRow} {D : SchurInput}
    (h : TerminalAffineValid C T D) (p δ vCenter vTail : State) :
    terminalMap p (realVector T.node +
      (realMatrix T.frame).mulVec vTail) -
      (realVector C.node + (realMatrix C.frame).mulVec vCenter) -
      ((realMatrix D.center).mulVec vCenter +
        (realMatrix D.tail).mulVec vTail +
        (realMatrix D.parameter).mulVec δ) =
    realVector (terminalNominal C T) + Real.log matchS • realVector terminalLogCoeff +
      (realMatrix (terminalFrameError T D)).mulVec vTail := by
  have hnom : realVector (terminalNominal C T) =
      (realMatrix terminalMatrix).mulVec (realVector T.node) -
        realVector C.node := by
    ext i
    simp [terminalNominal, realMatrix, realVector, Matrix.mulVec, dotProduct, Rat.cast_sum]
  have hcomp : realMatrix (terminalMatrix * T.frame) =
      realMatrix terminalMatrix * realMatrix T.frame :=
    (Rat.castHom ℝ).mapMatrix.map_mul _ _
  have hframe : realMatrix (terminalFrameError T D) =
      realMatrix (terminalMatrix * T.frame) - realMatrix D.tail := by
    unfold terminalFrameError
    exact (Rat.castHom ℝ).mapMatrix.map_sub (terminalMatrix * T.frame) D.tail
  have hcenter : realMatrix D.center = -realMatrix C.frame := by
    rw [h.1]
    ext i j
    simp [realMatrix]
  have hparam : realMatrix D.parameter = 0 := by
    rw [h.2.1]
    exact (Rat.castHom ℝ).mapMatrix.map_zero
  rw [terminalMap_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec, hnom, hframe, hcomp,
    hcenter, hparam, Matrix.neg_mulVec, Matrix.zero_mulVec, Matrix.sub_mulVec, add_zero]
  abel

/-- The affine terminal row on the exact reference frames of the constant-viscosity mesh. -/
theorem terminal_defect_bound_of_check {C T : ReferenceRow} {D : SchurInput}
    (h : TerminalAffineValid C T D) (p δ vCenter vTail : State) (hv : ‖vTail‖ ≤ matchingRadius)
    (i : Fin 3) :
    |(terminalMap p (realVector T.node +
        (realMatrix T.frame).mulVec vTail) -
      (realVector C.node +
        (realMatrix C.frame).mulVec vCenter) -
      ((realMatrix D.center).mulVec vCenter +
        (realMatrix D.tail).mulVec vTail +
        (realMatrix D.parameter).mulVec δ)) i| ≤
      (D.localError i : ℝ) := by
  rw [terminal_defect_eq h]
  have hvj (j : Fin 3) : |vTail j| ≤ matchingRadius := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm vTail j).trans hv
  have hrow :
      |(realMatrix (terminalFrameError T D)).mulVec vTail i| ≤
        matchingRadius * (∑ j : Fin 3, |(terminalFrameError T D i j : ℝ)|) := by
    change |∑ j : Fin 3, (terminalFrameError T D i j : ℝ) * vTail j| ≤ _
    rw [Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul, mul_comm matchingRadius]
    exact mul_le_mul_of_nonneg_left (hvj j) (abs_nonneg _)
  have hcert : (((terminalNominalBox C T i).maxAbs + (1 / 100000000 : ℚ) *
      (∑ j : Fin 3, |terminalFrameError T D i j|) : ℚ) : ℝ) ≤ (D.localError i : ℝ) :=
    Rat.cast_le.mpr (h.2.2 i)
  have hrad : (((1 / 100000000 : ℚ)) : ℝ) = matchingRadius := by norm_num [matchingRadius]
  simp only [Rat.cast_add, Rat.cast_mul, hrad, Rat.cast_sum, Rat.cast_abs] at hcert
  exact (abs_add_le _ _).trans
    ((add_le_add (IntervalRat.abs_le_maxAbs (terminalNominal_mem C T i)) hrow).trans hcert)

set_option maxHeartbeats 0 in
theorem terminalAffine_checked :
    TerminalAffineValid centerFinalReference tailFinalReference terminalTransport := by
  decide +native

theorem terminal_defect_bound (p δ vCenter vTail : State) (hv : ‖vTail‖ ≤ matchingRadius)
    (i : Fin 3) :
    |(terminalMap p (realVector tailFinalReference.node +
        (realMatrix tailFinalReference.frame).mulVec vTail) -
      (realVector centerFinalReference.node +
        (realMatrix centerFinalReference.frame).mulVec vCenter) -
      ((realMatrix terminalTransport.center).mulVec vCenter +
        (realMatrix terminalTransport.tail).mulVec vTail +
        (realMatrix terminalTransport.parameter).mulVec δ)) i| ≤
      (terminalTransport.localError i : ℝ) :=
  terminal_defect_bound_of_check terminalAffine_checked p δ vCenter vTail hv i

end ConstantViscosity
