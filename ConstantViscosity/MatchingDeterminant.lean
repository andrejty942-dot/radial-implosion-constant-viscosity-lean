import ConstantViscosity.Transport
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open LeanCert.Core RadialImplosion RadialImplosion.Numeric

namespace ConstantViscosity

private def schurInterval : MatrixBox :=
  terminalTransport.matrixBox
    (centerTransport.compute transportParameterCap 768).1.sensitivity
    (tailTransport.compute transportParameterCap 4096).1.sensitivity

def publishedSchurDeterminantBox : IntervalRat := determinantBox schurInterval

/-- The interval determinant of the terminal Schur matrix excludes zero. -/
theorem publishedSchurDeterminant_zero_not_mem : (0 : ℝ) ∉ publishedSchurDeterminantBox := by
  have hc := (transport_enclosure centerTransport transportParameterCap 768).1
  have ht := (transport_enclosure tailTransport transportParameterCap 4096).1
  exact (checkedAdjugate_bounds hc ht canonicalTransport_checked.2.2.1).1

theorem publishedSchurDeterminant_mem :
    (terminalTransport.matrix (centerTransport.sensitivity 768) (tailTransport.sensitivity 4096)).det
      ∈ publishedSchurDeterminantBox := by
  have hc := (transport_enclosure centerTransport transportParameterCap 768).1
  have ht := (transport_enclosure tailTransport transportParameterCap 4096).1
  apply mem_determinantBox
  intro i j
  simp only [SchurInput.matrix, Matrix.add_apply]
  exact IntervalRat.mem_add (IntervalRat.mem_add
    (mem_intervalProduct (fun k l => IntervalRat.mem_singleton (terminalTransport.center k l)) hc i j)
    (mem_intervalProduct (fun k l => IntervalRat.mem_singleton (terminalTransport.tail k l)) ht i j))
    (IntervalRat.mem_singleton _)

theorem publishedSchurDeterminant_ne_zero :
    (terminalTransport.matrix (centerTransport.sensitivity 768) (tailTransport.sensitivity 4096)).det ≠ 0 :=
  fun h => publishedSchurDeterminant_zero_not_mem (h ▸ publishedSchurDeterminant_mem)

end ConstantViscosity
