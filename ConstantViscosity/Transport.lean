import RadialImplosionNumeric.AdjugateEnclosure
import ConstantViscosity.TransportData
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace RadialImplosion.Numeric

private def parseDyadic (token : String) : Option ℚ := do
  match token.splitOn ":" with
  | [numerator, exponent] =>
    let m ← numerator.toInt?
    let n ← exponent.toNat?
    return (m : ℚ) / (2 : ℚ) ^ n
  | _ => none

private def parseRow (line : String) : Option (Array ℚ) :=
  ((line.trimAscii.toString.splitOn ",").mapM parseDyadic).map List.toArray

def parseDyadicRow := parseRow

private def vectorAt (a : Array ℚ) (offset : ℕ) : RatState := fun i => a[offset + i.val]?.getD 0

private def matrixAt (a : Array ℚ) (offset : ℕ) : RatMatrix :=
  fun i j => a[offset + 3 * i.val + j.val]?.getD 0

private def parseTransportRow (line : String) : Option TransportRow := do
  let a ← parseRow line
  if a.size = 21 then
    some ⟨matrixAt a 0, matrixAt a 9, vectorAt a 18⟩
  else none

def parseArc (data : String) : Option ArcTransportInput := do
  let first :: lines := data.trimAscii.toString.splitOn "\n" | none
  let a ← parseRow first
  if a.size ≠ 12 then none else do
    let rows ← lines.mapM parseTransportRow
    return ⟨matrixAt a 0, vectorAt a 9, rows.toArray⟩

def parseSchur (data : String) : Option SchurInput := do
  let a ← parseRow data
  if a.size = 39 then
    some ⟨matrixAt a 0, matrixAt a 9, matrixAt a 18, vectorAt a 27, matrixAt a 30⟩
  else none

def centerTransport : ArcTransportInput :=
  (parseArc ConstantViscosity.centerTransportData).getD ⟨0, 0, #[]⟩

def tailTransport : ArcTransportInput :=
  (parseArc ConstantViscosity.tailTransportData).getD ⟨0, 0, #[]⟩

def terminalTransport : SchurInput :=
  (parseSchur ConstantViscosity.terminalTransportData).getD default

def transportParameterCap : RatState := ![0.0000000000901962, 0.0000000002366128, 0.0000000003777036]
def transportNodeCap : ℚ := 0.00000000111759

def TransportInequalities (A B : ArcTransportInput) (D : SchurInput) (n m : ℕ)
    (cap : RatState) (nodeCap : ℚ) : Prop :=
  let C := A.compute cap n
  let T := B.compute cap m
  A.rows.size = n ∧ B.rows.size = m ∧
    D.checkAdjugate C.1.sensitivity T.1.sensitivity C.1.error T.1.error cap = true ∧
    C.2 ≤ nodeCap ∧ T.2 ≤ nodeCap

instance (A B : ArcTransportInput) (D : SchurInput) (n m : ℕ) (cap : RatState) (nodeCap : ℚ) :
    Decidable (TransportInequalities A B D n m cap nodeCap) := by
  unfold TransportInequalities
  infer_instance

abbrev CanonicalTransportInequalities := TransportInequalities centerTransport tailTransport terminalTransport
  768 4096 transportParameterCap transportNodeCap

set_option maxHeartbeats 0 in
/-- Check the complete finite propagation of sensitivities and errors in
one pass through each shooting arc. Local flow error bounds are inputs. -/
theorem canonicalTransport_checked : CanonicalTransportInequalities := by
  decide +native

/-- The exact terminal Schur system for the two exported arcs is invertible. -/
theorem transport_schur_bijective {A B : ArcTransportInput} {D : SchurInput} {n m : ℕ}
    {cap : RatState} {nodeCap : ℚ} (h : TransportInequalities A B D n m cap nodeCap) :
    Function.Bijective (D.matrix (A.sensitivity n) (B.sensitivity m)).mulVec := by
  obtain ⟨_, _, hcheck, _⟩ := h
  have hd := checkedAdjugate_det_ne (transport_enclosure A cap n).1 (transport_enclosure B cap m).1 hcheck
  let S := D.matrix (A.sensitivity n) (B.sensitivity m)
  have hInv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hd)
  have hi : Function.Injective S.mulVec := by
    intro x y heq
    simpa only [Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec] using congrArg (S⁻¹).mulVec heq
  let L := S.toLin'
  have hi' : Function.Injective L := fun _ _ h => hi (by simpa only [L, Matrix.toLin'_apply] using h)
  have hs : Function.Surjective L := LinearMap.injective_iff_surjective.mp hi'
  refine ⟨hi, fun z => ?_⟩
  obtain ⟨v, hv⟩ := hs z
  exact ⟨v, by simpa only [L, Matrix.toLin'_apply] using hv⟩

theorem canonical_schur_bijective : Function.Bijective
    (terminalTransport.matrix (centerTransport.sensitivity 768) (tailTransport.sensitivity 4096)).mulVec :=
  transport_schur_bijective canonicalTransport_checked

def ArcTransportInput.nodeError (A : ArcTransportInput) (g : ℕ → State) (i : ℕ) : State :=
  arcError (fun j => (A.M j).toLin') g i

def ArcTransportInput.correctedNode (A : ArcTransportInput) (p : State) (g : ℕ → State) (i : ℕ) : State :=
  (A.sensitivity i).mulVec p + A.nodeError g i

theorem transport_nodeError_le (A : ArcTransportInput) (g : ℕ → State)
    (hg : ∀ i j, |g i j| ≤ A.error i j) :
    ∀ i j, |A.nodeError g i j| ≤ transportErrorBound A.M A.error i j :=
  transport_error_bound A.M g A.error (A.nodeError g) hg rfl fun i => by
    simp only [ArcTransportInput.nodeError, arcError, Matrix.toLin'_apply]

/-- The interval adjugate bounds the parameters, and the two recurrences
propagate their bounds and the local defects back to every node. -/
theorem transport_adjugate_bounds {A B : ArcTransportInput} {D : SchurInput} {n m : ℕ}
    {cap : RatState} {nodeCap : ℚ} (h : TransportInequalities A B D n m cap nodeCap)
    {p g : State} {gc gt : ℕ → State}
    (hc : ∀ i j, |gc i j| ≤ A.error i j)
    (ht : ∀ i j, |gt i j| ≤ B.error i j)
    (hg : ∀ i, |g i| ≤ (D.localError i : ℝ))
    (hm : (realMatrix D.center).mulVec (A.correctedNode p gc n) +
      (realMatrix D.tail).mulVec (B.correctedNode p gt m) +
      (realMatrix D.parameter).mulVec p + g = 0) :
    (∀ j, |p j| ≤ (cap j : ℝ)) ∧
    (∀ i ≤ n, ‖A.correctedNode p gc i‖ ≤ (nodeCap : ℝ)) ∧
    (∀ i ≤ m, ‖B.correctedNode p gt i‖ ≤ (nodeCap : ℝ)) := by
  obtain ⟨_, _, hcheck, hcNorm, htNorm⟩ := h
  have hcError := transport_nodeError_le A gc hc
  have htError := transport_nodeError_le B gt ht
  obtain ⟨hcS, hcE⟩ := transport_enclosure A cap n
  obtain ⟨htS, htE⟩ := transport_enclosure B cap m
  have hsolve := schur_elimination (A.sensitivity n).toLin'
    (B.sensitivity m).toLin' (realMatrix D.center).toLin'
    (realMatrix D.tail).toLin' (realMatrix D.parameter).toLin'
    p (A.nodeError gc n) (B.nodeError gt m) g
    (by simpa only [Matrix.toLin'_apply, ArcTransportInput.correctedNode] using hm)
  have heq : (D.matrix (A.sensitivity n) (B.sensitivity m)).mulVec p =
      -(g + (realMatrix D.center).mulVec (A.nodeError gc n) +
            (realMatrix D.tail).mulVec (B.nodeError gt m)) := by
    simpa only [SchurInput.matrix, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, LinearMap.add_apply,
      LinearMap.comp_apply, Matrix.toLin'_apply] using hsolve
  have hp := schur_adjugate_parameter_bound hcS htS
    (fun i => (hcError n i).trans (hcE i)) (fun i => (htError m i).trans (htE i)) hg heq hcheck
  refine ⟨hp, fun i hi => ?_, fun i hi => ?_⟩
  · apply (transport_node_norm_le A cap hi hp (hcError i)).trans
    exact_mod_cast hcNorm
  · apply (transport_node_norm_le B cap hi hp (htError i)).trans
    exact_mod_cast htNorm

theorem canonical_transport_bounds {p g : State} {gc gt : ℕ → State}
    (hc : ∀ i j, |gc i j| ≤ centerTransport.error i j)
    (ht : ∀ i j, |gt i j| ≤ tailTransport.error i j)
    (hg : ∀ i, |g i| ≤ (terminalTransport.localError i : ℝ))
    (hm : (realMatrix terminalTransport.center).mulVec (centerTransport.correctedNode p gc 768) +
      (realMatrix terminalTransport.tail).mulVec (tailTransport.correctedNode p gt 4096) +
      (realMatrix terminalTransport.parameter).mulVec p + g = 0) :
    (∀ j, |p j| ≤ (transportParameterCap j : ℝ)) ∧
    (∀ i ≤ 768, ‖centerTransport.correctedNode p gc i‖ ≤ (transportNodeCap : ℝ)) ∧
    (∀ i ≤ 4096, ‖tailTransport.correctedNode p gt i‖ ≤ (transportNodeCap : ℝ)) :=
  transport_adjugate_bounds canonicalTransport_checked hc ht hg hm

end RadialImplosion.Numeric
