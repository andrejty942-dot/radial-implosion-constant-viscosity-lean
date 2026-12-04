import ConstantViscosity.ShortFlowVariation
import ConstantViscosity.CanonicalResidual

open LeanCert.Core RadialImplosion RadialImplosion.Numeric Set
open scoped ContDiff

namespace ConstantViscosity

def referenceEpsilon : ℚ := 5387308100335 / 10000000000000

theorem referenceEpsilon_eq : (referenceEpsilon : ℝ) = referenceParameter 0 := by
  norm_num [referenceEpsilon, referenceParameter]

private def affineNode (row : ReferenceRow) (B : StateBox) (i : Fin 3) : AffineBox 4 :=
  ⟨IntervalRat.singleton (row.node i), B i,
    Fin.cases (IntervalRat.singleton 0) (fun j => IntervalRat.singleton (row.frame i j))⟩

private theorem affineNode_sound {row : ReferenceRow} {B : StateBox} {v : RadialImplosion.State} (d : ℝ)
    (h : realVector row.node + (realMatrix row.frame).mulVec v ∈ boxSet B) (i : Fin 3) :
    (affineNode row B i).Encloses (realVector row.node i)
      ((realVector row.node + (realMatrix row.frame).mulVec v) i) (flowDisplacement d v) := by
  refine ⟨IntervalRat.mem_singleton _, h i (mem_univ _),
    Fin.cases (0 : ℝ) (fun j => (row.frame i j : ℝ)), ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ (fun _ => ?_) j
    · change (0 : ℝ) ∈ IntervalRat.singleton 0
      norm_num [IntervalRat.mem_def, IntervalRat.singleton]
    · exact IntervalRat.mem_singleton _
  · rw [Fin.sum_univ_succ]
    change (realVector row.node i + (realMatrix row.frame).mulVec v i) - realVector row.node i =
      0 * d + ∑ j : Fin 3, (row.frame i j : ℝ) * v j
    simp [realMatrix, Matrix.mulVec, dotProduct]

def stepAffineJets (k : ArcKind) (i : Fin k.count) (n : ℕ) : Option (AffineStateJets 4) :=
  stateAffineJets (fieldExpr k)
    (flowAffineInputsFor referenceEpsilon (k.nodeTime i) k.step parameterBox (roundJetInterval matchLogBox))
    k.step (affineNode (k.reference i) (k.tubeRow i).initial) n

noncomputable def nominalStepInput (k : ArcKind) (i : Fin k.count) :
    ℝ × RadialImplosion.State := (referenceParameter 0, realVector (k.reference i).node)

noncomputable def displacedStepInput (k : ArcKind) (i : Fin k.count)
    (δ : Parameter) (v : RadialImplosion.State) : ℝ × RadialImplosion.State :=
  ((referenceParameter + δ) 0, realVector (k.reference i).node + (realMatrix (k.reference i).frame).mulVec v)

theorem nominalStepInput_mem (k : ArcKind) (i : Fin k.count) :
    nominalStepInput k i ∈ stepInput k i := by
  refine ⟨?_, ?_⟩
  · change referenceParameter 0 ∈ parameterBox
    simpa only [add_zero] using parameter_mem_of_displacement (δ := 0)
      (by norm_num [matchingRadius])
  · change realVector (k.reference i).node ∈ boxSet (k.tubeRow i).initial
    simpa only [Matrix.mulVec_zero, add_zero] using k.reference_node_mem i (v := 0)
      (by norm_num [matchingRadius])

theorem displacedStepInput_mem (k : ArcKind) (i : Fin k.count) {δ : Parameter}
    {v : RadialImplosion.State} (hδ : ‖δ‖ ≤ matchingRadius) (hv : ‖v‖ ≤ matchingRadius) :
    displacedStepInput k i δ v ∈ stepInput k i :=
  ⟨parameter_mem_of_displacement hδ, k.reference_node_mem i hv⟩

theorem shortFlowRealInputs_eq (e t : ℝ) (Y : RadialImplosion.State) :
    flowRealInputs e (Real.log matchS) t Y = realEnv e t Y := by
  funext j
  rcases j with _ | _ | _ | _ | _ | _ | j <;> rfl

noncomputable def shortFlowPolynomial (y : ℝ → RadialImplosion.State) (n : ℕ) :
    RadialImplosion.State :=
  fun j => taylorWithinEval (fun u => y u j) n (Icc 0 1) 0 1

/-- The affine evaluation encloses the exact Taylor polynomial with a
nominal value and four interval slopes. -/
theorem stepAffinePolynomial_sound (k : ArcKind) (i : Fin k.count) {δ : Parameter}
    {v : RadialImplosion.State} (hδ : ‖δ‖ ≤ matchingRadius) (hv : ‖v‖ ≤ matchingRadius)
    {n : ℕ} {J : AffineStateJets 4} (hJ : stepAffineJets k i n = some J) (j : Fin 3) :
    (statePolynomial J n j).Encloses
      (shortFlowPolynomial (stepCurve k i (nominalStepInput k i)) n j)
      (shortFlowPolynomial (stepCurve k i (displacedStepInput k i δ v)) n j)
      (flowDisplacement (δ 0) v) := by
  let x := nominalStepInput k i
  let x' := displacedStepInput k i δ v
  let y := stepCurve k i x
  let z := stepCurve k i x'
  let t := k.nodeTime i
  let d := flowDisplacement (δ 0) v
  let c := Real.log matchS
  have hx : x ∈ stepInput k i := nominalStepInput_mem k i
  have hx' : x' ∈ stepInput k i := displacedStepInput_mem k i hδ hv
  obtain ⟨hy₀, hyB, hy, hyD⟩ := stepCurve_spec k i hx
  obtain ⟨hz₀, hzB, hz, hzD⟩ := stepCurve_spec k i hx'
  have he : x.1 = (referenceEpsilon : ℝ) := referenceEpsilon_eq.symm
  have he' : x'.1 = (referenceEpsilon : ℝ) + d 0 := by
    change referenceParameter 0 + δ 0 = (referenceEpsilon : ℝ) + δ 0
    rw [referenceEpsilon_eq]
  have hbase (l : Fin 3) : (affineNode (k.reference i) (k.tubeRow i).initial l).Encloses
      (y 0 l) (z 0 l) d := by
    change (affineNode (k.reference i) (k.tubeRow i).initial l).Encloses
      (stepCurve k i x 0 l) (stepCurve k i x' 0 l) d
    rw [hy₀, hz₀]
    exact affineNode_sound (δ 0) hx'.2 l
  have hY (u : ℝ) (hu : u ∈ Icc 0 1) : HasDerivWithinAt y
      ((k.step : ℝ) • fun l => Expr.eval
        (flowRealInputs referenceEpsilon c (flowStepTime t k.step u) (y u)) (fieldExpr k l))
      (Icc 0 1) u := by
    simp only [c, shortFlowRealInputs_eq, ← he]
    exact hyD u hu
  have hZ (u : ℝ) (hu : u ∈ Icc 0 1) : HasDerivWithinAt z
      ((k.step : ℝ) • fun l => Expr.eval
        (flowRealInputs ((referenceEpsilon : ℝ) + d 0) c (flowStepTime t k.step u) (z u)) (fieldExpr k l))
      (Icc 0 1) u := by
    simp only [c, shortFlowRealInputs_eq, ← he']
    exact hzD u hu
  have hySafe (l : Fin 3) : expressionSafe
      (fun u => flowRealInputs referenceEpsilon c (flowStepTime t k.step u) (y u))
      (Icc 0 1) (fieldExpr k l) := by
    simp only [c, shortFlowRealInputs_eq, ← he]
    exact fieldExpr_safe_on (k := k) (i := i) (fun _ _ => hx.1) (fun _ hu => scaledTime_mem k i hu) hyB l
  have hzSafe (l : Fin 3) : expressionSafe
      (fun u => flowRealInputs ((referenceEpsilon : ℝ) + d 0) c (flowStepTime t k.step u) (z u))
      (Icc 0 1) (fieldExpr k l) := by
    simp only [c, shortFlowRealInputs_eq, ← he']
    exact fieldExpr_safe_on (k := k) (i := i) (fun _ _ => hx'.1) (fun _ hu => scaledTime_mem k i hu) hzB l
  have hparam : (referenceEpsilon : ℝ) + d 0 ∈ parameterBox := he' ▸ hx'.1
  have h := stateAffineJets_sound (by norm_num : (0 : ℝ) ∈ Icc 0 1) hbase hY hZ
    (flowRealInputs_smooth hy) (flowRealInputs_smooth hz) hySafe hzSafe
    (fun _ _ hK => flowAffineInputsFor_sound (mem_roundJetInterval matchLog_mem) hparam hK) hJ
  exact statePolynomial_sound (fun l m hm => (h l).2 m hm) j

def frameInverse (Q : RatMatrix) : RatMatrix :=
  let det := Q 0 0 * Q 1 1 * Q 2 2 - Q 0 0 * Q 1 2 * Q 2 1
    - Q 0 1 * Q 1 0 * Q 2 2 + Q 0 1 * Q 1 2 * Q 2 0
    + Q 0 2 * Q 1 0 * Q 2 1 - Q 0 2 * Q 1 1 * Q 2 0
  det⁻¹ • !![
    Q 1 1 * Q 2 2 - Q 1 2 * Q 2 1, -(Q 0 1 * Q 2 2) + Q 0 2 * Q 2 1, Q 0 1 * Q 1 2 - Q 0 2 * Q 1 1;
    -(Q 1 0 * Q 2 2) + Q 1 2 * Q 2 0, Q 0 0 * Q 2 2 - Q 0 2 * Q 2 0, -(Q 0 0 * Q 1 2) + Q 0 2 * Q 1 0;
    Q 1 0 * Q 2 1 - Q 1 1 * Q 2 0, -(Q 0 0 * Q 2 1) + Q 0 1 * Q 2 0, Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0]

theorem frameInverse_apply (Q : ReferenceRow) (hQ : Q.frame.det ≠ 0)
    (u : RadialImplosion.State) :
    (realMatrix (frameInverse Q.frame)).mulVec u = (Q.frameEquiv hQ).symm u := by
  have h : frameInverse Q.frame * Q.frame = 1 := by
    have heq : frameInverse Q.frame = Q.frame.det⁻¹ • Q.frame.adjugate := by
      rw [Matrix.det_fin_three, Matrix.adjugate_fin_three]
      rfl
    rw [heq, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hQ, one_smul]
  have hc := congrArg (Rat.castHom ℝ).mapMatrix h
  rw [map_mul, map_one] at hc
  conv_lhs => rw [← (Q.frameEquiv hQ).apply_symm_apply u]
  rw [ReferenceRow.frameEquiv_apply, Matrix.mulVec_mulVec]
  change ((Rat.castHom ℝ).mapMatrix (frameInverse Q.frame) *
    (Rat.castHom ℝ).mapMatrix Q.frame).mulVec ((Q.frameEquiv hQ).symm u) = _
  rw [hc, Matrix.one_mulVec]

private def framedPolynomial (inv : RatMatrix) (next : RatState) (J : AffineStateJets 4)
    (n : ℕ) (j : Fin 3) : AffineBox 4 :=
  let term (l : Fin 3) := AffineJet.scale (inv j l)
    ((statePolynomial J n l).add (AffineBox.constant (IntervalRat.singleton (-next l))))
  ((term 0).add (term 1)).add (term 2)

private theorem framedPolynomial_sound {inv : RatMatrix} {next : RatState}
    {J : AffineStateJets 4} {n : ℕ} {y z : ℝ → RadialImplosion.State} {d : Fin 4 → ℝ}
    (h : ∀ l, (statePolynomial J n l).Encloses (shortFlowPolynomial y n l) (shortFlowPolynomial z n l) d)
    (j : Fin 3) : (framedPolynomial inv next J n j).Encloses
      ((realMatrix inv).mulVec (shortFlowPolynomial y n - realVector next) j)
      ((realMatrix inv).mulVec (shortFlowPolynomial z n - realVector next) j) d := by
  have ht (l : Fin 3) := AffineJet.encloses_scale (c := inv j l)
    (AffineBox.encloses_add (h l)
      (AffineBox.encloses_constant (δ := d) (IntervalRat.mem_singleton (-next l))))
  simpa only [framedPolynomial, Matrix.mulVec, dotProduct, Fin.sum_univ_three, realMatrix,
    realVector, Pi.sub_apply, Rat.cast_neg, ← sub_eq_add_neg, add_assoc] using
    AffineBox.encloses_add (AffineBox.encloses_add (ht 0) (ht 1)) (ht 2)

private def framedRemainder (inv : RatMatrix) (R : StateBox) (j : Fin 3) : ℚ :=
  ∑ l : Fin 3, |inv j l| * (R l).maxAbs

private theorem framedRemainder_sound {inv : RatMatrix} {R : StateBox} {q : RadialImplosion.State}
    (hq : ∀ l, q l ∈ R l) (j : Fin 3) :
    |(realMatrix inv).mulVec q j| ≤ (framedRemainder inv R j : ℝ) := by
  calc
    _ ≤ ∑ l, |(inv j l : ℝ) * q l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      simp only [framedRemainder, Rat.cast_sum, Rat.cast_mul, Rat.cast_abs, abs_mul]
      exact Finset.sum_le_sum (fun l _ =>
        mul_le_mul_of_nonneg_left (IntervalRat.abs_le_maxAbs (hq l)) (abs_nonneg _))

private def stepSlope (row : TransportRow) (j : Fin 3) : Fin 4 → ℚ :=
  Fin.cases (row.parameter j 0) (row.state j)

def stepAffineDefectBounds (k : ArcKind) (i : Fin k.count) (row : TransportRow) (n : ℕ) :
    Option RatState := do
  let J ← stepAffineJets k i n
  let V ← stepTubeJets k i (n + 1)
  let D ← stepRemainderSlopes k i n
  let R := remainderWithSlope V D n
  let next := k.reference (i.val + 1)
  let inv := frameInverse next.frame
  return fun j =>
    (framedPolynomial inv next.node J n j).defectBound 0 (stepSlope row j) (1 / 10 ^ (8 : ℕ)) +
      framedRemainder inv (fun l => readJet (R l) (n + 1)) j

def checkStepAffine (k : ArcKind) (i : Fin k.count) (row : TransportRow) (n : ℕ) : Bool :=
  (stepAffineDefectBounds k i row n).any fun B => (List.finRange 3).all fun j =>
    decide (B j ≤ row.localError j) &&
      decide (row.parameter j 1 = 0 ∧ row.parameter j 2 = 0)

/-- A successful interval check bounds the defect of the exact flow
in the coordinates used by the transport recursion. -/
theorem stepAffineDefect_sound (k : ArcKind) (i : Fin k.count) (row : TransportRow) (n : ℕ)
    (hcheck : checkStepAffine k i row n = true) {δ : Parameter} {v : RadialImplosion.State}
    (hδ : ‖δ‖ ≤ matchingRadius) (hv : ‖v‖ ≤ matchingRadius) (j : Fin 3) :
    let next := k.reference i.succ
    let out := stepCurve k i (displacedStepInput k i δ v) 1
    |(next.frameEquiv (k.reference_det_ne i.succ)).symm (out - realVector next.node) j -
        (realMatrix row.state).mulVec v j - (realMatrix row.parameter).mulVec δ j| ≤
      (row.localError j : ℝ) := by
  let x := nominalStepInput k i
  let x' := displacedStepInput k i δ v
  let y := stepCurve k i x
  let z := stepCurve k i x'
  let next := k.reference i.succ
  let inv := frameInverse next.frame
  let d := flowDisplacement (δ 0) v
  have hx : x ∈ stepInput k i := nominalStepInput_mem k i
  have hx' : x' ∈ stepInput k i := displacedStepInput_mem k i hδ hv
  unfold checkStepAffine stepAffineDefectBounds at hcheck
  cases hJ : stepAffineJets k i n with
  | none => simp [hJ] at hcheck
  | some J =>
    cases hV : stepTubeJets k i (n + 1) with
    | none => simp [hJ, hV] at hcheck
    | some V =>
      cases hD : stepRemainderSlopes k i n with
      | none => simp [hJ, hV, hD] at hcheck
      | some D =>
        simp only [hJ, hV, hD] at hcheck
        have htest := Bool.and_eq_true_iff.mp
          (List.all_eq_true.mp hcheck j (List.mem_finRange j))
        have hr : (((1 / 10 ^ (8 : ℕ)) : ℚ) : ℝ) = matchingRadius := by norm_num [matchingRadius]
        have hδ₀ : |δ 0| ≤ matchingRadius := by
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm δ 0).trans hδ
        have hdis (l : Fin 4) : |d l| ≤ (((1 / 10 ^ (8 : ℕ)) : ℚ) : ℝ) := by
          rw [hr]
          exact Fin.cases hδ₀ (fun m => by
            rw [← Real.norm_eq_abs]
            exact (norm_le_pi_norm v m).trans hv) l
        have hpoly := framedPolynomial_sound (inv := inv) (next := next.node)
          (stepAffinePolynomial_sound k i hδ hv hJ) j
        have hb := AffineBox.defectBound_sound hpoly 0 (stepSlope row j) (by norm_num) hdis
        have hcols : row.parameter j 1 = 0 ∧ row.parameter j 2 = 0 :=
          of_decide_eq_true htest.2
        have hsum : (∑ l, (stepSlope row j l : ℝ) * d l) =
            (realMatrix row.state).mulVec v j + (realMatrix row.parameter).mulVec δ j := by
          rw [Fin.sum_univ_succ]
          change (row.parameter j 0 : ℝ) * δ 0 + ∑ l, (row.state j l : ℝ) * v l = _
          simp [Matrix.mulVec, dotProduct, realMatrix, Fin.sum_univ_three, hcols.1, hcols.2,
            add_comm]
        rw [hsum, Rat.cast_zero, sub_zero, ← sub_sub] at hb
        have hε : |x'.1 - x.1| ≤ matchingRadius := by
          change |referenceParameter 0 + δ 0 - referenceParameter 0| ≤ matchingRadius
          simpa only [add_sub_cancel_left] using hδ₀
        have hstate : ‖x'.2 - x.2‖ ≤ 2 * matchingRadius := by
          dsimp only [x', x, displacedStepInput, nominalStepInput]
          simpa only [add_sub_cancel_left] using k.reference_displacement_le i hv
        have hrem (l : Fin 3) : z 1 l - shortFlowPolynomial z n l ∈
            readJet (remainderWithSlope V D n l) (n + 1) := by
          apply remainderWithSlope_sound (a := y 1 l - shortFlowPolynomial y n l) l
          · have h := stepTaylorRemainder_sound k i hx n l
            rwa [stepTaylorRemainder, hV, Option.map_some, Option.getD_some] at h
          · have h := stepRemainderSlopes_sound k i n hx hx' (by norm_num [matchingRadius]) hε hstate hD l
            rw [show (1 / 10 ^ (8 : ℕ) : ℝ) = matchingRadius by norm_num [matchingRadius]]
            simpa only [shortFlowPolynomial, y, z] using h
        have hrem' := framedRemainder_sound (inv := inv) hrem j
        change |(next.frameEquiv _).symm (z 1 - realVector next.node) j - _ - _| ≤ _
        rw [← frameInverse_apply]
        change |(realMatrix inv).mulVec (z 1 - realVector next.node) j - _ - _| ≤ _
        have he : (realMatrix inv).mulVec (z 1 - realVector next.node) j -
            (realMatrix row.state).mulVec v j - (realMatrix row.parameter).mulVec δ j =
            ((realMatrix inv).mulVec (shortFlowPolynomial z n - realVector next.node) j -
              (realMatrix row.state).mulVec v j - (realMatrix row.parameter).mulVec δ j) +
            (realMatrix inv).mulVec (z 1 - shortFlowPolynomial z n) j := by
          simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
          ring
        rw [he]
        calc
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add hb hrem')
          _ ≤ _ := by exact_mod_cast (of_decide_eq_true htest.1 : _ ≤ row.localError j)

/-- Connect the local interval tests to the hypothesis used in Brouwer's
theorem for either shooting mesh. -/
theorem arcStepBounds_at_order (k : ArcKind) (input : Parameter → RadialImplosion.State)
    (U : ArcTransportInput) (n : ℕ) (hcheck : ∀ i : Fin k.count, checkStepAffine k i (U.row i) n = true) :
    ArcStepBounds (canonicalArc k input) U := by
  intro δ v hδ hv i j
  have hv₀ := (norm_le_pi_norm v i.castSucc).trans hv
  have h := stepAffineDefect_sound k i (U.row i) n (hcheck i) hδ hv₀ j
  rw [canonicalArc_node]
  exact h

theorem arcStepBounds_of_checks (k : ArcKind) (input : Parameter → RadialImplosion.State)
    (U : ArcTransportInput) (hcheck : ∀ i : Fin k.count, checkStepAffine k i (U.row i) 14 = true) :
    ArcStepBounds (canonicalArc k input) U :=
  arcStepBounds_at_order k input U 14 hcheck

end ConstantViscosity
