import ConstantViscosity.CanonicalArcs
import ConstantViscosity.CenterStartBounds
import ConstantViscosity.TerminalAffine

open LeanCert.Core Metric RadialImplosion RadialImplosion.Center RadialImplosion.Numeric Set

namespace ConstantViscosity

noncomputable section

abbrev MatchPoint := MatchVariable 768 4096

theorem matchPoint_bounds {n m : ℕ} {x : MatchVariable n m} (hx : x ∈ closedBall 0 matchingRadius) :
    ‖x.1‖ ≤ matchingRadius ∧ ‖x.2.1‖ ≤ matchingRadius ∧ ‖x.2.2‖ ≤ matchingRadius := by
  simpa only [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] using hx

def centerInput (p : Parameter) : State := by
  classical
  exact if h : (p 0 : ℂ) ∈ centerClosedDisk then centerStart (p 0) h else 0

theorem centerInput_eq {p : Parameter} (h : (p 0 : ℂ) ∈ centerClosedDisk) :
    centerInput p = centerStart (p 0) h := by
  classical
  simp only [centerInput, dite_eq_left h]

private theorem centerDisk_of_displacement {p : Parameter}
    (hp : |p 0 - referenceParameter 0| ≤ matchingRadius) : (p 0 : ℂ) ∈ centerDisk := by
  rw [centerDisk, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  norm_num [referenceParameter, matchingRadius, centerEpsilonReference] at hp ⊢
  linarith

theorem centerInput_continuousOn : ContinuousOn centerInput (closedBall referenceParameter matchingRadius) := by
  apply centerStart_continuousOn.comp ((continuous_apply (0 : Fin 3)).continuousOn)
  intro p hp
  have hp' : ‖p - referenceParameter‖ ≤ matchingRadius := by
    simpa only [mem_closedBall, dist_eq_norm] using hp
  apply centerDisk_of_displacement
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using (norm_le_pi_norm (p - referenceParameter) 0).trans hp'

private theorem center_reference_start : (ArcKind.center.reference 0).node = centerReferenceStart := by
  decide +native

theorem center_start_defect {δ : Parameter} (hδ : ‖δ‖ ≤ matchingRadius) (j : Fin 3) :
    |centerInput (referenceParameter + δ) j -
        (realVector (ArcKind.center.reference 0).node) j - (realMatrix centerTransport.start).mulVec δ j| ≤
      (centerTransport.startError j : ℝ) := by
  let p := referenceParameter + δ
  have hd : p - referenceParameter = δ := add_sub_cancel_left _ _
  have hp : |p 0 - referenceParameter 0| ≤ matchingRadius := by
    change |(p - referenceParameter) 0| ≤ _
    rw [hd, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm δ 0).trans hδ
  have hclosed : (p 0 : ℂ) ∈ centerClosedDisk := ball_subset_closedBall (centerDisk_of_displacement hp)
  have h := centerStart_hlocal_bound hp j
  change |centerInput p j - _ - _| ≤ _
  rw [centerInput_eq hclosed, center_reference_start]
  simpa only [realVector, Matrix.mulVec, dotProduct, ← Pi.sub_apply, hd] using h

private theorem continuousOn_node {X : Type*} [TopologicalSpace X] {D : Set X}
    {n : ℕ} (A : ShootingArc n) {v : X → Fin (n + 1) → State} (hv : ContinuousOn v D)
    (i : Fin (n + 1)) : ContinuousOn (fun x => A.node (v x) i) D :=
  continuousOn_const.add ((A.frame i).toContinuousLinearEquiv.continuous.comp_continuousOn
    ((continuous_apply i).comp_continuousOn hv))

private theorem continuousOn_arc_residual {X : Type*} [TopologicalSpace X] {D : Set X}
    {n : ℕ} (A : ShootingArc n) {p : X → Parameter} {v : X → Fin (n + 1) → State}
    (hv : ContinuousOn v D) (hstart : ContinuousOn (A.input ∘ p) D)
    (hflow : ∀ i, ContinuousOn (fun x => A.flow i (p x) (A.node (v x) i.castSucc)) D) :
    ContinuousOn (fun x => A.residual (p x) (v x)) D := by
  apply continuousOn_pi.mpr
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [ShootingArc.residual, Fin.cases_zero]
    exact hstart.sub (continuousOn_node A hv 0)
  · simp only [ShootingArc.residual, Fin.cases_succ]
    exact (A.frame k.succ).symm.toContinuousLinearEquiv.continuous.comp_continuousOn
      ((hflow k).sub (continuousOn_node A hv k.succ))

theorem shooting_residual_continuousOn (kCenter kTail : ArcKind) (tailInput : Parameter → State)
    (htail : ContinuousOn tailInput (closedBall referenceParameter matchingRadius)) :
    ContinuousOn (matchResidual (canonicalArc kCenter centerInput) (canonicalArc kTail tailInput)
      terminalMap referenceParameter) (closedBall (0 : MatchVariable kCenter.count kTail.count) matchingRadius) := by
  let C := canonicalArc kCenter centerInput
  let T := canonicalArc kTail tailInput
  let D := closedBall (0 : MatchVariable kCenter.count kTail.count) matchingRadius
  let p (x : MatchVariable kCenter.count kTail.count) := referenceParameter + x.1
  let c (x : MatchVariable kCenter.count kTail.count) := x.2.1
  let t (x : MatchVariable kCenter.count kTail.count) := x.2.2
  have hp : Continuous p := continuous_const.add continuous_fst
  have hc : Continuous c := continuous_fst.comp continuous_snd
  have ht : Continuous t := continuous_snd.comp continuous_snd
  have hP : MapsTo p D (closedBall referenceParameter matchingRadius) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm]
    simpa only [p, add_sub_cancel_left] using (matchPoint_bounds hx).1
  have hC (i : Fin (kCenter.count)) :
      ContinuousOn (fun x => C.flow i (p x) (C.node (c x) i.castSucc)) D := by
    apply (stepEndpoint_continuousOn kCenter i).comp
      (((continuous_apply 0).comp hp).continuousOn.prodMk (continuousOn_node C hc.continuousOn _))
    intro x hx
    obtain ⟨hp', hc', _⟩ := matchPoint_bounds hx
    exact canonicalArc_step_input kCenter centerInput hp' hc' i
  have hT (i : Fin (kTail.count)) :
      ContinuousOn (fun x => T.flow i (p x) (T.node (t x) i.castSucc)) D := by
    apply (stepEndpoint_continuousOn kTail i).comp
      (((continuous_apply 0).comp hp).continuousOn.prodMk (continuousOn_node T ht.continuousOn _))
    intro x hx
    obtain ⟨hp', _, ht'⟩ := matchPoint_bounds hx
    exact canonicalArc_step_input kTail tailInput hp' ht' i
  have hterminal : ContinuousOn (fun x => terminalMap (p x) (T.node (t x) (Fin.last kTail.count))) D := by
    change ContinuousOn (fun x => terminalMap 0 (T.node (t x) (Fin.last kTail.count))) D
    exact (terminalMap_continuous 0).comp_continuousOn (continuousOn_node T ht.continuousOn _)
  exact (hterminal.sub (continuousOn_node C hc.continuousOn _)).prodMk
    ((continuousOn_arc_residual C hc.continuousOn
      (centerInput_continuousOn.comp hp.continuousOn hP) hC).prodMk
      (continuousOn_arc_residual T ht.continuousOn (htail.comp hp.continuousOn hP) hT))

theorem canonical_residual_continuousOn (tailInput : Parameter → State)
    (htail : ContinuousOn tailInput (closedBall referenceParameter matchingRadius)) :
    ContinuousOn (matchResidual (canonicalArc .center centerInput) (canonicalArc .tail tailInput)
      terminalMap referenceParameter) (closedBall (0 : MatchPoint) matchingRadius) :=
  shooting_residual_continuousOn .center .tail tailInput htail

private theorem arc_start_defect {n : ℕ} (A : ShootingArc n) (U : ArcTransportInput)
    (p δ : Parameter) (v : Fin (n + 1) → State) (j : Fin 3) :
    (A.residual p v - U.linearBlock n (δ, v)) 0 j =
      A.input p j - A.center 0 j - (realMatrix U.start).mulVec δ j := by
  simp only [Pi.sub_apply, ShootingArc.residual, Fin.cases_zero, ShootingArc.node,
    A.initial_frame, LinearEquiv.refl_apply, Pi.add_apply, ArcTransportInput.linearBlock_zero]
  ring

private theorem arc_step_defect {n : ℕ} (A : ShootingArc n) (U : ArcTransportInput)
    (p δ : Parameter) (v : Fin (n + 1) → State) (i : Fin n) (j : Fin 3) :
    (A.residual p v - U.linearBlock n (δ, v)) i.succ j =
      (A.frame i.succ).symm (A.flow i p (A.node v i.castSucc) - A.center i.succ) j -
      (U.M i).mulVec (v i.castSucc) j - (U.N i).mulVec δ j := by
  have h : A.flow i p (A.node v i.castSucc) - A.node v i.succ =
      (A.flow i p (A.node v i.castSucc) - A.center i.succ) - A.frame i.succ (v i.succ) := by
    rw [show A.node v i.succ = A.center i.succ + A.frame i.succ (v i.succ) from rfl, sub_add_eq_sub_sub]
  simp only [Pi.sub_apply, ShootingArc.residual, Fin.cases_succ, ArcTransportInput.linearBlock_succ]
  rw [h, map_sub, LinearEquiv.symm_apply_apply]
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-- Quantitative estimates for the actual short-flow endpoints in frame coordinates. -/
def ArcStepBounds {n : ℕ} (A : ShootingArc n) (U : ArcTransportInput) : Prop :=
  ∀ (δ : Parameter) (v : Fin (n + 1) → State), ‖δ‖ ≤ matchingRadius → ‖v‖ ≤ matchingRadius →
    ∀ (i : Fin n) (j : Fin 3),
      |(A.frame i.succ).symm
          (A.flow i (referenceParameter + δ) (A.node v i.castSucc) - A.center i.succ) j -
        (U.M i).mulVec (v i.castSucc) j - (U.N i).mulVec δ j| ≤ U.error (i + 1) j

/-- The row bounds for the exact residual, including the terminal row. -/
theorem shooting_residual_defects {kCenter kTail : ArcKind} {A B : ArcTransportInput} {D : SchurInput}
    {cap : RatState} {nodeCap : ℚ}
    (h : TransportInequalities A B D kCenter.count kTail.count cap nodeCap)
    (tailInput : Parameter → State)
    (hstartC : ∀ (δ : Parameter), ‖δ‖ ≤ matchingRadius → ∀ j,
      |centerInput (referenceParameter + δ) j - realVector (kCenter.reference 0).node j -
        (realMatrix A.start).mulVec δ j| ≤ (A.startError j : ℝ))
    (hterminal : TerminalAffineValid (kCenter.reference kCenter.count) (kTail.reference kTail.count) D)
    (hstart : ∀ (δ : Parameter), ‖δ‖ ≤ matchingRadius → ∀ j,
      |tailInput (referenceParameter + δ) j - realVector (kTail.reference 0).node j -
        (realMatrix B.start).mulVec δ j| ≤ (B.startError j : ℝ))
    (hC : ArcStepBounds (canonicalArc kCenter centerInput) A)
    (hT : ArcStepBounds (canonicalArc kTail tailInput) B) :
    ∀ x ∈ closedBall (0 : MatchVariable kCenter.count kTail.count) matchingRadius,
      let g : MatchVariable kCenter.count kTail.count := (matchResidual (canonicalArc kCenter centerInput) (canonicalArc kTail tailInput)
        terminalMap referenceParameter x : MatchVariable kCenter.count kTail.count) - (matchingEquiv h x : MatchVariable kCenter.count kTail.count)
      (∀ i : Fin (kCenter.count + 1), ∀ j, |g.2.1 i j| ≤ A.error i j) ∧
      (∀ i : Fin (kTail.count + 1), ∀ j, |g.2.2 i j| ≤ B.error i j) ∧
      (∀ j, |g.1 j| ≤ (D.localError j : ℝ)) := by
  let C : ShootingArc kCenter.count := canonicalArc kCenter centerInput
  let T : ShootingArc kTail.count := canonicalArc kTail tailInput
  intro x hx
  obtain ⟨hδ, hc, ht⟩ := matchPoint_bounds hx
  rw [matchingEquiv_apply]
  simp only [matchResidual, Prod.snd_sub, Prod.fst_sub]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    change |(C.residual (referenceParameter + x.1) x.2.1 -
      A.linearBlock kCenter.count (x.1, x.2.1)) i j| ≤ _
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [arc_start_defect]
      exact hstartC x.1 hδ j
    · rw [arc_step_defect]
      exact hC x.1 x.2.1 hδ hc k j
  · intro i j
    change |(T.residual (referenceParameter + x.1) x.2.2 -
      B.linearBlock kTail.count (x.1, x.2.2)) i j| ≤ _
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [arc_start_defect]
      exact hstart x.1 hδ j
    · rw [arc_step_defect]
      exact hT x.1 x.2.2 hδ ht k j
  · intro j
    have hcn : C.node x.2.1 (Fin.last kCenter.count) = realVector (kCenter.reference kCenter.count).node +
        (realMatrix (kCenter.reference kCenter.count).frame).mulVec (x.2.1 (Fin.last kCenter.count)) :=
      canonicalArc_node kCenter centerInput x.2.1 (Fin.last kCenter.count)
    have htn : T.node x.2.2 (Fin.last kTail.count) = realVector (kTail.reference kTail.count).node +
        (realMatrix (kTail.reference kTail.count).frame).mulVec (x.2.2 (Fin.last kTail.count)) :=
      canonicalArc_node kTail tailInput x.2.2 (Fin.last kTail.count)
    rw [hcn, htn]
    exact terminal_defect_bound_of_check hterminal (referenceParameter + x.1) x.1
      (x.2.1 (Fin.last kCenter.count)) (x.2.2 (Fin.last kTail.count))
      ((norm_le_pi_norm x.2.2 (Fin.last kTail.count)).trans ht) j

theorem canonical_residual_defects (tailInput : Parameter → State)
    (hstart : ∀ (δ : Parameter), ‖δ‖ ≤ matchingRadius → ∀ j,
      |tailInput (referenceParameter + δ) j - realVector (ArcKind.tail.reference 0).node j -
        (realMatrix tailTransport.start).mulVec δ j| ≤ (tailTransport.startError j : ℝ))
    (hC : ArcStepBounds (canonicalArc .center centerInput) centerTransport)
    (hT : ArcStepBounds (canonicalArc .tail tailInput) tailTransport) :
    ∀ x ∈ closedBall (0 : MatchPoint) matchingRadius,
      let g : MatchPoint := (matchResidual (canonicalArc .center centerInput) (canonicalArc .tail tailInput)
        terminalMap referenceParameter x : MatchPoint) - (canonicalMatchingEquiv x : MatchPoint)
      (∀ i : Fin 769, ∀ j, |g.2.1 i j| ≤ centerTransport.error i j) ∧
      (∀ i : Fin 4097, ∀ j, |g.2.2 i j| ≤ tailTransport.error i j) ∧
      (∀ j, |g.1 j| ≤ (terminalTransport.localError j : ℝ)) :=
  shooting_residual_defects (kCenter := .center) (kTail := .tail) canonicalTransport_checked tailInput
    (fun _ hδ => center_start_defect hδ) terminalAffine_checked hstart hC hT

/-- The remaining input to Brouwer consists of the tail start and the two
families of quantitative short-flow estimates. -/
theorem match_of_step_and_tail_start_bounds (tailInput : Parameter → State)
    (htail : ContinuousOn tailInput (closedBall referenceParameter matchingRadius))
    (hstart : ∀ (δ : Parameter), ‖δ‖ ≤ matchingRadius → ∀ j,
      |tailInput (referenceParameter + δ) j - realVector (ArcKind.tail.reference 0).node j -
        (realMatrix tailTransport.start).mulVec δ j| ≤ (tailTransport.startError j : ℝ))
    (hC : ArcStepBounds (canonicalArc .center centerInput) centerTransport)
    (hT : ArcStepBounds (canonicalArc .tail tailInput) tailTransport) :
    ∃ x ∈ closedBall (0 : MatchPoint) matchingRadius,
      matchResidual (canonicalArc .center centerInput) (canonicalArc .tail tailInput)
        terminalMap referenceParameter x = 0 ∧
      (referenceParameter + x.1) 0 ∈ epsilonInterval ∧ (referenceParameter + x.1) 2 < 0 :=
  match_of_local_bounds _ _ (canonical_residual_continuousOn tailInput htail)
    (canonical_residual_defects tailInput hstart hC hT)

end

end ConstantViscosity
