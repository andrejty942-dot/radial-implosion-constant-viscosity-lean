import ConstantViscosity.AlternateTransport
import ConstantViscosity.TailParameterSmoothness
import ConstantViscosity.Theorem1Certificate

open Metric RadialImplosion Set
open RadialImplosion.Numeric hiding State

namespace ConstantViscosity

noncomputable section

private theorem alternate_starts :
    (ArcKind.alternateCenter.reference 0).node = (ArcKind.center.reference 0).node ∧
    alternateCenterTransport.start = centerTransport.start ∧
    alternateCenterTransport.startError = centerTransport.startError ∧
    (ArcKind.alternateTail.reference 0).node = (ArcKind.tail.reference 0).node ∧
    alternateTailTransport.start = tailTransport.start ∧
    alternateTailTransport.startError = tailTransport.startError := by
  decide +native

private theorem alternate_terminal_checked : TerminalAffineValid
    (ArcKind.alternateCenter.reference 896) (ArcKind.alternateTail.reference 4608)
    alternateTerminalTransport := by
  decide +native

abbrev AlternateMatchPoint := MatchVariable 896 4608

def alternateMatchingEquiv : AlternateMatchPoint ≃L[ℝ] AlternateMatchPoint :=
  matchingEquiv alternateTransport_checked

/-- Parameter enclosures printed by the order-twelve replay. -/
def alternateShootingIntervals (p : Parameter) : Prop :=
  p 0 ∈ Icc 0.5387308099433644 0.5387308101236356 ∧
  p 1 ∈ Icc 4.1348110221231910 4.1348110225928090 ∧
  p 2 ∈ Icc (-3.4039129744781144) (-3.4039129737258856)

private theorem alternate_intervals_of_caps (x : AlternateMatchPoint)
    (hx : ∀ j, |x.1 j| ≤ (alternateParameterCap j : ℝ)) :
    alternateShootingIntervals (referenceParameter + x.1) := by
  have h₀ := abs_le.mp (hx 0)
  have h₁ := abs_le.mp (hx 1)
  have h₂ := abs_le.mp (hx 2)
  norm_num [alternateParameterCap] at h₀ h₁ h₂
  change (0.5387308099433644 ≤ 0.5387308100335 + x.1 0 ∧
      0.5387308100335 + x.1 0 ≤ 0.5387308101236356) ∧
    (4.1348110221231910 ≤ 4.134811022358 + x.1 1 ∧
      4.134811022358 + x.1 1 ≤ 4.1348110225928090) ∧
    (-3.4039129744781144 ≤ -3.403912974102 + x.1 2 ∧
      -3.403912974102 + x.1 2 ≤ -3.4039129737258856)
  exact ⟨⟨by linarith [h₀.1], by linarith [h₀.2]⟩,
    ⟨by linarith [h₁.1], by linarith [h₁.2]⟩, ⟨by linarith [h₂.1], by linarith [h₂.2]⟩⟩

/-- The alternate grid uses the same exact branches and independent step
and transport bounds. It gives a second strict Brouwer inclusion. -/
theorem alternate_shooting_of_step_bounds
    (hC : ArcStepBounds (canonicalArc .alternateCenter centerInput) alternateCenterTransport)
    (hT : ∀ input : Parameter → State,
      ArcStepBounds (canonicalArc .alternateTail input) alternateTailTransport) :
    ∃ w : Parameter → TailFunctions, ClosedTailProfiles w ∧
      let F : AlternateMatchPoint → AlternateMatchPoint :=
        matchResidual (canonicalArc .alternateCenter centerInput)
          (canonicalArc .alternateTail (fun p => exactTailInput p (w p)))
          terminalMap referenceParameter
      let D := closedBall (0 : AlternateMatchPoint) matchingRadius
      ContinuousOn F D ∧
      (∀ U ∈ D, ‖alternateMatchingEquiv.symm (F U - alternateMatchingEquiv U)‖ < 1.118e-9) ∧
      ∃ U ∈ D, F U = 0 ∧ alternateShootingIntervals (referenceParameter + U.1) := by
  obtain ⟨w, _, hinput, hclosed, _⟩ := exists_certified_tail_parameter_smooth
  let input (p : Parameter) := exactTailInput p (w p)
  let F : AlternateMatchPoint → AlternateMatchPoint :=
    matchResidual (canonicalArc .alternateCenter centerInput)
      (canonicalArc .alternateTail input) terminalMap referenceParameter
  let L := alternateMatchingEquiv
  obtain ⟨hCn, hCs, hCe, hTn, hTs, hTe⟩ := alternate_starts
  have hF := shooting_residual_continuousOn .alternateCenter .alternateTail input hinput.continuousOn
  have hstartC (δ : Parameter) (hδ : ‖δ‖ ≤ matchingRadius) (j : Fin 3) :
      |centerInput (referenceParameter + δ) j - realVector (ArcKind.alternateCenter.reference 0).node j -
          (realMatrix alternateCenterTransport.start).mulVec δ j| ≤ alternateCenterTransport.startError j := by
    rw [hCn, hCs, hCe]
    exact center_start_defect hδ j
  have hstartT (δ : Parameter) (hδ : ‖δ‖ ≤ matchingRadius) (j : Fin 3) :
      |input (referenceParameter + δ) j - realVector (ArcKind.alternateTail.reference 0).node j -
          (realMatrix alternateTailTransport.start).mulVec δ j| ≤ alternateTailTransport.startError j := by
    rw [hTn, hTs, hTe]
    have hp : referenceParameter + δ ∈ tailBox := by
      simpa only [tailBox, mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hδ
    have hd := (hclosed _ hp).1
    exact tail_start_defect_secants hδ (mem_closedBall.2 (hd.le.trans (by norm_num))) hd j
  have hlocal := shooting_residual_defects (kCenter := .alternateCenter) (kTail := .alternateTail)
    alternateTransport_checked input hstartC alternate_terminal_checked hstartT hC (hT input)
  have hbounds (x : AlternateMatchPoint) (hx : x ∈ closedBall 0 matchingRadius) :
      ‖L.symm (F x - L x)‖ ≤ (alternateNodeCap : ℝ) ∧
      ∀ j, |(L.symm (F x - L x)).1 j| ≤ (alternateParameterCap j : ℝ) := by
    obtain ⟨hc, ht, hg⟩ := hlocal x hx
    exact matching_inverse_all_bounds alternateTransport_checked (by
      intro j
      fin_cases j <;> norm_num [alternateParameterCap, alternateNodeCap]) _ hc ht hg
  have hdefect (x : AlternateMatchPoint) (hx : x ∈ closedBall 0 matchingRadius) :
      ‖L.symm (F x - L x)‖ < 1.118e-9 :=
    (hbounds x hx).1.trans_lt (by norm_num [alternateNodeCap])
  obtain ⟨x, hx, hr⟩ := exists_zero_of_defect_bound F L matchingRadius
    (by norm_num [matchingRadius]) hF (fun x hx => (hdefect x hx).trans (by norm_num [matchingRadius]))
  refine ⟨w, hclosed, hF, hdefect, x, hx, hr, alternate_intervals_of_caps x ?_⟩
  have hcaps := (hbounds x hx).2
  rw [hr, zero_sub, map_neg, ContinuousLinearEquiv.symm_apply_apply] at hcaps
  simpa only [Prod.fst_neg, Pi.neg_apply, abs_neg] using hcaps

end

end ConstantViscosity
