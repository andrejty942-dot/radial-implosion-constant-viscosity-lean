import ConstantViscosity.ShortFlowTaylor
import RadialImplosionNumeric.ShortFlowRemainderCertificate

open LeanCert.Core RadialImplosion RadialImplosion.Numeric Set

namespace ConstantViscosity

private theorem flowRealInputs_eq (e t : ℝ) (Y : RadialImplosion.State) :
    flowRealInputs e (Real.log matchS) t Y = realEnv e t Y := by
  funext j
  rcases j with _ | _ | _ | _ | _ | _ | j <;> rfl

/-- Companion to the value remainder, controlling how the Taylor
remainder changes throughout a short step's input box. -/
def stepRemainderSlopes (k : ArcKind) (i : Fin k.count) (n : ℕ) : Option RatState :=
  let tube := (k.tubeRow i).tube
  shortFlowRemainderSlopeBounds (fieldExpr k) (k.stepTime i) parameterBox
    (roundJetInterval matchLogBox) k.step tube (intervalEnv parameterBox (k.stepTime i) tube) n

theorem stepRemainderSlopes_sound (k : ArcKind) (i : Fin k.count) (n : ℕ)
    {x x' : ℝ × RadialImplosion.State} (hx : x ∈ stepInput k i) (hx' : x' ∈ stepInput k i)
    {r : ℝ} (hr : 0 ≤ r) (hε : |x'.1 - x.1| ≤ r) (hstate : ‖x'.2 - x.2‖ ≤ 2 * r)
    {D : RatState} (hD : stepRemainderSlopes k i n = some D) (j : Fin 3) :
    let y := stepCurve k i x
    let z := stepCurve k i x'
    |(z 1 j - taylorWithinEval (fun u => z u j) n (Icc 0 1) 0 1) -
        (y 1 j - taylorWithinEval (fun u => y u j) n (Icc 0 1) 0 1)| ≤ (D j : ℝ) * r := by
  let y := stepCurve k i x
  let z := stepCurve k i x'
  obtain ⟨hstart, hy, hyC, hyODE⟩ := stepCurve_spec k i hx
  obtain ⟨hstart', hz, hzC, hzODE⟩ := stepCurve_spec k i hx'
  have hinit : ‖z 0 - y 0‖ ≤ 2 * r := by
    change ‖stepCurve k i x' 0 - stepCurve k i x 0‖ ≤ 2 * r
    simpa only [hstart', hstart] using hstate
  refine shortFlowRemainderSlopeBounds_sound (t := k.nodeTime i) (y := y) (z := z)
    k.step_nonneg hD Subset.rfl hx.1 hx'.1 (mem_roundJetInterval matchLog_mem) hr hε
    (fun _ hu => scaledTime_mem k i hu) ?_ ?_ hinit hy hz hyC hzC ?_ ?_ j
  · intro e he u hu Y hY
    rw [flowRealInputs_eq]
    exact realEnv_mem he (scaledTime_mem k i hu) hY
  · intro e he u hu Y hY l
    simp only [flowRealInputs_eq]
    exact fieldExpr_safe_on (k := k) (i := i) (fun _ _ => he)
      (fun _ _ => scaledTime_mem k i hu) (fun _ _ => hY) l
  · intro u hu
    change HasDerivWithinAt y (stepRhs k i x.1 u (y u)) (Icc 0 1) u
    exact hyODE u hu
  · intro u hu
    change HasDerivWithinAt z (stepRhs k i x'.1 u (z u)) (Icc 0 1) u
    exact hzODE u hu

end ConstantViscosity
