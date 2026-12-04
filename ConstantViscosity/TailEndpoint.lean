import ConstantViscosity.TailTubeBounds

open Metric RadialImplosion Set

namespace ConstantViscosity

noncomputable section

attribute [local irreducible] tailPoly

private def tailEnd : Icc (0 : ℝ) tailH := ⟨tailH, tailH_pos.le, le_rfl⟩

/-- The exact endpoint in the coordinates of the first matching node. -/
def exactTailInput (p : Parameter) (w : C(Icc (0 : ℝ) tailH, ℝ)) : State :=
  let ψ := tailArcSpeed tailH_pos.le (p 2) w
  ![tailLogDensity 0 (p 1) ψ tailH, ψ tailH, w tailEnd / 16]

theorem exactTailInput_eq_state (p : Parameter) (w : C(Icc (0 : ℝ) tailH, ℝ)) :
    exactTailInput p w = reconstructedTailState tailH_pos.le 0 (p 1) (p 2) w (-50) := by
  have ht : -1 / (-50 : ℝ) = tailH := by norm_num [tailH]
  have hp : projIcc 0 tailH tailH_pos.le tailH = tailEnd := projIcc_of_mem _ tailEnd.2
  simp only [exactTailInput, reconstructedTailState, ht, tailArcSpeed, Function.comp_apply, hp]

theorem exactTailInput_continuousOn {w : Parameter → C(Icc (0 : ℝ) tailH, ℝ)}
    (hc : ContinuousOn w tailBox) (hw : ∀ p ∈ tailBox, w p ∈ closedBall (tailSeed p) 1) :
    ContinuousOn (fun p => exactTailInput p (w p)) tailBox := by
  let _ : ProfileNormalization := ⟨1, one_pos⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hwc : Continuous (fun p : tailBox => w p.1) :=
    continuousOn_iff_continuous_domRestrict.mp hc
  have hB : Continuous (fun p : tailBox => p.1 2) :=
    (continuous_apply 2).comp continuous_subtype_val
  have hA : Continuous (fun p : tailBox => p.1 1) :=
    (continuous_apply 1).comp continuous_subtype_val
  have hψ := continuous_tailArcSpeed tailH_pos.le hB (continuous_const (y := tailH)) hwc
  have hℓ := continuous_tailArcLog tailH_pos.le (logA := fun p : tailBox => p.1 1)
    (continuous_const (y := (0 : ℝ))) hB (continuous_const (y := tailH)) hwc (fun _ => tailEnd.2)
    (fun _ => by norm_num [gamma]) (fun _ => by norm_num [b_zero])
    (fun p _ hs => (lt_trans (by norm_num) (tailTube_denominator p.2 (hw p.1 p.2) hs)).ne')
  have hP : Continuous (fun p : tailBox =>
      tailLogDensity 0 (p.1 1) (tailArcSpeed tailH_pos.le (p.1 2) (w p.1)) tailH) := by
    convert hℓ.add hA using 1
    funext p
    simp [tailArcLog]
  have hW : Continuous (fun p : tailBox => w p.1 tailEnd) :=
    continuous_eval.comp (hwc.prodMk continuous_const)
  change Continuous (fun p : tailBox => exactTailInput p.1 (w p.1))
  apply continuous_pi
  intro j
  fin_cases j
  · exact hP
  · exact hψ
  · exact hW.div_const _

/-- Transfer the sup-norm error in the Far-field lemma to the three
initial data for the multiple shooting system. -/
theorem exactTailInput_error {p : Parameter} (hp : p ∈ tailBox)
    {w : C(Icc (0 : ℝ) tailH, ℝ)} (hw : w ∈ closedBall (tailSeed p) 1) :
    let d := dist w (tailSeed p)
    let z := exactTailInput p w
    |z 0 - (p 1 + rpsEval (tailPoly p 28).1 tailH)| ≤
      tailH * (TailStartVerification.tailDefectBudget 0 : ℝ) +
        tailH ^ 2 * ((3 - beta 0) / (2 * (0.9069 : ℝ) ^ 2) + 1 / (b 0 * 0.9069)) * d ∧
    |z 1 - rpsEval (tailPoly p 28).2.1 tailH| ≤ tailH * d ∧
    |z 2 - rpsEval (tailPoly p 28).2.2 tailH / 16| ≤ d / 16 := by
  let W := w ∘ projIcc 0 tailH tailH_pos.le
  let U := (tailSeed p) ∘ projIcc 0 tailH tailH_pos.le
  let ψ := tailArcSpeed tailH_pos.le (p 2) w
  let φ := tailArcSpeed tailH_pos.le (p 2) (tailSeed p)
  let d := dist w (tailSeed p)
  let P := tailLogDensity 0 (p 1) ψ tailH
  let Q := tailLogDensity 0 (p 1) φ tailH
  let ℓ := rpsEval (tailPoly p 28).1 tailH
  have hW : Continuous W := w.continuous.comp continuous_projIcc
  have hU : Continuous U := (tailSeed p).continuous.comp continuous_projIcc
  have hψ : Continuous ψ :=
    continuous_iff_continuousAt.mpr fun _ => (tailSpeed_hasDerivAt hW).continuousAt
  have hφ : Continuous φ :=
    continuous_iff_continuousAt.mpr fun _ => (tailSpeed_hasDerivAt hU).continuousAt
  have hs₀ : tailSeed p ∈ closedBall (tailSeed p) 1 := mem_closedBall_self zero_le_one
  have hpoint (r : Icc (0 : ℝ) tailH) : |w r - tailSeed p r| ≤ d := by
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_le dist_nonneg).mp (le_refl d) r
  have hdiff (s : ℝ) (hs : s ∈ Icc 0 tailH) : |ψ s - φ s| ≤ s * d :=
    tailSpeed_difference_bound hs hW hU (fun r _ => hpoint (projIcc 0 tailH tailH_pos.le r))
  have hlog : |P - Q| ≤
      tailH ^ 2 * ((3 - beta 0) / (2 * (0.9069 : ℝ) ^ 2) + 1 / (b 0 * 0.9069)) * d :=
    tailLogDensity_difference_bound tailEnd.2 dist_nonneg (by norm_num) (by norm_num [b_zero])
      (by norm_num [beta_zero]) hψ hφ (fun _ hs => (tailTube_denominator hp hw hs).le)
      (fun _ hs => (tailTube_denominator hp hs₀ hs).le) hdiff
  have hmass := tailSeed_log_error hp
    (fun _ hs => lt_trans (by norm_num) (tailTube_denominator hp hs₀ hs)) tailEnd.2
  have hQ : |Q - (p 1 + ℓ)| ≤ tailH * (TailStartVerification.tailDefectBudget 0 : ℝ) := by
    rw [show Q - (p 1 + ℓ) = -(ℓ - tailArcLog tailH_pos.le 0 (p 1) (p 2) (tailSeed p) tailH)
      from by unfold Q tailArcLog; ring, abs_neg]
    exact hmass
  refine ⟨?_, ?_, ?_⟩
  · change |P - (p 1 + ℓ)| ≤ _
    simpa only [add_comm (tailH * (TailStartVerification.tailDefectBudget 0 : ℝ))] using
      (abs_sub_le P Q (p 1 + ℓ)).trans (add_le_add hlog hQ)
  · change |ψ tailH - rpsEval (tailPoly p 28).2.1 tailH| ≤ _
    rw [← tailSeed_speed_eq p (s := tailH) tailEnd.2]
    exact hdiff tailH tailEnd.2
  · change |w tailEnd / 16 - tailSeed p tailEnd / 16| ≤ _
    rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
    exact div_le_div_of_nonneg_right (hpoint tailEnd) (by norm_num)

end

end ConstantViscosity
