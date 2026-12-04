import ConstantViscosity.TailPolynomialSmooth
import ConstantViscosity.TailTubeBounds

open Metric RadialImplosion Set
open scoped ContDiff NNReal

namespace ConstantViscosity

noncomputable section

attribute [local irreducible] tailPoly tailPoly.loop

theorem tailSeed_continuousOn : ContinuousOn tailSeed tailBox := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  let C := (tailPoly_coefficients_smooth).2.2
  change Continuous (fun x : tailBox × Icc (0 : ℝ) tailH =>
    rpsEval (tailPoly x.1.1 28).2.2 x.2.1)
  simp only [rpsEval, C.length_eq]
  exact continuous_finsetSum _ fun j _ =>
    ((C.getD j).continuous.comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_subtype_val.comp continuous_snd).pow j)

/-- The certified far-field family for constant viscosity, including the
uniform approximation error and the one-sided smoothness at the singular endpoint. -/
def CertifiedTailFamily (errorBound : ℝ) : Prop :=
    ∃ w : Parameter → C(Icc (0 : ℝ) tailH, ℝ),
      (∀ p ∈ tailBox, w p ∈ closedBall (tailSeed p) 1 ∧ dist (w p) (tailSeed p) < errorBound) ∧
      ContinuousOn w tailBox ∧
      (∀ p ∈ tailBox, ∀ s ∈ Icc (0 : ℝ) tailH,
        0.9069 < tailMassDenominator 0 (tailArcSpeed tailH_pos.le (p 2) (w p)) s) ∧
      (∀ (p : Parameter) (hp : p ∈ tailBox),
        letI : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
        let W := (w p) ∘ projIcc 0 tailH tailH_pos.le
        let ψ := tailSpeed (p 2) W
        let P := tailLogDensity 0 (p 1) ψ
        ContDiffWithinAt ℝ ∞ P (Ici 0) 0 ∧ ContDiffWithinAt ℝ ∞ ψ (Ici 0) 0 ∧
          ContDiffWithinAt ℝ ∞ W (Ici 0) 0) ∧
      (∀ (p : Parameter) (hp : p ∈ tailBox), ∀ t : ℝ, -1 / t ∈ Ioo (0 : ℝ) tailH →
        letI : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
        HasDerivAt (reconstructedTailState tailH_pos.le 0 (p 1) (p 2) (w p))
          (tailField 0 t (reconstructedTailState tailH_pos.le 0 (p 1) (p 2) (w p) t)) t)

theorem exists_certified_tail_with_bound {errorBound : ℝ} (hbound : 1.26e-18 ≤ errorBound) :
    CertifiedTailFamily errorBound := by
  let W (p : Parameter) := rpsEval (tailPoly p 28).2.2
  let W' (p : Parameter) := rpsEval (rpsDeriv (tailPoly p 28).2.2)
  obtain ⟨w, hw, hc, _, hsmooth, hfield⟩ :=
    tail_exact_of_bounds (dMin := 0.9069) (Lw := 0.18) (Lψ := 2.3) (Lℓ := 12)
      (em := (TailStartVerification.tailDefectBudget 0 : ℝ))
      (ew := (TailStartVerification.tailDefectBudget 1 : ℝ)) (q := (0.24 : ℝ≥0))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [TailStartVerification.tailDefectBudget])
      (by norm_num [TailStartVerification.tailDefectBudget]) (by norm_num)
      (by norm_num [tailH, b_zero, beta_zero]) (by norm_num [TailStartVerification.tailDefectBudget, tailH])
      W W' (fun p _ s => rpsEval_hasDerivAt (tailPoly p 28).2.2 s)
      (fun p _ => (RealTaylorSeries.eval_smooth (rpsDeriv (tailPoly p 28).2.2)).continuous.continuousOn)
      tailSeed tailSeed_continuousOn (fun p _ s =>
        show tailSeed p (projIcc 0 tailH tailH_pos.le s) = W p (projIcc 0 tailH tailH_pos.le s) from rfl)
      (fun _ hp _ hw₀ _ hs => (tailTube_denominator hp hw₀ hs).le)
      (fun _ hp _ hw₀ _ hv₀ _ hs => tailTube_force hp hw₀ hv₀ hs)
      (fun p hp s hs => by
        have h := tailTube_seed_defect hp hs
        dsimp only at h
        rw [(rpsEval_hasDerivAt (tailPoly p 28).2.2 s).deriv] at h
        exact h)
  refine ⟨w, ?_, hc, fun p hp _ hs => tailTube_denominator hp (hw p hp).1 hs, hsmooth, hfield⟩
  intro p hp
  have hsharp : dist (w p) (tailSeed p) < 1.26e-18 :=
    (hw p hp).2.trans_lt (by norm_num [TailStartVerification.tailDefectBudget, tailH])
  exact ⟨(hw p hp).1, hsharp.trans_le hbound⟩

theorem exists_certified_tail : CertifiedTailFamily 1.43e-18 :=
  exists_certified_tail_with_bound (errorBound := 1.43e-18) (by norm_num)

end

end ConstantViscosity
