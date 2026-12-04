import ConstantViscosity.ExactTail
import ConstantViscosity.TailBranchProfile
import ConstantViscosity.TailEndpoint

open Filter Metric RadialImplosion Set
open scoped ContDiff Topology

namespace ConstantViscosity

noncomputable section

private theorem compactified_tail_smooth {F G : ℝ → ℝ}
    (hzero : ContDiffWithinAt ℝ ∞ F (Ici 0) 0)
    (hG : ContDiffOn ℝ ∞ G (Iic (-50 : ℝ)))
    (htrace : ∀ s ∈ Ioc (0 : ℝ) tailH, F s = G (-1 / s)) :
    ContDiffOn ℝ ∞ F (Icc 0 tailH) := by
  intro s hs
  rcases hs.1.eq_or_lt with he | hp
  · subst s
    exact hzero.mono Icc_subset_Ici_self
  · have hs' : s ∈ Ioc 0 tailH := ⟨hp, hs.2⟩
    have hmap : MapsTo (fun u : ℝ => -1 / u) (Ioc 0 tailH) (Iic (-50 : ℝ)) := by
      intro u hu
      have h := neg_le_neg (one_div_le_one_div_of_le hu.1 hu.2)
      simpa [tailH, neg_div] using h
    have ht : ContDiffAt ℝ ∞ (fun u : ℝ => -1 / u) s :=
      contDiffAt_const.div contDiffAt_id hp.ne'
    have h := (hG _ (hmap hs')).comp s ht.contDiffWithinAt hmap
    apply (h.congr_of_mem htrace hs').mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)] with u h₀ h₁
    exact ⟨h₁, h₀.2⟩

def ClosedTailProfiles (w : Parameter → C(Icc (0 : ℝ) tailH, ℝ)) : Prop :=
    ∀ (p : Parameter) (hp : p ∈ tailBox),
        let W := (w p) ∘ projIcc 0 tailH tailH_pos.le
        let ψ := tailSpeed (p 2) W
        let P := tailLogDensity 0 (p 1) ψ
        dist (w p) (tailSeed p) < 1.43e-18 ∧
        |ψ tailH - rpsEval (tailPoly p 28).2.1 tailH| < 2.86e-20 ∧
        |P tailH - (p 1 + rpsEval (tailPoly p 28).1 tailH)| < 4.00e-21 ∧
        P 0 = p 1 ∧ ψ 0 = p 2 ∧
        (∀ s ∈ Icc (0 : ℝ) tailH, 0.9069 < tailMassDenominator 0 ψ s) ∧
        ContDiffOn ℝ ∞ P (Icc 0 tailH) ∧ ContDiffOn ℝ ∞ ψ (Icc 0 tailH) ∧
        ContDiffOn ℝ ∞ W (Icc 0 tailH) ∧
        (letI : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
         ∀ t ∈ Iic (-50 : ℝ),
           HasDerivWithinAt (reconstructedTailState tailH_pos.le 0 (p 1) (p 2) (w p))
             (tailField 0 t (reconstructedTailState tailH_pos.le 0 (p 1) (p 2) (w p) t))
             (Iic (-50)) t)

/-- The exact endpoint construction is smooth on the entire compact interval
for every parameter in the shooting cube, including its right endpoint. -/
theorem exists_certified_tail_on_closed_interval :
    ∃ w : Parameter → C(Icc (0 : ℝ) tailH, ℝ),
      ContinuousOn w tailBox ∧ ClosedTailProfiles w := by
  obtain ⟨w, hw, hcont, hD, hSmooth, hField⟩ :=
    exists_certified_tail_with_bound (errorBound := 1.26e-18) le_rfl
  refine ⟨w, hcont, ?_⟩
  intro p hp
  let _ : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
  let S : ExactTailAt (p 1) (p 2) :=
    ⟨w p, hD p hp, ⟨(hSmooth p hp).1, (hSmooth p hp).2.1⟩, fun h => hField p hp _ h⟩
  let Z := reconstructedTailState tailH_pos.le 0 (p 1) (p 2) (w p)
  let W := (w p) ∘ projIcc 0 tailH tailH_pos.le
  let ψ := tailSpeed (p 2) W
  let P := tailLogDensity 0 (p 1) ψ
  have hP₀ : P 0 = p 1 := by simp [P]
  have hψ₀ : ψ 0 = p 2 := by simp [ψ]
  have hZ := S.state_smooth
  have htrace (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) tailH) :
      P s = Z (-1 / s) 0 ∧ ψ s = Z (-1 / s) 1 ∧ W s = 16 * Z (-1 / s) 2 := by
    have he : -1 / (-1 / s) = s := by field_simp [hs.1.ne']
    simp [Z, reconstructedTailState, P, ψ, W, he]
    ring
  obtain ⟨heP, heψ, _⟩ := exactTailInput_error hp (hw p hp).1
  have hδ := (hw p hp).2
  have hψerr : |ψ tailH - rpsEval (tailPoly p 28).2.1 tailH| < 2.86e-20 := by
    change |ψ tailH - rpsEval (tailPoly p 28).2.1 tailH| ≤ tailH * dist (w p) (tailSeed p) at heψ
    exact heψ.trans_lt ((mul_lt_mul_of_pos_left hδ tailH_pos).trans (by norm_num [tailH]))
  have hPerr : |P tailH - (p 1 + rpsEval (tailPoly p 28).1 tailH)| < 4.00e-21 := by
    let L := tailH ^ 2 * ((3 - beta 0) / (2 * (0.9069 : ℝ) ^ 2) + 1 / (b 0 * 0.9069))
    have hL : 0 < L := by norm_num [L, tailH, beta_zero, b_zero]
    change |P tailH - (p 1 + rpsEval (tailPoly p 28).1 tailH)| ≤
      tailH * (TailStartVerification.tailDefectBudget 0 : ℝ) + L * dist (w p) (tailSeed p) at heP
    calc
      _ ≤ _ := heP
      _ < tailH * (TailStartVerification.tailDefectBudget 0 : ℝ) + L * 1.26e-18 := by
        linarith [mul_lt_mul_of_pos_left hδ hL]
      _ < _ := by norm_num [L, tailH, beta_zero, b_zero, TailStartVerification.tailDefectBudget]
  exact ⟨hδ.trans (by norm_num), hψerr, hPerr, hP₀, hψ₀, hD p hp,
    compactified_tail_smooth (hSmooth p hp).1 (contDiffOn_pi.mp hZ 0) fun s hs => (htrace s hs).1,
    compactified_tail_smooth (hSmooth p hp).2.1 (contDiffOn_pi.mp hZ 1) fun s hs => (htrace s hs).2.1,
    compactified_tail_smooth (hSmooth p hp).2.2
      ((contDiffOn_const (c := (16 : ℝ))).mul (contDiffOn_pi.mp hZ 2))
      fun s hs => (htrace s hs).2.2,
    fun _ ht => S.state_hasDerivWithinAt ht⟩

end

end ConstantViscosity
