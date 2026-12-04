module

public import ConstantViscosity.Assembly
import Mathlib.Tactic

@[expose] public section

open Filter Set RadialImplosion
open scoped Topology ContDiff

namespace ConstantViscosity

noncomputable section

variable [ν : ProfileNormalization]

private theorem profile_tail_limit {L q : ℝ} {H φ : ℝ → ℝ} (hL : 0 < L)
    (hφ : ContDiffOn ℝ ∞ φ (Icc 0 (L ^ (-(b 0)⁻¹))))
    (hH : ∀ r > L, H r = r ^ (-q) * φ (r ^ (-(b 0)⁻¹))) :
    Tendsto (fun r : ℝ => r ^ q * H r) atTop (𝓝 (φ 0)) := by
  have hb : 0 < b 0 := by rw [b_zero]; norm_num
  have he : 0 < L ^ (-(b 0)⁻¹) := Real.rpow_pos_of_pos hL _
  obtain ⟨g, hg, heq⟩ := exists_contDiff_extension_Icc_via_openai he hφ
  have hg₀ := heq (show (0 : ℝ) ∈ Icc 0 (L ^ (-(b 0)⁻¹)) from ⟨le_rfl, he.le⟩)
  have hlim := (hg.continuous.continuousAt (x := 0)).tendsto.comp
    (tendsto_rpow_neg_atTop (inv_pos.mpr hb))
  rw [hg₀] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop L] with r hr
  have hr₀ := hL.trans hr
  have hrange : r ^ (-(b 0)⁻¹) ∈ Icc 0 (L ^ (-(b 0)⁻¹)) := by
    exact ⟨Real.rpow_nonneg hr₀.le _,
      (Real.rpow_le_rpow_iff_of_neg hr₀ hL (neg_lt_zero.mpr (inv_pos.mpr hb))).mpr hr.le⟩
  change g (r ^ (-(b 0)⁻¹)) = r ^ q * H r
  rw [heq hrange, hH r hr, ← mul_assoc, ← Real.rpow_add hr₀, add_neg_cancel,
    Real.rpow_zero, one_mul]

theorem MatchedInput.profile_limits (p : MatchedInput ν) :
    Tendsto (fun r : ℝ => r ^ (3 / 4 : ℝ) * p.profile.R r)
      atTop (𝓝 (p.profile.φ 0)) ∧
    Tendsto (fun r : ℝ => r ^ (1 / 4 : ℝ) * p.profile.V r)
      atTop (𝓝 (p.profile.ψ 0)) := by
  constructor
  · simpa only [beta_zero] using profile_tail_limit p.profile.L_pos p.profile.φ_smooth p.profile.R_tail
  · simpa only [sigma_zero] using profile_tail_limit p.profile.L_pos p.profile.ψ_smooth p.profile.V_tail

theorem MatchedInput.velocity_profile_nonzero (p : MatchedInput ν) :
    ∃ r > 0, p.profile.V r ≠ 0 := by
  have hlim := (p.profile_limits.2).eventually (eventually_lt_nhds p.inward_tail)
  obtain ⟨r, hr, hvr⟩ := ((eventually_gt_atTop (0 : ℝ)).and hlim).exists
  exact ⟨r, hr, fun hz => by rw [hz, mul_zero] at hvr; exact (lt_irrefl 0) hvr⟩

theorem MatchedInput.collapse_speed (p : MatchedInput ν) {T : ℝ} (hT : 0 < T) :
    speedBlowsUp T (p.velocity T) := by
  obtain ⟨r, hr, hV⟩ := p.velocity_profile_nonzero
  have hk := radiusScale_pos 0
  refine speed_blowup_of_similarity hT (by norm_num : (0 : ℝ) < 1)
    zero_mem_parameterInterval (p.similarity T 1) (radiusScale 0 * r) (mul_pos hk hr) ?_
  change radiusScale 0 * p.profile.V (radiusScale 0 * r / radiusScale 0) ≠ 0
  rw [mul_div_cancel_left₀ _ hk.ne']
  exact mul_ne_zero hk.ne' hV

theorem MatchedInput.viscosity_active (p : MatchedInput ν) :
    ∃ r > 0, profileViscosity 0 p.profile.R p.profile.V r ≠ 0 := by
  have hb : 0 < b 0 := by rw [b_zero]; norm_num
  have hσ : 0 < sigma 0 := by rw [sigma_zero]; norm_num
  obtain ⟨g, hg, heq⟩ := exists_contDiff_extension_Icc_via_openai
    (Real.rpow_pos_of_pos p.profile.L_pos (-(b 0)⁻¹)) p.profile.ψ_smooth
  have htail :
      p.profile.V =ᶠ[atTop] fun r => r ^ (-sigma 0) * g (r ^ (-(b 0)⁻¹)) := by
    filter_upwards [eventually_gt_atTop p.profile.L] with r hr
    rw [p.profile.V_tail r hr, heq]
    exact ⟨Real.rpow_nonneg (p.profile.L_pos.trans hr).le _,
      (Real.rpow_le_rpow_iff_of_neg (p.profile.L_pos.trans hr) p.profile.L_pos
        (neg_lt_zero.mpr (inv_pos.mpr hb))).mpr hr.le⟩
  have hlim : Tendsto p.profile.V atTop (𝓝 0) := by
    have hV := (tendsto_rpow_neg_atTop hσ).mul <|
      (hg.continuous.continuousAt (x := 0)).tendsto.comp
        (tendsto_rpow_neg_atTop (inv_pos.mpr hb))
    simpa only [zero_mul] using hV.congr' htail.symm
  have hVc : ContinuousOn p.profile.V (Ici 0) := by
    rw [← Icc_union_Ici_eq_Ici p.profile.L_pos.le]
    exact p.profile.V_cont.union_of_isClosed (p.profile.V_smooth.continuousOn.mono
      (fun _ hz => p.profile.L_pos.trans_le hz)) isClosed_Icc isClosed_Ici
  have hV₀ : p.profile.V 0 = 0 :=
    by simpa using p.profile.V_odd 0 ⟨le_rfl, p.profile.η_pos⟩
  exact exists_active_profileViscosity_of_nonzero_decay
    (fun r hr => p.profile.R_pos r hr.le) hVc hV₀ hlim
    (p.profile.V_smooth.of_le (by simp)) p.velocity_profile_nonzero

end

end ConstantViscosity
