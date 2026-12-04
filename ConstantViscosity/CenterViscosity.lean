module

public import ConstantViscosity.Assembly
import Mathlib.Tactic

@[expose] public section

open Asymptotics Filter Set RadialImplosion
open scoped ContDiff Topology

namespace ConstantViscosity

noncomputable section

private theorem sq_hasDerivAt (r : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * r) r := by
  simpa using hasDerivAt_pow 2 r

variable [ν : ProfileNormalization]

private theorem center_chart_derivatives (p : MatchedInput ν) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      p.profile.R r = p.profile.R₀ (r ^ 2) ∧
      p.profile.V r = r * p.profile.V₀ (r ^ 2) ∧
      deriv p.profile.R r = 2 * r * deriv p.profile.R₀ (r ^ 2) ∧
      deriv p.profile.V r = p.profile.V₀ (r ^ 2) + 2 * r ^ 2 * deriv p.profile.V₀ (r ^ 2) ∧
      profileViscosity 0 p.profile.R p.profile.V r =
        2 * (p.profile.R₀ (r ^ 2))⁻¹ *
          (r * (10 * deriv p.profile.V₀ (r ^ 2) + 4 * r ^ 2 * deriv (deriv p.profile.V₀) (r ^ 2))) := by
  let F := p.profile.R₀
  let G := p.profile.V₀
  have hF : ContDiffAt ℝ 1 F 0 := p.profile.R₀_smooth.of_le (by simp)
  have hG : ContDiffAt ℝ 2 G 0 := p.profile.V₀_smooth.of_le (by simp)
  have hsqC : Continuous (fun r : ℝ => r ^ 2) := continuous_id.pow 2
  have hsq : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hsqC.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
  have hv1 (r : ℝ) (hr : r ∈ Ioo 0 p.profile.η) (hg : DifferentiableAt ℝ G (r ^ 2)) :
      deriv p.profile.V r = G (r ^ 2) + 2 * r ^ 2 * deriv G (r ^ 2) := by
    have heq : p.profile.V =ᶠ[𝓝 r] fun y => y * G (y ^ 2) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with y hy
      exact p.profile.V_odd y ⟨hy.1.le, hy.2⟩
    have hGsq : HasDerivAt (fun y => G (y ^ 2)) (deriv G (r ^ 2) * (2 * r)) r :=
      hg.hasDerivAt.comp r (h := fun y : ℝ => y ^ 2) (sq_hasDerivAt r)
    have hId : HasDerivAt (fun y : ℝ => y) 1 r := hasDerivAt_id r
    rw [heq.deriv_eq, (hId.fun_mul hGsq).deriv]
    ring
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 p.profile.η :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨p.profile.η, p.profile.η_pos, Subset.rfl⟩
  filter_upwards [hsmall, hsq.eventually (hF.eventually (by simp)),
    hsq.eventually (hG.eventually (by simp))] with r hr hFr hGr
  have hRv := p.profile.R_even r ⟨hr.1.le, hr.2⟩
  have hVv := p.profile.V_odd r ⟨hr.1.le, hr.2⟩
  have heq : p.profile.R =ᶠ[𝓝 r] fun y => F (y ^ 2) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with y hy
    exact p.profile.R_even y ⟨hy.1.le, hy.2⟩
  have hR1 : deriv p.profile.R r = 2 * r * deriv F (r ^ 2) := by
    rw [heq.deriv_eq]
    have hFsq : HasDerivAt (fun y => F (y ^ 2)) (deriv F (r ^ 2) * (2 * r)) r :=
      (hFr.differentiableAt (by simp)).hasDerivAt.comp r (h := fun y : ℝ => y ^ 2) (sq_hasDerivAt r)
    exact hFsq.deriv.trans (mul_comm _ _)
  have hV1 := hv1 r hr (hGr.differentiableAt (by simp))
  have hsqAt : Tendsto (fun y : ℝ => y ^ 2) (𝓝 r) (𝓝 (r ^ 2)) := hsqC.continuousAt.tendsto
  have heq' : deriv p.profile.V =ᶠ[𝓝 r] fun y => G (y ^ 2) + 2 * y ^ 2 * deriv G (y ^ 2) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2, hsqAt.eventually (hGr.eventually (by simp))] with y hy hg
    exact hv1 y hy (hg.differentiableAt (by simp))
  have hGsq : HasDerivAt (fun y => G (y ^ 2)) (deriv G (r ^ 2) * (2 * r)) r :=
    (hGr.differentiableAt (by simp)).hasDerivAt.comp r (h := fun y : ℝ => y ^ 2) (sq_hasDerivAt r)
  have hG' : ContDiffAt ℝ 1 (deriv G) (r ^ 2) := hGr.derivWithin (by norm_num)
  have hGsq' : HasDerivAt (fun y => deriv G (y ^ 2))
      (deriv (deriv G) (r ^ 2) * (2 * r)) r :=
    (hG'.differentiableAt (by simp)).hasDerivAt.comp r (h := fun y : ℝ => y ^ 2) (sq_hasDerivAt r)
  have hV2 : deriv (deriv p.profile.V) r =
      6 * r * deriv G (r ^ 2) + 4 * r ^ 3 * deriv (deriv G) (r ^ 2) := by
    rw [heq'.deriv_eq, (hGsq.fun_add (((sq_hasDerivAt r).const_mul 2).fun_mul hGsq')).deriv]
    ring
  have hlaplace :
      (6 * r * deriv G (r ^ 2) + 4 * r ^ 3 * deriv (deriv G) (r ^ 2)) +
        2 * (G (r ^ 2) + 2 * r ^ 2 * deriv G (r ^ 2)) / r - 2 * (r * G (r ^ 2)) / r ^ 2 =
      r * (10 * deriv G (r ^ 2) + 4 * r ^ 2 * deriv (deriv G) (r ^ 2)) := by
    field_simp [hr.1.ne']
    ring
  refine ⟨hRv, hVv, hR1, hV1, ?_⟩
  rw [profileViscosity, hRv, hVv, hV1, hV2]
  simp only [Real.rpow_eq_pow, zero_sub, Real.rpow_neg_one, zero_mul, zero_div, add_zero]
  exact congrArg (fun y : ℝ => (2 * (F (r ^ 2))⁻¹) * y) hlaplace

/-- The value and the first derivatives in the squared-radius chart
are the regular-center coefficients of the matched profile. -/
theorem MatchedInput.center_coefficients (p : MatchedInput ν) :
    p.profile.V₀ 0 = centerSlope 0 ∧
      deriv p.profile.R₀ 0 = densityQuadratic 0 ∧
      deriv p.profile.V₀ 0 = velocityCubic 0 := by
  let F := p.profile.R₀
  let G := p.profile.V₀
  let M (s : ℝ) := s * (2 * (4 / 5 + G s) * deriv F s) +
    F s * (3 / 5 + 3 * G s + 2 * s * deriv G s)
  let E (s : ℝ) := (1 - 4 / 5) * G s +
    (4 / 5 + G s) * (G s + 2 * s * deriv G s) +
    2 * F s ^ (gamma - 2) * deriv F s -
    epsilon * (2 * (F s)⁻¹ * (10 * deriv G s + 4 * s * deriv (deriv G) s))
  have hF0 : F 0 = 1 := by
    simpa [F, p.center_density] using (p.profile.R_even 0 ⟨le_rfl, p.profile.η_pos⟩).symm
  have hF : ContDiffAt ℝ 2 F 0 := p.profile.R₀_smooth.of_le (by simp)
  have hG : ContDiffAt ℝ 3 G 0 := p.profile.V₀_smooth.of_le (by simp)
  have hF' : ContDiffAt ℝ 1 (deriv F) 0 := hF.derivWithin (by norm_num)
  have hG' : ContDiffAt ℝ 2 (deriv G) 0 := hG.derivWithin (by norm_num)
  have hG'' : ContDiffAt ℝ 1 (deriv (deriv G)) 0 := hG'.derivWithin (by norm_num)
  have hchart := center_chart_derivatives p
  obtain ⟨η, hη, hηchart⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hchart
  have hηpos : 0 < η := hη
  have hig : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (η ^ 2) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨η ^ 2, sq_pos_of_pos hηpos, Subset.rfl⟩
  have hEq : ∀ᶠ s in 𝓝[>] (0 : ℝ), M s = 0 ∧ E s = 0 := by
    filter_upwards [hig] with s hs
    let r := Real.sqrt s
    have hr : 0 < r := Real.sqrt_pos.mpr hs.1
    have hrsq : r ^ 2 = s := Real.sq_sqrt hs.1.le
    have hrη : r < η := by
      by_contra! hle
      nlinarith [hs.2, hrsq, mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ r + η by positivity)]
    obtain ⟨hR, hV, hR', hV', hvisc⟩ := hηchart (show r ∈ Ioo 0 η from ⟨hr, hrη⟩)
    have hM : M (r ^ 2) = 0 := by
      rw [← p.profile.mass r hr, normalizedMassResidual, a_zero, b_zero, hR, hV, hR', hV']
      dsimp [M, F, G]
      field_simp [hr.ne']
      ring
    have hE : E (r ^ 2) = 0 := by
      apply (mul_eq_zero.mp (show r * E (r ^ 2) = 0 from ?_)).resolve_left hr.ne'
      rw [← p.profile.momentum r hr, normalizedMomentumResidual, b_zero, hR, hV, hR', hV', hvisc]
      dsimp [E, F, G]
      ring
    simpa only [hrsq] using And.intro hM hE
  have hFd := (hF.differentiableAt (by simp)).hasDerivAt
  have hGd := (hG.differentiableAt (by simp)).hasDerivAt
  have hFd' := (hF'.differentiableAt (by simp)).hasDerivAt
  have hGd' := (hG'.differentiableAt (by simp)).hasDerivAt
  have hA := (((hGd.const_add (4 / 5 : ℝ)).const_mul 2).fun_mul hFd')
  have hB := ((hGd.const_mul 3).const_add (3 / 5 : ℝ)).fun_add
    (((hasDerivAt_id (0 : ℝ)).const_mul 2).fun_mul hGd')
  have hMd := ((hasDerivAt_id (0 : ℝ)).fun_mul hA).fun_add (hFd.fun_mul hB)
  have hMc : ContinuousAt M 0 := hMd.continuousAt
  have hM0 : M 0 = 0 :=
    tendsto_nhds_unique hMc.continuousWithinAt
      (tendsto_const_nhds.congr' (hEq.mono fun _ h => h.1.symm))
  have hG0 : G 0 = -(1 / 5 : ℝ) := by
    simp [M, hF0] at hM0
    linarith
  have hM' : HasDerivAt M (2 * (3 / 5 : ℝ) * deriv F 0 + 5 * deriv G 0) 0 := by
    apply hMd.congr_deriv
    simp [hF0, hG0]
    ring
  have hMdWithin := hM'.hasDerivWithinAt.congr_of_eventuallyEq
    (hEq.mono fun _ h => h.1.symm) hM0.symm
  have hmass : 2 * (3 / 5 : ℝ) * deriv F 0 + 5 * deriv G 0 = 0 := by
    rw [← hMdWithin.derivWithin (uniqueDiffWithinAt_Ioi 0)]
    simp
  have hFpow : ContinuousAt (fun s => F s ^ (gamma - 2)) 0 :=
    (Real.continuousAt_rpow_const (F 0) _ (Or.inl (by rw [hF0]; exact one_ne_zero))).comp hF.continuousAt
  have hFinv : ContinuousAt (fun s => (F s)⁻¹) 0 :=
    hF.continuousAt.inv₀ (by rw [hF0]; exact one_ne_zero)
  have hFc := hF.continuousAt
  have hGc := hG.continuousAt
  have hF'c := hF'.continuousAt
  have hG'c := hG'.continuousAt
  have hG''c := hG''.continuousAt
  have hEc : ContinuousAt E 0 := by unfold E; fun_prop
  have hE0 : E 0 = 0 :=
    tendsto_nhds_unique hEc.continuousWithinAt
      (tendsto_const_nhds.congr' (hEq.mono fun _ h => h.2.symm))
  have hmomentum : -(4 / 25 : ℝ) + 2 * deriv F 0 - 20 * epsilon * deriv G 0 = 0 := by
    norm_num [E, hF0, hG0] at hE0
    linear_combination hE0
  have hden : 0 < 2 + 8 * epsilon * (3 / 5 : ℝ) := by have := epsilon_pos; positivity
  have hquadratic : deriv F 0 = (4 / 25 : ℝ) / (2 + 8 * epsilon * (3 / 5 : ℝ)) := by
    apply (eq_div_iff hden.ne').mpr
    linear_combination hmomentum + (4 * epsilon) * hmass
  have hquad : deriv F 0 = densityQuadratic 0 := by
    rw [hquadratic]
    norm_num [densityQuadratic, centerTransport, centerSlope_zero, b_zero]
  refine ⟨by simpa only [centerSlope_zero] using hG0, hquad, ?_⟩
  rw [velocityCubic, ← hquad]
  norm_num [centerTransport, centerSlope_zero, b_zero]
  linarith

private theorem viscosity_center_chart (p : MatchedInput ν) :
    ∃ H : ℝ → ℝ, ContDiffAt ℝ 1 H 0 ∧ H 0 = viscosityLinear 0 ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), epsilon * profileViscosity 0 p.profile.R p.profile.V r = r * H (r ^ 2) := by
  let F := p.profile.R₀
  let G := p.profile.V₀
  have hF0 : F 0 = 1 := by
    have heq := p.profile.R_even 0 ⟨le_rfl, p.profile.η_pos⟩
    simpa [p.center_density, F] using heq.symm
  have hF : ContDiffAt ℝ 1 F 0 := p.profile.R₀_smooth.of_le (by simp)
  have hG : ContDiffAt ℝ 3 G 0 := p.profile.V₀_smooth.of_le (by simp)
  have hG' : ContDiffAt ℝ 2 (deriv G) 0 := hG.derivWithin (by norm_num)
  have hG'' : ContDiffAt ℝ 1 (deriv (deriv G)) 0 := hG'.derivWithin (by norm_num)
  let H (s : ℝ) := epsilon * (2 * (F s)⁻¹) *
    (10 * deriv G s + 4 * s * deriv (deriv G) s)
  have hFinv : ContDiffAt ℝ 1 (fun s => (F s)⁻¹) 0 := hF.inv (by rw [hF0]; exact one_ne_zero)
  have hG'c : ContDiffAt ℝ 1 (deriv G) 0 := hG'.of_le (by norm_num)
  have hH : ContDiffAt ℝ 1 H 0 := by unfold H; fun_prop
  have hH0 : H 0 = viscosityLinear 0 := by
    have hcoef := (center_coefficient_equations zero_mem_parameterInterval).2.2
    have hvel : deriv G 0 = velocityCubic 0 := p.center_coefficients.2.2
    simpa [H, hF0, hvel, mul_comm epsilon 2] using hcoef.symm
  refine ⟨H, hH, hH0, ?_⟩
  filter_upwards [center_chart_derivatives p] with r h
  rw [h.2.2.2.2]
  dsimp [H, F, G]
  ring

/-- The coefficient of the linear viscous term in the center expansion. -/
theorem MatchedInput.viscosity_linear_limit (p : MatchedInput ν) :
    Tendsto (fun r => epsilon * profileViscosity 0 p.profile.R p.profile.V r / r)
      (𝓝[>] (0 : ℝ)) (𝓝 (viscosityLinear 0)) := by
  obtain ⟨H, hH, hH0, hchart⟩ := viscosity_center_chart p
  have hsqC : Continuous (fun r : ℝ => r ^ 2) := continuous_id.pow 2
  have hsq : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hsqC.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
  rw [← hH0]
  apply (hH.continuousAt.tendsto.comp hsq).congr'
  filter_upwards [hchart, self_mem_nhdsWithin] with r h hr
  rw [h, mul_comm, mul_div_cancel_right₀ _ (ne_of_gt hr)]
  rfl

/-- The cubic error after subtracting the linear viscous term at the center. -/
theorem MatchedInput.viscosity_taylor_remainder (p : MatchedInput ν) :
    (fun r => epsilon * profileViscosity 0 p.profile.R p.profile.V r - viscosityLinear 0 * r)
      =O[𝓝[>] (0 : ℝ)] (fun r => r ^ 3) := by
  obtain ⟨H, hH, hH0, hchart⟩ := viscosity_center_chart p
  have hsmall : (fun s => H s - H 0) =O[𝓝 (0 : ℝ)] (fun s => s) := by
    simpa only [sub_zero] using (hH.differentiableAt (by simp)).isBigO_sub
  have hsqC : Continuous (fun r : ℝ => r ^ 2) := continuous_id.pow 2
  have hsq : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hsqC.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have h := (isBigO_refl (fun r : ℝ => r) (𝓝[>] (0 : ℝ))).mul (hsmall.comp_tendsto hsq)
  refine (h.congr' ?_ (Eventually.of_forall fun r => by dsimp [Function.comp_def]; ring))
  filter_upwards [hchart] with r hr
  dsimp [Function.comp_def]
  rw [hr, ← hH0]
  ring

theorem MatchedInput.viscosity_near_center (p : MatchedInput ν) :
    ∃ η > 0, ∀ r ∈ Ioo 0 η, profileViscosity 0 p.profile.R p.profile.V r < 0 := by
  have hc : viscosityLinear 0 < 0 :=
    (RadialImplosion.center_coefficients zero_mem_parameterInterval).2.2
  obtain ⟨C, hC⟩ := isBigO_iff.mp p.viscosity_taylor_remainder
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), C * r ^ 2 < -viscosityLinear 0 := by
    have h : ContinuousAt (fun r : ℝ => C * r ^ 2) 0 :=
      (continuous_const.mul (continuous_id.pow 2)).continuousAt
    have ht : Tendsto (fun r : ℝ => C * r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    exact ht.eventually (eventually_lt_nhds (by linarith))
  have hsign : ∀ᶠ r in 𝓝[>] (0 : ℝ), profileViscosity 0 p.profile.R p.profile.V r < 0 := by
    filter_upwards [hC, hsmall, self_mem_nhdsWithin] with r hv hs hr
    have hr' : 0 < r := hr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr'.le _)] at hv
    have hb := (le_abs_self _).trans hv
    have h := mul_lt_mul_of_pos_right hs hr'
    have hn : epsilon * profileViscosity 0 p.profile.R p.profile.V r < 0 := by
      nlinarith only [hb, h]
    exact lt_of_not_ge fun h => (not_lt_of_ge (mul_nonneg epsilon_pos.le h)) hn
  exact mem_nhdsGT_iff_exists_Ioo_subset.mp hsign

end

end ConstantViscosity
