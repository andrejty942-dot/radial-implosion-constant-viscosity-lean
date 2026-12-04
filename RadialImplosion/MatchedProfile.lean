module

public import RadialImplosion.ProfileLocalization
public import RadialImplosion.OneSidedTail
public import RadialImplosion.ActiveViscosity
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace RadialImplosion

variable [ProfileNormalization]

/-- The analytic output required of the shooting and matching argument.
The tail is only required to be smooth on its one-sided interval. -/
structure MatchedProfile (θ : ℝ) where
  R : ℝ → ℝ
  V : ℝ → ℝ
  R₀ : ℝ → ℝ
  V₀ : ℝ → ℝ
  φ : ℝ → ℝ
  ψ : ℝ → ℝ
  η : ℝ
  L : ℝ
  η_pos : 0 < η
  L_pos : 0 < L
  R_smooth : ContDiffOn ℝ ∞ R (Ioi 0)
  V_smooth : ContDiffOn ℝ ∞ V (Ioi 0)
  R₀_smooth : ContDiffAt ℝ ∞ R₀ 0
  V₀_smooth : ContDiffAt ℝ ∞ V₀ 0
  R_even : ∀ r ∈ Ico (0 : ℝ) η, R r = R₀ (r ^ 2)
  V_odd : ∀ r ∈ Ico (0 : ℝ) η, V r = r * V₀ (r ^ 2)
  R_pos : ∀ r ≥ 0, 0 < R r
  mass : ∀ r > 0, normalizedMassResidual θ R V r = 0
  momentum : ∀ r > 0, normalizedMomentumResidual θ R V r = 0
  R_cont : ContinuousOn R (Icc 0 L)
  V_cont : ContinuousOn V (Icc 0 L)
  φ_smooth : ContDiffOn ℝ ∞ φ (Icc 0 (L ^ (-(b θ)⁻¹)))
  ψ_smooth : ContDiffOn ℝ ∞ ψ (Icc 0 (L ^ (-(b θ)⁻¹)))
  φ_pos : 0 < φ 0
  ψ_ne : ψ 0 ≠ 0
  R_tail : ∀ r > L, R r = r ^ (-beta θ) * φ (r ^ (-(b θ)⁻¹))
  V_tail : ∀ r > L, V r = r ^ (-sigma θ) * ψ (r ^ (-(b θ)⁻¹))

/-- The exact matched profile yields the full forced theorem for every
positive ambient density. Active viscosity follows from the decay and
the nonzero velocity trace of the tail. -/
theorem physical_localization_of_matched_profile {θ : ℝ} (hθ : θ ∈ parameterInterval)
    (p : MatchedProfile θ) :
    ∀ ρInfinity > 0, ∃ S : Implosion θ ρInfinity,
      S.R = rescaleProfile (densityScale θ) (radiusScale θ) p.R ∧
      S.V = rescaleProfile (radiusScale θ) (radiusScale θ) p.V ∧
      S.ProfileLocalization ∧
      ∃ DT : ℝ, ∀ t ∈ Ico 0 S.T, S.excessMass t = DT := by
  have hb : 0 < b θ := by linarith [(scale_bounds hθ).2.2.1]
  have hσ : 0 < sigma θ := div_pos (sub_pos.mpr (scale_bounds hθ).2.2.2) hb
  have hL := Real.rpow_pos_of_pos p.L_pos (-(b θ)⁻¹)
  obtain ⟨φ, hφ, heφ⟩ := exists_contDiff_extension_Icc_via_openai hL p.φ_smooth
  obtain ⟨ψ, hψ, heψ⟩ := exists_contDiff_extension_Icc_via_openai hL p.ψ_smooth
  have hφ0 : 0 < φ 0 := (heφ ⟨le_rfl, hL.le⟩).symm ▸ p.φ_pos
  have hψ0 : ψ 0 ≠ 0 := (heψ ⟨le_rfl, hL.le⟩).symm ▸ p.ψ_ne
  have htail (r : ℝ) (hr : p.L < r) :
      r ^ (-(b θ)⁻¹) ∈ Icc 0 (p.L ^ (-(b θ)⁻¹)) :=
    ⟨Real.rpow_nonneg (p.L_pos.trans hr).le _,
      (Real.rpow_le_rpow_iff_of_neg (p.L_pos.trans hr) p.L_pos (neg_lt_zero.mpr (inv_pos.mpr hb))).mpr hr.le⟩
  have hR (r : ℝ) (hr : p.L < r) : p.R r = r ^ (-beta θ) * φ (r ^ (-(b θ)⁻¹)) := by
    rw [p.R_tail r hr, heφ (htail r hr)]
  have hV (r : ℝ) (hr : p.L < r) : p.V r = r ^ (-sigma θ) * ψ (r ^ (-(b θ)⁻¹)) := by
    rw [p.V_tail r hr, heψ (htail r hr)]
  have hψlim : Tendsto (fun r : ℝ => ψ (r ^ (-(b θ)⁻¹))) atTop (𝓝 (ψ 0)) :=
    hψ.continuous.continuousAt.tendsto.comp (tendsto_rpow_neg_atTop (inv_pos.mpr hb))
  have htend : Tendsto p.V atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop hσ).mul hψlim
    have heq : (fun r : ℝ => r ^ (-sigma θ) * ψ (r ^ (-(b θ)⁻¹))) =ᶠ[atTop] p.V :=
      (eventually_gt_atTop p.L).mono fun r hr => (hV r hr).symm
    simpa only [zero_mul] using hh.congr' heq
  have hnz : ∃ r > 0, p.V r ≠ 0 := by
    have hh : ∀ᶠ r : ℝ in atTop, ψ (r ^ (-(b θ)⁻¹)) ≠ 0 :=
      hψlim.eventually (isOpen_ne.mem_nhds hψ0)
    obtain ⟨r, hr, hsv⟩ := ((eventually_gt_atTop p.L).and hh).exists
    have hr0 := p.L_pos.trans hr
    exact ⟨r, hr0, by rw [hV r hr]; exact mul_ne_zero (Real.rpow_pos_of_pos hr0 _).ne' hsv⟩
  have hVc : ContinuousOn p.V (Ici 0) := by
    rw [← Icc_union_Ici_eq_Ici p.L_pos.le]
    exact p.V_cont.union_of_isClosed (p.V_smooth.continuousOn.mono
      (fun _ hz => p.L_pos.trans_le hz)) isClosed_Icc isClosed_Ici
  have hV0 : p.V 0 = 0 := by simpa using p.V_odd 0 ⟨le_rfl, p.η_pos⟩
  obtain ⟨r, hr, hactive⟩ := exists_active_profileViscosity_of_nonzero_decay
    (θ := θ) (fun r hr => p.R_pos r hr.le) hVc hV0 htend (p.V_smooth.of_le (by simp)) hnz
  let k := radiusScale θ
  have hk : 0 < k := radiusScale_pos θ
  let ξ := k * r
  have hξ : 0 < ξ := mul_pos hk hr
  have hx : ξ / k = r := by dsimp [ξ]; field_simp [hk.ne']
  have hRv := (p.R_smooth r hr).contDiffAt (isOpen_Ioi.mem_nhds hr)
  have hVv : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ p.V y :=
    (eventually_gt_nhds hr).mono fun y hy =>
      ((p.V_smooth y hy).contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by simp)
  have hV' : ContDiffOn ℝ ∞ (deriv p.V) (Ioi 0) := p.V_smooth.deriv_of_isOpen isOpen_Ioi (by simp)
  have hVvv := (hV' r hr).contDiffAt (isOpen_Ioi.mem_nhds hr)
  have hphys := profileViscosity_rescaleProfile (θ := θ) (densityScale_pos θ) hk hξ
    (by rw [hx]; exact hRv.differentiableAt (by simp)) (by rw [hx]; exact p.R_pos r hr.le)
    (by rw [hx]; exact hVv) (by rw [hx]; exact hVvv.differentiableAt (by simp))
  intro ρInf hInf
  refine exists_implosion_of_smooth_profile_with_localization hθ hInf p.η_pos p.L_pos
    p.R_smooth p.V_smooth p.R₀_smooth p.V₀_smooth p.R_even p.V_odd p.R_pos p.mass p.momentum
    p.R_cont p.V_cont hφ hψ hφ0 hR hV ⟨ξ, hξ, ?_⟩
  rw [hphys, hx]
  exact mul_ne_zero (div_ne_zero (Real.rpow_pos_of_pos (densityScale_pos θ) _).ne' hk.ne') hactive

theorem physical_fields_of_matched_profile {θ : ℝ} (hθ : θ ∈ parameterInterval)
    (p : MatchedProfile θ) :
    ∀ ρInfinity > 0, ∃ S : Implosion θ ρInfinity,
      S.R = rescaleProfile (densityScale θ) (radiusScale θ) p.R ∧
      S.V = rescaleProfile (radiusScale θ) (radiusScale θ) p.V ∧
      ∃ DT : ℝ, ∀ t ∈ Ico 0 S.T, S.excessMass t = DT := by
  intro ρInfinity hInf
  obtain ⟨S, hR, hV, _, hMass⟩ := physical_localization_of_matched_profile hθ p ρInfinity hInf
  exact ⟨S, hR, hV, hMass⟩

theorem implosion_of_matched_profile {θ : ℝ} (hθ : θ ∈ parameterInterval)
    (profile : Nonempty (MatchedProfile θ)) :
    ∀ ρInfinity > 0, Nonempty (Implosion θ ρInfinity) := by
  obtain ⟨p⟩ := profile
  intro ρInfinity hInf
  obtain ⟨S, _⟩ := physical_fields_of_matched_profile hθ p ρInfinity hInf
  exact ⟨S⟩


theorem main_of_matched_profile
    (hex : ∃ θ ∈ parameterInterval, Nonempty (MatchedProfile θ)) : MainClaim := by
  obtain ⟨θ, hθ, hp⟩ := hex
  exact ⟨θ, hθ, implosion_of_matched_profile hθ hp⟩

end RadialImplosion
