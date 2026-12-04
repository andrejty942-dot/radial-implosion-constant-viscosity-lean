import ConstantViscosity.CenterViscosity
import Mathlib.Analysis.Calculus.Taylor

open Asymptotics Filter Set RadialImplosion
open scoped ContDiff Topology

namespace ConstantViscosity

private theorem first_order_remainder {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0) :
    (fun s => g s - (g 0 + deriv g 0 * s)) =O[𝓝[>] 0] (fun s => s ^ 2) := by
  obtain ⟨d, hd, hlocal⟩ : ∃ d > 0, ∀ s ∈ Metric.ball (0 : ℝ) d, ContDiffAt ℝ 2 g s := by
    exact Metric.mem_nhds_iff.mp (hg.eventually (by norm_num))
  have hsub : Icc (0 : ℝ) (d / 2) ⊆ Metric.ball 0 d := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2]
  have hd2 : 0 < d / 2 := by positivity
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := 1) hd2.le
    (fun s hs => (hlocal s (hsub hs)).contDiffWithinAt)
  have he (s : ℝ) : taylorWithinEval g 1 (Icc 0 (d / 2)) 0 s = g 0 + deriv g 0 * s := by
    change taylorWithinEval g (0 + 1) (Icc 0 (d / 2)) 0 s = _
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hd2) (hg.of_le (by norm_num))
      (left_mem_Icc.mpr hd2.le), iteratedDeriv_one]
    simp only [Nat.zero_add, sub_zero, pow_one, smul_eq_mul]
    ring
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨d / 2, hd2, Subset.rfl⟩] with s hs
  simpa only [he, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s), Nat.reduceAdd]
    using hC s ⟨hs.1.le, hs.2.le⟩

/-- The two remainders in the center expansions used for Theorem 1. -/
theorem MatchedInput.center_taylor_remainders [ν : ProfileNormalization] (p : MatchedInput ν) :
    (fun r => p.profile.R r - (1 + densityQuadratic 0 * r ^ 2)) =O[𝓝[>] 0] (fun r => r ^ 4) ∧
    (fun r => p.profile.V r - (centerSlope 0 * r + velocityCubic 0 * r ^ 3))
      =O[𝓝[>] 0] (fun r => r ^ 5) := by
  let F := p.profile.R₀
  let G := p.profile.V₀
  have hsquare : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hcont : Continuous (fun r : ℝ => r ^ 2) := continuous_id.pow 2
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
      exact mem_Ioi.mpr (sq_pos_of_pos (mem_Ioi.mp hr))
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 p.profile.η :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨_, p.profile.η_pos, Subset.rfl⟩
  have hF0 : F 0 = 1 := by
    simpa [F, p.center_density] using (p.profile.R_even 0 ⟨le_rfl, p.profile.η_pos⟩).symm
  obtain ⟨hG0, hF1, hG1⟩ := p.center_coefficients
  have hF := (first_order_remainder (p.profile.R₀_smooth.of_le (by simp))).comp_tendsto hsquare
  have hG := (first_order_remainder (p.profile.V₀_smooth.of_le (by simp))).comp_tendsto hsquare
  constructor
  · obtain ⟨C, hC⟩ := isBigO_iff.mp hF
    refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [hsmall, hC] with r hr hb
    rw [p.profile.R_even r ⟨hr.1.le, hr.2⟩]
    simpa [Function.comp_def, F, hF0, hF1, ← pow_mul] using hb
  · have hGmul := (isBigO_refl (fun r : ℝ => r) (𝓝[>] (0 : ℝ))).mul hG
    obtain ⟨C, hC⟩ := isBigO_iff.mp hGmul
    refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [hsmall, hC] with r hr hb
    rw [p.profile.V_odd r ⟨hr.1.le, hr.2⟩]
    change ‖r * (G (r ^ 2) - (G 0 + deriv G 0 * r ^ 2))‖ ≤ C * ‖r * (r ^ 2) ^ 2‖ at hb
    rw [show r * (r ^ 2) ^ 2 = r ^ 5 by ring] at hb
    rw [← hG0, ← hG1]
    convert hb using 2
    simp only [G]
    ring

end ConstantViscosity
