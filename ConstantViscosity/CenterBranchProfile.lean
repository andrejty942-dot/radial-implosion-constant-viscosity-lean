import ConstantViscosity.CenterStart
import RadialImplosion.CenterSeriesEquations
import RadialImplosion.ProfileGluing
import Mathlib.Tactic

open Filter Set RadialImplosion RadialImplosion.Center
open scoped ContDiff Topology

namespace ConstantViscosity

noncomputable section

variable [ν : ProfileNormalization]

theorem exists_regularProfile_center
    (he : |epsilon - centerEpsilonReference| ≤ 0.001) :
    ∃ (P : RegularProfileOn 0 (Ioc 0 (1 / 4))) (R₀ V₀ : ℝ → ℝ),
      ContDiffAt ℝ ∞ R₀ 0 ∧ ContDiffAt ℝ ∞ V₀ 0 ∧
      P.R 0 = 1 ∧
      (∀ r ∈ Ico (0 : ℝ) (1 / 4), P.R r = R₀ (r ^ 2)) ∧
      (∀ r ∈ Ico (0 : ℝ) (1 / 4), P.V r = r * V₀ (r ^ 2)) ∧
      ContinuousOn P.R (Icc 0 (1 / 4)) ∧
      ContinuousOn P.V (Icc 0 (1 / 4)) ∧
      profileState P.R P.V (1 / 5) = centerStart epsilon
        (by simpa only [centerClosedDisk, Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs] using he) := by
  have hε : (epsilon : ℂ) ∈ centerClosedDisk := by
    simpa only [centerClosedDisk, Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] using he
  let A := centerFixedPoint (epsilon : ℂ) hε
  obtain ⟨hv, hS, hℓ, hv0, hS0, hℓ0, hpos, hEq⟩ :=
    centerBranch_of_fixedPoint (he := he) (centerFixedPoint_isFixedPt (epsilon : ℂ) hε)
  let v : ℝ → ℝ := fun x => (centerSeriesEval (centerWeightedVelocity A.1) x).re
  let S : ℝ → ℝ := fun x => (centerSeriesEval A.1 x).re
  let ℓ : ℝ → ℝ := fun x => (centerSeriesEval (centerWeightedLog A.1) x).re
  let I : Set ℝ := Ioo (-1 / 2) (1 / 2)
  have hI : IsOpen I := isOpen_Ioo
  have hSq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 4) : r ^ 2 ∈ I := by
    have hsq : r ^ 2 ≤ 1 / 16 := by nlinarith
    exact ⟨by linarith [sq_nonneg r], by linarith⟩
  let R₀ (z : ℝ) : ℝ := Real.exp (ℓ z)
  let V₀ (z : ℝ) : ℝ := centerSlope 0 + v z
  let R (r : ℝ) : ℝ := R₀ (r ^ 2)
  let V (r : ℝ) : ℝ := r * V₀ (r ^ 2)
  have h0I : (0 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have hR₀ : ContDiffAt ℝ ∞ R₀ 0 :=
    (hℓ.contDiffAt (hI.mem_nhds h0I)).exp
  have hV₀ : ContDiffAt ℝ ∞ V₀ 0 :=
    contDiffAt_const.add (hv.contDiffAt (hI.mem_nhds h0I))
  have hR_cont : ContinuousOn R (Icc 0 (1 / 4)) := by
    have hc : ContinuousOn ℓ I := hℓ.continuousOn
    exact Real.continuous_exp.comp_continuousOn
      (hc.comp (continuous_pow 2).continuousOn (fun r (hr : r ∈ Icc (0 : ℝ) (1 / 4)) => hSq hr.1 hr.2))
  have hV_cont : ContinuousOn V (Icc 0 (1 / 4)) := by
    have hc : ContinuousOn v I := hv.continuousOn
    exact continuousOn_id.mul (continuousOn_const.add
      (hc.comp (continuous_pow 2).continuousOn (fun r hr => hSq hr.1 hr.2)))
  have hRes : ∀ r ∈ Ioc (0 : ℝ) (1 / 4),
      normalizedMassResidual 0 R V r = 0 ∧ normalizedMomentumResidual 0 R V r = 0 := by
    intro r hr
    have hrI := hSq hr.1.le hr.2
    have hden : centerTransport 0 + v (r ^ 2) ≠ 0 := by
      linarith [hpos (r ^ 2) hrI]
    exact centerSeries_profile_equations hI hr.1 hrI hden
      (hv.differentiableOn (by simp)) (hS.differentiableOn (by simp))
      (hℓ.differentiableOn (by simp))
      (fun z hz => (hEq z hz).1)
      (fun z hz => (hEq z hz).2.1)
      (fun z hz => (hEq z hz).2.2)
  refine ⟨{
    R := R
    V := V
    R_smooth := fun r hr => by
      have hrI := hSq hr.1.le hr.2
      have hsq : ContDiff ℝ ∞ (fun y : ℝ => y ^ 2) := by fun_prop
      exact ((hℓ.contDiffAt (hI.mem_nhds hrI)).comp_of_eq r hsq.contDiffAt (mapsTo_univ _ _) rfl).exp
    V_smooth := fun r hr => by
      have hrI := hSq hr.1.le hr.2
      have hsq : ContDiff ℝ ∞ (fun y : ℝ => y ^ 2) := by fun_prop
      exact contDiffAt_id.mul (contDiffAt_const.add
        ((hv.contDiffAt (hI.mem_nhds hrI)).comp_of_eq r hsq.contDiffAt (mapsTo_univ _ _) rfl))
    R_pos := fun r _ => Real.exp_pos _
    transport_ne := fun r hr => by
      have hrI := hSq hr.1.le hr.2
      change b 0 + r * (centerSlope 0 + v (r ^ 2)) / r ≠ 0
      rw [mul_div_cancel_left₀ _ hr.1.ne']
      have : b 0 + centerSlope 0 = centerTransport 0 := rfl
      linarith [hpos (r ^ 2) hrI]
    mass := fun r hr => (hRes r hr).1
    momentum := fun r hr => (hRes r hr).2
  }, R₀, V₀, hR₀, hV₀, ?_, fun _ _ => rfl, fun _ _ => rfl, hR_cont, hV_cont, ?_⟩
  · simp [R, R₀]; exact hℓ0
  · have h125 : (1 / 25 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
    have hv_diff : DifferentiableAt ℝ v (1 / 25 : ℝ) :=
      (hv.differentiableOn (by simp) _ h125).differentiableAt (hI.mem_nhds h125)
    have hV_deriv : HasDerivAt V
        ((centerSlope 0 + v ((1 / 5 : ℝ) ^ 2)) + (1 / 5 : ℝ) * (2 * (1 / 5 : ℝ) * deriv v ((1 / 5 : ℝ) ^ 2)))
        (1 / 5 : ℝ) := by
      have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * (1 / 5 : ℝ)) (1 / 5 : ℝ) := by
        simpa using (hasDerivAt_pow 2 (1 / 5 : ℝ))
      have hvc : HasDerivAt (fun r : ℝ => centerSlope 0 + v (r ^ 2))
          (deriv v (1 / 25 : ℝ) * (2 * (1 / 5 : ℝ))) (1 / 5 : ℝ) := by
        simpa only [zero_add, Function.comp_apply] using
          (hasDerivAt_const (1 / 5 : ℝ) (centerSlope 0)).fun_add
            (hv_diff.hasDerivAt.comp_of_eq (1 / 5 : ℝ) hsq (by norm_num))
      have hm := (hasDerivAt_id (1 / 5 : ℝ)).fun_mul hvc
      convert hm using 1
      · rfl
      · simp only [id_eq]
        rw [show (1 / 5 : ℝ) ^ 2 = 1 / 25 by norm_num]
        ring
    have hode := (hEq (1 / 25) h125).1
    have hdV : deriv V (1 / 5) = centerSlope 0 + S (1 / 25) - 2 * v (1 / 25) := by
      rw [hV_deriv.deriv]
      rw [show (1 / 5 : ℝ) ^ 2 = 1 / 25 by norm_num] at *
      linarith
    have hslope : centerSlope 0 = -(1 / 5 : ℝ) := by
      norm_num [centerSlope_zero]
    funext i
    fin_cases i
    · change 16 * (V (1 / 5) / (1 / 5)) =
        (16 * (-(1 / 5 : ℂ) + centerSeriesEval (centerWeightedVelocity A.1) (1 / 25 : ℂ))).re
      simp only [V, V₀, hslope]
      norm_num [v, Complex.ofReal_div]
    · change deriv V (1 / 5) =
        (-(1 / 5 : ℂ) + centerSeriesEval A.1 (1 / 25 : ℂ) -
          2 * centerSeriesEval (centerWeightedVelocity A.1) (1 / 25 : ℂ)).re
      rw [hdV, hslope]
      norm_num [v, S, Complex.ofReal_div]
    · change 4 * Real.log (R (1 / 5)) =
        (4 * centerSeriesEval (centerWeightedLog A.1) (1 / 25 : ℂ)).re
      simp only [R, R₀, Real.log_exp]
      norm_num [ℓ, Complex.ofReal_div]

end

end ConstantViscosity
