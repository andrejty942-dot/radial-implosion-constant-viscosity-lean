import ConstantViscosity.CenterSeries
import RadialImplosion.CenterWeightedEvaluation
import RadialImplosion.CenterSeriesEquations
import Mathlib.Analysis.Complex.RealDeriv

open ConstantViscosity Filter Metric PowerSeries Set
open scoped ContDiff Topology

namespace RadialImplosion.Center

noncomputable section

private theorem eval_differentiable (A : CenterSeries) :
    DifferentiableOn ℂ (centerSeriesEval A) (ball 0 (1 / 2)) := by
  simpa only [Metric.eball_coe, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
    (centerSeriesEval_hasPowerSeries A).differentiableOn

private theorem eval_zero (A : CenterSeries) :
    centerSeriesEval A 0 = coeff 0 (A : PowerSeries ℂ) := by
  unfold centerSeriesEval
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

private theorem eval_real {A : CenterSeries} (hA : centerSeriesConj A = A) (x : ℝ) :
    centerSeriesEval A x = ((centerSeriesEval A x).re : ℂ) := by
  have hc (n : ℕ) : coeff n (A : PowerSeries ℂ) = ((coeff n (A : PowerSeries ℂ)).re : ℂ) := by
    have h := congrArg (fun B : CenterSeries => coeff n (B : PowerSeries ℂ)) hA
    rw [centerSeriesConj_coeff] at h
    have hi := congrArg Complex.im h
    change -_ = _ at hi
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
  have hterm (n : ℕ) : coeff n (A : PowerSeries ℂ) * (x : ℂ) ^ n =
      (((coeff n (A : PowerSeries ℂ)).re * x ^ n : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← hc n]
  simp only [centerSeriesEval, hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]

private theorem variable_mul_eval {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (A : CenterSeries)
    (hA : coeff 0 (A : PowerSeries ℂ) = 0) :
    centerSeriesEval A z = z * centerSeriesEval (centerSeriesShift A) z := by
  have h := (centerSeriesEvalHom hz).map_mul centerSeriesVariable (centerSeriesShift A)
  change centerSeriesEval (centerSeriesVariable * centerSeriesShift A) z =
    centerSeriesEval centerSeriesVariable z * centerSeriesEval (centerSeriesShift A) z at h
  simpa only [centerSeriesVariable_mul_shift A hA, centerSeriesEvalVariable] using h

private theorem eval_euler {A B : CenterSeries} {α : ℝ} (hα : 1 < α + 2)
    (hA : coeff 0 (A : PowerSeries ℂ) = 0) (hB : coeff 0 (B : PowerSeries ℂ) = 0)
    (hcoeff : ∀ n, coeff (n + 1) (A : PowerSeries ℂ) =
      (2 * (n : ℂ) + ((α + 2 : ℝ) : ℂ))⁻¹ * coeff (n + 1) (B : PowerSeries ℂ))
    {z : ℂ} (hz : z ∈ ball 0 (1 / 2)) :
    2 * z * deriv (centerSeriesEval A) z + (α : ℂ) * centerSeriesEval A z = centerSeriesEval B z := by
  have hα' : 1 < (((α + 2 : ℝ) : ℂ)).re := by simpa only [Complex.ofReal_re] using hα
  have hS : centerSeriesShift A = centerSeriesIntegral ((α + 2 : ℝ) : ℂ) hα' (centerSeriesShift B) := by
    apply Subtype.ext
    ext n
    simpa only [centerSeriesShift, coeff_mk, centerSeriesIntegral, centerSeriesDiagonal_coeff] using hcoeff n
  have hEq {w : ℂ} (hw : w ∈ ball (0 : ℂ) (1 / 2)) :
      centerSeriesEval A w = w * centerIntegral (α + 2) (centerSeriesEval (centerSeriesShift B)) w := by
    have hw' : ‖w‖ ≤ 1 / 2 := le_of_lt (by simpa only [mem_ball, dist_zero_right] using hw)
    rw [variable_mul_eval hw' A hA, hS, ← centerSeriesEval_integral hα' hw', complexCenterIntegral_real]
  have he : centerSeriesEval A =ᶠ[𝓝 z]
      (fun w => w * centerIntegral (α + 2) (centerSeriesEval (centerSeriesShift B)) w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hEq hw
  have hz' : ‖z‖ ≤ 1 / 2 := le_of_lt (by simpa only [mem_ball, dist_zero_right] using hz)
  rw [he.deriv_eq, hEq hz, variable_mul_eval hz' B hB]
  simpa only [Complex.ofReal_add, Complex.ofReal_ofNat, add_sub_cancel_right] using
    centerIntegral_unfactor hα (eval_differentiable (centerSeriesShift B)) hz

private theorem eval_exp {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (A : CenterSeries) :
    centerSeriesEval (NormedSpace.exp A) z = Complex.exp (centerSeriesEval A z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (centerSeriesEvalHom hz)
    (centerSeriesEvalHom_continuous hz) A
    ((NormedSpace.expSeries_radius_eq_top ℂ CenterSeries).symm ▸ edist_lt_top _ _)

private theorem eval_inverse {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) {A : CenterSeries} (hA : ‖A‖ ≤ 0.008) :
    centerSeriesEval (centerSeriesInverse (3 / 5) A) z = (3 / 5 + centerSeriesEval A z)⁻¹ := by
  let E := centerSeriesEvalHom hz
  have h := congrArg E (centerSeriesInverse_bounds centerTransportNorm hA).1
  rw [map_mul, map_add, map_one] at h
  change (centerSeriesEval (centerSeriesConstant (3 / 5)) z + centerSeriesEval A z) * _ = 1 at h
  rw [centerSeriesEvalConstant] at h
  have hne : (3 / 5 : ℂ) + centerSeriesEval A z ≠ 0 := by
    intro he
    rw [he, zero_mul] at h
    exact zero_ne_one h
  exact mul_left_cancel₀ hne (h.trans (mul_inv_cancel₀ hne).symm)

variable [ProfileNormalization]

private theorem eta_real : centerEta (epsilon : ℂ) = ((1 / (2 * epsilon) : ℝ) : ℂ) := by
  unfold centerEta
  push_cast
  rw [one_div]

private theorem decay_real : centerDecay (epsilon : ℂ) = ((centerSeriesDecay 0 : ℝ) : ℂ) := by
  rw [centerDecay, eta_real]
  norm_num [centerSeriesDecay, centerTransport, b_zero, ConstantViscosity.centerSlope_zero,
    Complex.ofReal_div]

structure IsCenterBranch (v S ℓ : ℝ → ℝ) : Prop where
  v_smooth : ContDiffOn ℝ ∞ v (Ioo (-1 / 2) (1 / 2))
  S_smooth : ContDiffOn ℝ ∞ S (Ioo (-1 / 2) (1 / 2))
  l_smooth : ContDiffOn ℝ ∞ ℓ (Ioo (-1 / 2) (1 / 2))
  v_zero : v 0 = 0
  S_zero : S 0 = 0
  l_zero : ℓ 0 = 0
  transport_pos : ∀ x ∈ Ioo (-1 / 2) (1 / 2), 0.592 ≤ centerTransport 0 + v x
  equations : ∀ z ∈ Ioo (-1 / 2) (1 / 2),
    2 * z * deriv v z + 3 * v z = S z ∧ 2 * z * deriv ℓ z = -S z / (centerTransport 0 + v z) ∧
    2 * z * deriv S z + centerSeriesDecay 0 * S z =
      (1 / (2 * epsilon)) * z * Real.exp ((1 - 0) * ℓ z) *
        centerSeriesJc (centerSlope 0) (centerTransport 0) (v z) (S z) +
      centerSeriesEc 0 (centerSlope 0) (centerTransport 0) (centerSeriesDecay 0) (v z) (S z) (ℓ z) * S z

/-- Any fixed point of the weighted contraction yields a real center branch. -/
theorem centerBranch_of_fixedPoint {he : |epsilon - centerEpsilonReference| ≤ 0.001}
    {A : centerWeightedBall}
    (hfix : centerWeightedMap
      (center_parameter_bounds (e := (epsilon : ℂ)) (by simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using he)).1
      (center_parameter_bounds (e := (epsilon : ℂ)) (by simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using he)).2.le
      A = A) :
    IsCenterBranch
      (fun x : ℝ => (centerSeriesEval (centerWeightedVelocity A.1) x).re)
      (fun x : ℝ => (centerSeriesEval A.1 x).re)
      (fun x : ℝ => (centerSeriesEval (centerWeightedLog A.1) x).re) := by
  have he' : ‖(epsilon : ℂ) - (centerEpsilonReference : ℂ)‖ ≤ 0.001 := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using he
  let W := centerWeightedVelocity A.1
  let L := centerWeightedLog A.1
  let logSource := -(A.1 * centerSeriesInverse (3 / 5) W)
  let source := centerWeightedRHS (epsilon : ℂ) A.1
  let v (x : ℝ) := (centerSeriesEval W x).re
  let S (x : ℝ) := (centerSeriesEval A.1 x).re
  let ℓ (x : ℝ) := (centerSeriesEval L x).re
  have hreal : centerSeriesConj A.1 = A.1 := centerWeighted_fixedPoint_real hfix
  obtain ⟨hwreal, hlreal⟩ := centerWeighted_real_components hreal
  have hDisc (x : ℝ) (hx : x ∈ Ioo (-1 / 2) (1 / 2)) : (x : ℂ) ∈ ball (0 : ℂ) (1 / 2) := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hx.1], hx.2⟩
  have hSmooth (C : CenterSeries) :
      ContDiffOn ℝ ∞ (fun x : ℝ => (centerSeriesEval C x).re) (Ioo (-1 / 2) (1 / 2)) := by
    intro x hx
    have hx' := hDisc x hx
    exact (((eval_differentiable C).contDiffOn isOpen_ball _ hx').contDiffAt
      (isOpen_ball.mem_nhds hx')).real_of_complex.contDiffWithinAt
  refine ⟨hSmooth W, hSmooth A.1, hSmooth L,
    by simp [eval_zero], by simp [eval_zero, A.2.1], by simp [eval_zero], ?_, ?_⟩
  · intro x hx
    have hd : ‖(x : ℂ)‖ ≤ 1 / 2 := le_of_lt (by simpa only [mem_ball, dist_zero_right] using hDisc x hx)
    have hb := (Complex.abs_re_le_norm (centerSeriesEval W x)).trans
      ((centerSeriesEval_norm W hd).trans (centerWeightedVelocity_norm A.2.2))
    norm_num [centerTransport, b_zero, ConstantViscosity.centerSlope_zero]
    linarith [(abs_le.mp hb).1]
  · intro x hx
    have hz := hDisc x hx
    have hz' : ‖(x : ℂ)‖ ≤ 1 / 2 := le_of_lt (by simpa only [mem_ball, dist_zero_right] using hz)
    have hLg : coeff 0 (logSource : PowerSeries ℂ) = 0 := by
      have hS := A.2.1
      rw [coeff_zero_eq_constantCoeff_apply] at hS ⊢
      simp [logSource, hS]
    have hRg : coeff 0 (source : PowerSeries ℂ) = 0 := by
      have hS := A.2.1
      rw [coeff_zero_eq_constantCoeff_apply] at hS ⊢
      simp [source, centerWeightedRHS, centerSeriesVariable, hS]
    have hV := eval_euler (α := 3) (by norm_num) (centerWeightedVelocity_zero A.1)
      A.2.1 (fun n => by
        have h := centerWeightedVelocity_coeff A.1 n
        norm_num at h ⊢
        exact h) hz
    have hL := eval_euler (α := 0) (by norm_num) (centerWeightedLog_zero A.1)
      hLg (fun n => by simpa [logSource, W] using centerWeightedLog_coeff A.1 n) hz
    have hD : 1 < centerSeriesDecay 0 + 2 := by
      have hd := (center_parameter_bounds he').2
      rw [decay_real, Complex.ofReal_re] at hd
      linarith
    have hS := eval_euler (α := centerSeriesDecay 0) hD A.2.1 hRg
      (fun n => by
        have h := centerWeightedMap_coeff (center_parameter_bounds he').1 (center_parameter_bounds he').2.le A n
        rw [hfix, decay_real] at h
        simpa [source] using h) hz
    have hd (C : CenterSeries) := (((eval_differentiable C) _ hz).differentiableAt
      (isOpen_ball.mem_nhds hz)).hasDerivAt.real_of_complex.deriv
    have hvR : centerSeriesEval W x = (v x : ℂ) := eval_real hwreal x
    have hsR : centerSeriesEval A.1 x = (S x : ℂ) := eval_real hreal x
    have hlR : centerSeriesEval L x = (ℓ x : ℂ) := eval_real hlreal x
    let E := centerSeriesEvalHom hz'
    have hLG : centerSeriesEval logSource x = -(S x : ℂ) / ((3 / 5 : ℂ) + v x) := by
      change E logSource = _
      dsimp [logSource]
      rw [map_neg, map_mul]
      change -(centerSeriesEval A.1 x * centerSeriesEval (centerSeriesInverse (3 / 5) W) x) = _
      rw [eval_inverse hz' (centerWeightedVelocity_norm A.2.2), hvR, hsR]
      ring
    have hRG : centerSeriesEval source x =
        (((1 / (2 * epsilon)) * x * Real.exp ((1 - 0) * ℓ x) *
          centerSeriesJc (centerSlope 0) (centerTransport 0) (v x) (S x) +
          centerSeriesEc 0 (centerSlope 0) (centerTransport 0) (centerSeriesDecay 0) (v x) (S x) (ℓ x) * S x : ℝ) : ℂ) := by
      dsimp [source]
      have hmul (f g : CenterSeries) : centerSeriesEval (f * g) x = centerSeriesEval f x * centerSeriesEval g x := E.map_mul f g
      have hadd (f g : CenterSeries) : centerSeriesEval (f + g) x = centerSeriesEval f x + centerSeriesEval g x := E.map_add f g
      have hsub (f g : CenterSeries) : centerSeriesEval (f - g) x = centerSeriesEval f x - centerSeriesEval g x := E.map_sub f g
      have hpow (f : CenterSeries) (n : ℕ) : centerSeriesEval (f ^ n) x = centerSeriesEval f x ^ n := E.map_pow f n
      simp only [centerWeightedRHS, centerWeightedE, centerWeightedJ, centerWeightedExp,
        hmul, hadd, hsub, hpow, eval_exp hz', centerSeriesEvalConstant,
        centerSeriesEvalVariable, show centerWeightedVelocity A.1 = W from rfl,
        show centerWeightedLog A.1 = L from rfl, hvR, hsR, hlR, eta_real, decay_real]
      norm_num [centerSeriesJc, centerSeriesEc, centerTransport, ConstantViscosity.b_zero,
        ConstantViscosity.centerSlope_zero, gamma, Complex.ofReal_exp, ← Complex.ofReal_div]
      rw [eval_inverse hz' (centerWeightedVelocity_norm A.2.2),
        show centerWeightedVelocity A.1 = W from rfl, hvR]
      push_cast
      ring
    have hv := congrArg Complex.re hV
    have hl := congrArg Complex.re hL
    have hs := congrArg Complex.re hS
    rw [hvR, hsR] at hv
    rw [hlR, hLG] at hl
    rw [hsR, hRG] at hs
    rw [hd W, hd L, hd A.1]
    refine ⟨?_, ?_, ?_⟩
    · simpa [Complex.add_re, Complex.mul_re] using hv
    · have hl' : ((-↑(S x) / ((3 / 5 : ℂ) + ↑(v x))) : ℂ).re = -S x / (3 / 5 + v x) := by
        rw [← Complex.ofReal_neg,
          show (3 / 5 : ℂ) + ↑(v x) = ((3 / 5 + v x : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_div, Complex.ofReal_re]
      rw [hl'] at hl
      norm_num [centerTransport, ConstantViscosity.b_zero, ConstantViscosity.centerSlope_zero]
      simpa [Complex.add_re, Complex.mul_re] using hl
    · rw [Complex.ofReal_re] at hs
      simpa [Complex.add_re, Complex.mul_re] using hs

/-- The real center used for shooting is the trace of the weighted fixed point. -/
theorem exists_center_branch (he : |epsilon - centerEpsilonReference| ≤ 0.001) :
    ∃ v S ℓ : ℝ → ℝ, IsCenterBranch v S ℓ := by
  have he' : ‖(epsilon : ℂ) - (centerEpsilonReference : ℂ)‖ ≤ 0.001 := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using he
  obtain ⟨A, hfix⟩ := exists_centerWeighted_fixedPoint he'
  exact ⟨_, _, _, centerBranch_of_fixedPoint (he := he) hfix⟩

end

end RadialImplosion.Center
