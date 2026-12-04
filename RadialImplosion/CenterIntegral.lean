module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ContDiff Interval Topology

namespace RadialImplosion.Center

noncomputable section

/-- Inverse of (2z\partial_z+\lambda) regular at the center. For the
factored unknowns (S/z,v/z,\ell/z) the weights have (lambda>1). -/
def centerIntegral (α : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (t ^ (α - 1) : ℝ) • f ((t ^ 2 : ℝ) • z)

private theorem scale_norm_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (z : ℂ) :
    ‖(t ^ 2 : ℝ) • z‖ ≤ ‖z‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [ht.2, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)])

private theorem scale_closed {t r : ℝ} {z : ℂ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ closedBall 0 r) : (t ^ 2 : ℝ) • z ∈ closedBall 0 r := by
  rw [mem_closedBall, dist_zero_right] at hz ⊢
  exact (scale_norm_le ht z).trans hz

private theorem scale_open {t r : ℝ} {z : ℂ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ ball 0 r) : (t ^ 2 : ℝ) • z ∈ ball 0 r := by
  rw [mem_ball, dist_zero_right] at hz ⊢
  exact (scale_norm_le ht z).trans_lt hz

private theorem integrand_continuous {p r : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hp : 0 ≤ p) (hf : ContinuousOn f (closedBall 0 r)) (hz : z ∈ closedBall 0 r) :
    ContinuousOn (fun t : ℝ => (t ^ p : ℝ) • f ((t ^ 2 : ℝ) • z)) (Icc 0 1) := by
  have hs : Continuous (fun t : ℝ => (t ^ 2 : ℝ) • z) := (continuous_id.pow 2).smul continuous_const
  exact (Real.continuous_rpow_const hp).continuousOn.smul
    (hf.comp hs.continuousOn (fun _ ht => scale_closed ht hz))

private theorem integrand_integrable {p r : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hp : 0 ≤ p) (hf : ContinuousOn f (closedBall 0 r)) (hz : z ∈ closedBall 0 r) :
    IntervalIntegrable (fun t : ℝ => (t ^ p : ℝ) • f ((t ^ 2 : ℝ) • z)) volume 0 1 := by
  exact (integrand_continuous hp hf hz).intervalIntegrable_of_Icc zero_le_one

private theorem weight_le_one {p t : ℝ} (hp : 0 ≤ p) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖t ^ p‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.1 _)]
  simpa only [Real.one_rpow] using Real.rpow_le_rpow ht.1 ht.2 hp

theorem centerIntegral_norm_le {α r M : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hα : 1 < α) (hz : z ∈ closedBall 0 r)
    (hM : ∀ y ∈ closedBall (0 : ℂ) r, ‖f y‖ ≤ M) :
    ‖centerIntegral α f z‖ ≤ M / α := by
  have hp : 0 ≤ α - 1 := sub_nonneg.mpr hα.le
  have hw : (∫ t in (0 : ℝ)..1, t ^ (α - 1)) = 1 / α := by
    rw [integral_rpow (Or.inl (by linarith : -1 < α - 1)), sub_add_cancel,
      Real.one_rpow, Real.zero_rpow (by linarith : α ≠ 0), sub_zero]
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, t ^ (α - 1) * M := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ _
      · exact ae_of_all _ fun t ht => by
          have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht'.1 _)]
          exact mul_le_mul_of_nonneg_left (hM _ (scale_closed ht' hz)) (Real.rpow_nonneg ht'.1 _)
      · exact ((Real.continuous_rpow_const hp).mul continuous_const).intervalIntegrable 0 1
    _ = _ := by rw [intervalIntegral.integral_mul_const, hw, one_div, mul_comm, div_eq_mul_inv]

theorem centerIntegral_sub {α r : ℝ} {f g : ℂ → ℂ} {z : ℂ}
    (hα : 1 < α) (hf : ContinuousOn f (closedBall 0 r))
    (hg : ContinuousOn g (closedBall 0 r)) (hz : z ∈ closedBall 0 r) :
    centerIntegral α (fun y => f y - g y) z = centerIntegral α f z - centerIntegral α g z := by
  simp only [centerIntegral, smul_sub]
  exact intervalIntegral.integral_sub (integrand_integrable (sub_nonneg.mpr hα.le) hf hz)
    (integrand_integrable (sub_nonneg.mpr hα.le) hg hz)

theorem centerIntegral_continuousOn {α r : ℝ} {f : ℂ → ℂ}
    (hα : 1 < α) (hf : ContinuousOn f (closedBall 0 r)) :
    ContinuousOn (centerIntegral α f) (closedBall 0 r) := by
  have hp : 0 ≤ α - 1 := sub_nonneg.mpr hα.le
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hf
  intro z hz
  apply intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => M)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    simpa only [uIoc_of_le zero_le_one] using (integrand_integrable hp hf hy).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact ae_of_all _ fun t ht => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le_one hp ht')).trans
        (hM _ (scale_closed ht' hy))
  · exact intervalIntegrable_const
  · exact ae_of_all _ fun t ht => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
      have hs : Continuous (fun y : ℂ => (t ^ 2 : ℝ) • y) := by
        simp only [Complex.real_smul]
        fun_prop
      have hw : ContinuousWithinAt (fun _ : ℂ => (t ^ (α - 1) : ℝ)) (closedBall 0 r) z :=
        continuousWithinAt_const
      exact hw.smul ((hf _ (scale_closed ht' hz)).comp
        hs.continuousWithinAt (fun _ hy => scale_closed ht' hy))

private theorem holomorphic_deriv_continuous {r : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 r)) : ContinuousOn (deriv f) (ball 0 r) := by
  have hc : ContDiffOn ℂ ∞ f (ball 0 r) := hf.contDiffOn isOpen_ball
  have hd : ContDiffOn ℂ ∞ (deriv f) (ball 0 r) := hc.deriv_of_isOpen isOpen_ball (by simp)
  exact hd.continuousOn

theorem centerIntegral_hasDerivAt {α r : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hα : 1 < α) (hf : DifferentiableOn ℂ f (ball 0 r)) (hz : z ∈ ball 0 r) :
    HasDerivAt (centerIntegral α f)
      (∫ t in (0 : ℝ)..1, (t ^ (α + 1) : ℝ) • deriv f ((t ^ 2 : ℝ) • z)) z := by
  have hz' : ‖z‖ < r := by simpa [mem_ball, dist_zero_right] using hz
  obtain ⟨R, hzR, hRr⟩ := exists_between hz'
  have hsmall : closedBall (0 : ℂ) R ⊆ ball 0 r := closedBall_subset_ball hRr
  have hzB : z ∈ ball (0 : ℂ) R := by simpa [mem_ball, dist_zero_right] using hzR
  have hzC := ball_subset_closedBall hzB
  have hfC := hf.continuousOn.mono hsmall
  have hf' := (holomorphic_deriv_continuous hf).mono hsmall
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hf'
  have hp : 0 ≤ α - 1 := sub_nonneg.mpr hα.le
  have hp' : 0 ≤ α + 1 := by linarith
  let s := ball (0 : ℂ) R
  have hs : s ∈ 𝓝 z := isOpen_ball.mem_nhds hzB
  have hU {t : ℝ} (ht : t ∈ Ι (0 : ℝ) 1) : t ∈ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one] at ht
    exact Ioc_subset_Icc_self ht
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => M) (s := s) hs ?_ (integrand_integrable hp hfC hzC)
    (by simpa only [uIoc_of_le zero_le_one] using
      (integrand_integrable hp' hf' hzC).aestronglyMeasurable)
    ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hs] with y hy
    simpa only [uIoc_of_le zero_le_one] using
      (integrand_integrable hp hfC (ball_subset_closedBall hy)).aestronglyMeasurable
  · exact ae_of_all _ fun t ht y hy => by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le_one hp' (hU ht))).trans
        (hM _ (scale_closed (hU ht) (ball_subset_closedBall hy)))
  · exact ae_of_all _ fun t ht y hy => by
      have hy' := scale_open (hU ht) (hsmall (ball_subset_closedBall hy))
      have hscale : HasDerivAt (fun x : ℂ => (t ^ 2 : ℝ) • x) ((t ^ 2 : ℝ) : ℂ) y := by
        simpa only [Complex.real_smul, id_eq, mul_one] using
          ((hasDerivAt_id y).const_mul ((t ^ 2 : ℝ) : ℂ))
      have hd := ((hf _ hy').differentiableAt (isOpen_ball.mem_nhds hy')).hasDerivAt
      apply ((hd.comp y hscale).const_smul (t ^ (α - 1) : ℝ)).congr_deriv
      have ht0 := (hU ht).1
      have htPow : t ^ (α + 1) = t ^ (α - 1) * t ^ 2 := by
        by_cases he : t = 0
        · simp [he, Real.zero_rpow (by linarith : α + 1 ≠ 0)]
        · rw [← Real.rpow_natCast, ← Real.rpow_add (lt_of_le_of_ne ht0 (Ne.symm he))]
          congr 1
          ring
      simp only [htPow, Complex.real_smul, Complex.ofReal_mul]
      ring

/-- The integral gives the regular solution of the linear equation, including
the trace at zero. -/
theorem centerIntegral_solves {α r : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hα : 1 < α) (hf : DifferentiableOn ℂ f (ball 0 r)) (hz : z ∈ ball 0 r) :
    2 * z * deriv (centerIntegral α f) z + (α : ℂ) * centerIntegral α f z = f z := by
  let F (t : ℝ) := (t ^ (α - 1) : ℝ) • f ((t ^ 2 : ℝ) • z)
  let D (t : ℝ) := (t ^ (α + 1) : ℝ) • deriv f ((t ^ 2 : ℝ) • z)
  have hz' : ‖z‖ < r := by simpa [mem_ball, dist_zero_right] using hz
  obtain ⟨R, hzR, hRr⟩ := exists_between hz'
  have hsmall : closedBall (0 : ℂ) R ⊆ ball 0 r := closedBall_subset_ball hRr
  have hzC : z ∈ closedBall (0 : ℂ) R := by
    simpa [mem_closedBall, dist_zero_right] using hzR.le
  have hfC := hf.continuousOn.mono hsmall
  have hf' := (holomorphic_deriv_continuous hf).mono hsmall
  have hFc : ContinuousOn (fun t : ℝ => (t ^ α : ℝ) • f ((t ^ 2 : ℝ) • z)) (Icc 0 1) :=
    integrand_continuous (by linarith) hfC hzC
  have hF : IntervalIntegrable F volume 0 1 := integrand_integrable (by linarith) hfC hzC
  have hD : IntervalIntegrable D volume 0 1 := integrand_integrable (by linarith) hf' hzC
  have hderiv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ => (u ^ α : ℝ) • f ((u ^ 2 : ℝ) • z))
        ((α : ℂ) * F t + (2 * z) * D t) t := by
    have hs : HasDerivAt (fun u : ℝ => (u ^ 2 : ℝ) • z) ((2 * t : ℝ) • z) t := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hasDerivAt_pow 2 t).smul_const z
    have hsz := scale_open (Ioo_subset_Icc_self ht) hz
    have hfd := ((hf _ hsz).differentiableAt (isOpen_ball.mem_nhds hsz)).hasDerivAt
    have hg := (hfd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hs
    apply ((Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.1.ne')).smul hg).congr_deriv
    change (t ^ α : ℝ) • (((2 * t : ℝ) • z) * deriv f ((t ^ 2 : ℝ) • z)) +
      (α * t ^ (α - 1) : ℝ) • f ((t ^ 2 : ℝ) • z) = _
    dsimp only [F, D]
    have hp : t ^ (α + 1) = t ^ α * t := by
      rw [Real.rpow_add ht.1, Real.rpow_one]
    simp only [Complex.real_smul, Complex.ofReal_mul, hp]
    push_cast
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hFc hderiv
    ((hF.const_mul _).add (hD.const_mul _))
  rw [intervalIntegral.integral_add (hF.const_mul _) (hD.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  rw [(centerIntegral_hasDerivAt hα hf hz).deriv]
  simpa only [F, D, centerIntegral, add_comm,
    one_pow, Real.one_rpow, one_smul, Real.zero_rpow (by linarith : α ≠ 0), zero_smul, sub_zero] using hi

/-- Restore a zero constant term after solving for the unknown divided by (z). -/
theorem centerIntegral_unfactor {α r : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hα : 1 < α) (hf : DifferentiableOn ℂ f (ball 0 r)) (hz : z ∈ ball 0 r) :
    2 * z * deriv (fun y => y * centerIntegral α f y) z +
      ((α : ℂ) - 2) * (z * centerIntegral α f z) = z * f z := by
  have hd := (centerIntegral_hasDerivAt hα hf hz).differentiableAt.hasDerivAt
  have hv := ((hasDerivAt_id z).fun_mul hd).deriv
  simp only [id_eq, one_mul] at hv
  rw [hv]
  linear_combination z * centerIntegral_solves hα hf hz

end

end RadialImplosion.Center
