import RadialImplosion.CenterWeightedOperations
import RadialImplosion.CenterFamilyIntegral
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Normed.Group.FunctionSeries

open PowerSeries Set MeasureTheory
open scoped NNReal ENNReal Interval

namespace RadialImplosion.Center

noncomputable section

def centerSeriesEval (f : CenterSeries) (z : ℂ) : ℂ :=
  ∑' n, coeff n (f : PowerSeries ℂ) * z ^ n

private theorem centerSeriesTerm_bound (f : CenterSeries) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (n : ℕ) :
    ‖coeff n (f : PowerSeries ℂ) * z ^ n‖ ≤
      centerWeightedTerm (fun k => coeff k (f : PowerSeries ℂ)) n := by
  rw [centerWeightedTerm, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)

theorem centerSeriesEval_summableNorm (f : CenterSeries) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    Summable fun n => ‖coeff n (f : PowerSeries ℂ) * z ^ n‖ :=
  f.2.of_nonneg_of_le (fun _ => norm_nonneg _) (centerSeriesTerm_bound f hz)

theorem centerSeriesEval_norm (f : CenterSeries) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖centerSeriesEval f z‖ ≤ ‖f‖ := by
  have h := centerSeriesEval_summableNorm f hz
  rw [centerSeriesEval, centerSeries_norm]
  exact (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum (centerSeriesTerm_bound f hz) f.2)

theorem centerSeriesEval_continuousOn (f : CenterSeries) :
    ContinuousOn (centerSeriesEval f) (Metric.closedBall 0 (1 / 2)) := by
  apply continuousOn_tsum (fun n => (continuous_const.mul (continuous_id.pow n)).continuousOn)
    (u := centerWeightedTerm (fun n => coeff n (f : PowerSeries ℂ))) f.2
  intro n z hz
  change ‖coeff n (f : PowerSeries ℂ) * z ^ n‖ ≤ _
  exact centerSeriesTerm_bound f (z := z)
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz) n

/-- Evaluate the weighted algebra as a convergent power series on the disk. -/
def centerSeriesEvalHom {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : CenterSeries →+* ℂ where
  toFun f := centerSeriesEval f z
  map_zero' := by simp [centerSeriesEval]
  map_one' := by
    rw [centerSeriesEval, tsum_eq_single 0]
    · simp
    · intro n hn
      simp [PowerSeries.coeff_one, hn]
  map_add' f g := by
    simp only [centerSeriesEval, Subring.coe_add, map_add, add_mul]
    exact (centerSeriesEval_summableNorm f hz).of_norm.tsum_add
      (centerSeriesEval_summableNorm g hz).of_norm
  map_mul' f g := by
    rw [centerSeriesEval, centerSeriesEval, centerSeriesEval, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (centerSeriesEval_summableNorm f hz) (centerSeriesEval_summableNorm g hz)]
    apply tsum_congr
    intro n
    rw [Subring.coe_mul, PowerSeries.coeff_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have h := Finset.mem_antidiagonal.mp hk
    have he : z ^ n = z ^ k.1 * z ^ k.2 := by rw [← pow_add, h]
    rw [he]
    ring

theorem centerSeriesEvalHom_continuous {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    Continuous (centerSeriesEvalHom hz) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm, ← map_sub, dist_eq_norm, NNReal.coe_one, one_mul]
  exact centerSeriesEval_norm (f - g) hz

@[simp] theorem centerSeriesEvalConstant (c z : ℂ) :
    centerSeriesEval (centerSeriesConstant c) z = c := by
  unfold centerSeriesEval
  rw [tsum_eq_single 0]
  · simp [centerSeriesConstant]
  · intro k hk
    simp [centerSeriesConstant, PowerSeries.coeff_C, hk]

@[simp] theorem centerSeriesEvalVariable (z : ℂ) :
    centerSeriesEval centerSeriesVariable z = z := by
  unfold centerSeriesEval
  rw [tsum_eq_single 1]
  · simp [centerSeriesVariable]
  · intro k hk
    simp [centerSeriesVariable, PowerSeries.coeff_X, hk]

theorem centerSeriesEval_hasPowerSeries (f : CenterSeries) :
    HasFPowerSeriesOnBall (centerSeriesEval f)
      (FormalMultilinearSeries.ofScalars ℂ (fun n => coeff n (f : PowerSeries ℂ))) 0
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n => coeff n (f : PowerSeries ℂ))
  have hs : Summable fun n => ‖p n‖ * (1 / 2 : ℝ) ^ n := by
    simp only [p, FormalMultilinearSeries.ofScalars_norm]
    exact f.2
  refine ⟨?_, by norm_num, ?_⟩
  · exact p.le_radius_of_summable (r := 1 / 2) (by simpa using hs)
  · intro z hz
    have hz' : ‖z‖ ≤ 1 / 2 := by
      have h : nndist z (0 : ℂ) < (1 / 2 : ℝ≥0) := edist_lt_coe.mp hz
      have hr : dist z (0 : ℂ) < (1 / 2 : ℝ) := by exact_mod_cast h
      simpa only [dist_zero_right] using hr.le
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add, centerSeriesEval]
      using (centerSeriesEval_summableNorm f hz').of_norm.hasSum

/-- The weighted norm gives the manuscript's geometric tail bound
directly, with no loss from summing a second geometric series. -/
theorem centerSeriesEval_remainder_le (f : CenterSeries) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (N : ℕ) :
    ‖centerSeriesEval f z - ∑ k ∈ Finset.range (N + 1), coeff k (f : PowerSeries ℂ) * z ^ k‖ ≤
      ‖f‖ * (2 * ‖z‖) ^ (N + 1) := by
  let a (n : ℕ) := coeff n (f : PowerSeries ℂ)
  let q := 2 * ‖z‖
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q ≤ 1 := by dsimp [q]; linarith
  let m := N + 1
  have h := centerSeriesEval_summableNorm f hz
  have hTail : Summable fun n => ‖a (n + m) * z ^ (n + m)‖ := (summable_nat_add_iff m).2 h
  have hcTail : Summable fun n => centerWeightedTerm a (n + m) := (summable_nat_add_iff m).2 f.2
  have hc : (∑' n, centerWeightedTerm a (n + m)) ≤ ‖f‖ := by
    rw [centerSeries_norm f, centerWeightedNorm, ← f.2.sum_add_tsum_nat_add m]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => by unfold centerWeightedTerm; positivity)
  change ‖(∑' k, a k * z ^ k) - ∑ k ∈ Finset.range m, a k * z ^ k‖ ≤ ‖f‖ * q ^ m
  rw [← h.of_norm.sum_add_tsum_nat_add m, add_sub_cancel_left]
  calc
    _ ≤ ∑' n, ‖a (n + m) * z ^ (n + m)‖ := norm_tsum_le_tsum_norm hTail
    _ ≤ ∑' n, centerWeightedTerm a (n + m) * q ^ m := by
      apply hTail.tsum_le_tsum _ (hcTail.mul_right _)
      intro n
      have he : ‖z‖ = (1 / 2 : ℝ) * q := by dsimp [q]; ring
      rw [norm_mul, norm_pow, he, mul_pow, ← mul_assoc, ← centerWeightedTerm, pow_add]
      have hnonneg : 0 ≤ centerWeightedTerm a (n + m) := by unfold centerWeightedTerm; positivity
      have hqn : q ^ n ≤ 1 := pow_le_one₀ hq hq₁
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hqn (pow_nonneg hq _)).trans (by simp)) hnonneg
    _ ≤ _ := by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right hc (pow_nonneg hq _)

private theorem centerSeries_shift_term (f : CenterSeries) (n : ℕ) :
    centerWeightedTerm (fun k => coeff (k + 1) (f : PowerSeries ℂ)) n =
      2 * centerWeightedTerm (fun k => coeff k (f : PowerSeries ℂ)) (n + 1) := by
  simp only [centerWeightedTerm, pow_succ]
  ring

/-- Division by the formal variable shifts the tail of the coefficient
sequence by one place. -/
def centerSeriesShift (f : CenterSeries) : CenterSeries :=
  ⟨PowerSeries.mk fun n => coeff (n + 1) (f : PowerSeries ℂ), by
    change Summable (centerWeightedTerm (fun n => coeff n (PowerSeries.mk _)))
    simp only [PowerSeries.coeff_mk]
    have ht := ((summable_nat_add_iff 1).2 f.2).mul_left 2
    exact ht.congr fun n => (centerSeries_shift_term f n).symm⟩

theorem centerSeriesShift_norm (f : CenterSeries) : ‖centerSeriesShift f‖ ≤ 2 * ‖f‖ := by
  rw [centerSeries_norm (centerSeriesShift f), centerSeries_norm f]
  unfold centerWeightedNorm
  simp only [centerSeriesShift, PowerSeries.coeff_mk, centerSeries_shift_term, tsum_mul_left]
  rw [← f.2.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by unfold centerWeightedTerm; positivity))
    (by norm_num)

theorem centerSeriesVariable_mul_shift (f : CenterSeries) (hf : coeff 0 (f : PowerSeries ℂ) = 0) :
    centerSeriesVariable * centerSeriesShift f = f := by
  apply Subtype.ext
  ext n
  cases n with
  | zero => simp [centerSeriesVariable, coeff_zero_eq_constantCoeff_apply, hf]
  | succ n => simp [centerSeriesVariable, centerSeriesShift, PowerSeries.coeff_succ_X_mul]

theorem centerSeriesShift_mul_variable (f : CenterSeries) :
    centerSeriesShift (centerSeriesVariable * f) = f := by
  apply Subtype.ext
  ext n
  simp [centerSeriesShift, centerSeriesVariable, PowerSeries.coeff_succ_X_mul]

private theorem complexIntegralMultiplier_bound {α : ℂ} (ha : 1 < α.re) (n : ℕ) :
    ‖(2 * (n : ℂ) + α)⁻¹‖ ≤ α.re⁻¹ := by
  have hre : α.re ≤ (2 * (n : ℂ) + α).re := by
    rw [Complex.add_re]
    exact le_add_of_nonneg_left (by norm_num [Complex.mul_re])
  rw [norm_inv]
  exact inv_anti₀ (by linarith) (hre.trans
    ((le_abs_self _).trans (Complex.abs_re_le_norm _)))

def centerSeriesIntegral (α : ℂ) (ha : 1 < α.re) (f : CenterSeries) : CenterSeries :=
  centerSeriesDiagonal (fun n => (2 * (n : ℂ) + α)⁻¹) (complexIntegralMultiplier_bound ha) f

private theorem centerSeriesIntegral_monomial {α z c : ℂ} (ha : 1 < α.re) (n : ℕ) :
    (∫ t in (0 : ℝ)..1, (t : ℂ) ^ (α - 1) * (c * ((t ^ 2 : ℝ) • z) ^ n)) =
      (2 * (n : ℂ) + α)⁻¹ * (c * z ^ n) := by
  let β := α + (2 * n : ℕ) - 1
  have hβ : -1 < β.re := by
    simp only [β, Complex.sub_re, Complex.one_re, Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) (2 * n)]
  have he : β + 1 = 2 * (n : ℂ) + α := by dsimp [β]; push_cast; ring
  have hβ₀ : β + 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at h'
    linarith
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hg : (fun t : ℝ => (t : ℂ) ^ (α - 1) * (c * ((t ^ 2 : ℝ) • z) ^ n)) =ᵐ[
      volume.restrict (Ioc (0 : ℝ) 1)] fun t => (t : ℂ) ^ β * (c * z ^ n) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht₀ : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    have hpow : (((t ^ 2 : ℝ) • z) ^ n : ℂ) = (t : ℂ) ^ (2 * n : ℕ) * z ^ n := by
      rw [Complex.real_smul, Complex.ofReal_pow, mul_pow, ← pow_mul]
    rw [hpow, ← Complex.cpow_natCast]
    have hβ' : β = α - 1 + ↑(2 * n : ℕ) := by dsimp [β]; ring
    rw [hβ', Complex.cpow_add _ _ ht₀]
    ring
  rw [integral_congr_ae hg, integral_mul_const, ← intervalIntegral.integral_of_le zero_le_one,
    integral_cpow (Or.inl hβ)]
  have hx : (2 * (n : ℂ) + α) ≠ 0 := he ▸ hβ₀
  simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.one_cpow, he, Complex.zero_cpow hx,
    sub_zero, one_div]

/-- The integral inverse divides each coefficient by its diagonal
factor. The exchange of integral and sum uses the weighted norm. -/
theorem centerSeriesEval_integral {α z : ℂ} (ha : 1 < α.re) (hz : ‖z‖ ≤ 1 / 2) (f : CenterSeries) :
    complexCenterIntegral α (centerSeriesEval f) z =
      centerSeriesEval (centerSeriesIntegral α ha f) z := by
  let I := Ioc (0 : ℝ) 1
  let μ := volume.restrict I
  let a (n : ℕ) := coeff n (f : PowerSeries ℂ)
  let g (n : ℕ) (t : ℝ) := (t : ℂ) ^ (α - 1) * (a n * ((t ^ 2 : ℝ) • z) ^ n)
  have hp : 0 < (α - 1).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hInt (n : ℕ) : Integrable (g n) μ := by
    have hC : Continuous (g n) := (Complex.continuous_ofReal_cpow_const hp).mul
      (continuous_const.mul (((continuous_id.pow 2).smul continuous_const).pow n))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hC.intervalIntegrable 0 1)
  have hg (n : ℕ) (t : ℝ) (ht : t ∈ I) : ‖g n t‖ ≤ centerWeightedTerm a n := by
    have hs : ‖(t ^ 2 : ℝ) • z‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [ht.1, ht.2])).trans hz
    have hw : ‖(t : ℂ) ^ (α - 1)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
      simpa only [Real.one_rpow] using Real.rpow_le_rpow ht.1.le ht.2 hp.le
    dsimp only [g]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (centerSeriesTerm_bound f hs n)
  have hsum : Summable fun n => ∫ t, ‖g n t‖ ∂μ := by
    apply f.2.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
    intro n
    have hn : ∫ t, ‖g n t‖ ∂μ ≤ ∫ _, centerWeightedTerm a n ∂μ := by
      have : IsProbabilityMeasure μ := ⟨by simp [μ, I, Real.volume_Ioc]⟩
      apply integral_mono_ae (hInt n).norm (integrable_const _)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      exact hg n t ht
    simpa [integral_const, μ, I, Real.volume_Ioc] using hn
  rw [complexCenterIntegral, intervalIntegral.integral_of_le zero_le_one]
  change (∫ t, _ ∂μ) = _
  rw [show (fun t : ℝ => (t : ℂ) ^ (α - 1) * centerSeriesEval f ((t ^ 2 : ℝ) • z)) =
    (fun t => ∑' n, g n t) from funext (fun t => by rw [centerSeriesEval, tsum_mul_left])]
  rw [← integral_tsum_of_summable_integral_norm hInt hsum]
  unfold centerSeriesEval
  apply tsum_congr
  intro n
  rw [← intervalIntegral.integral_of_le zero_le_one, centerSeriesIntegral_monomial ha,
    centerSeriesIntegral, centerSeriesDiagonal_coeff]
  ring

end

end RadialImplosion.Center
