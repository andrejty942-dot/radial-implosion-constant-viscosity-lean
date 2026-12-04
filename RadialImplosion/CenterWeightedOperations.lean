import RadialImplosion.CenterWeightedAlgebra
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex

open PowerSeries

namespace RadialImplosion.Center

noncomputable section

private def centerSeriesConstants : ℂ →+* CenterSeries where
  toFun := centerSeriesConstant
  map_zero' := Subtype.ext (by simp [centerSeriesConstant])
  map_one' := Subtype.ext (by simp [centerSeriesConstant])
  map_add' x y := Subtype.ext (by simp [centerSeriesConstant])
  map_mul' x y := Subtype.ext (by simp [centerSeriesConstant])

instance : NormedAlgebra ℂ CenterSeries where
  toAlgebra := centerSeriesConstants.toAlgebra
  norm_smul_le z f := by
    change ‖centerSeriesConstant z * f‖ ≤ _
    exact (norm_mul_le _ _).trans (by rw [centerSeriesConstant_norm])

@[simp]
theorem centerSeries_algebraMap (z : ℂ) :
    algebraMap ℂ CenterSeries z = centerSeriesConstant z := rfl

instance : NormOneClass CenterSeries :=
  ⟨by
    change ‖centerSeriesConstant 1‖ = 1
    rw [centerSeriesConstant_norm, norm_one]⟩

theorem centerSeries_coeff_bound (f : CenterSeries) (n : ℕ) :
    ‖coeff n (f : PowerSeries ℂ)‖ ≤ (2 : ℝ) ^ n * ‖f‖ := by
  have h := f.2.le_tsum n (fun m _ => by unfold centerWeightedTerm; positivity)
  change centerWeightedTerm (fun m => coeff m (f : PowerSeries ℂ)) n ≤
    centerWeightedNorm (fun m => coeff m (f : PowerSeries ℂ)) at h
  rw [← centerSeries_norm] at h
  simp only [centerWeightedTerm, one_div, inv_pow, ← div_eq_mul_inv] at h
  rw [mul_comm ((2 : ℝ) ^ n)]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp h

/-- Coefficient extraction is continuous for the weighted norm. -/
def centerSeriesCoeff (n : ℕ) : CenterSeries →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => coeff n (f : PowerSeries ℂ)
      map_add' := by simp
      map_smul' := by
        intro z f
        change coeff n (C z * (f : PowerSeries ℂ)) = _
        simp [PowerSeries.coeff_C_mul, smul_eq_mul] }
    ((2 : ℝ) ^ n) (fun f => centerSeries_coeff_bound f n)

@[simp] theorem centerSeriesCoeff_apply (n : ℕ) (f : CenterSeries) :
    centerSeriesCoeff n f = coeff n (f : PowerSeries ℂ) := rfl

/-- A coefficient multiplier with a uniform bound acts on the complete
weighted coefficient space. -/
def centerSeriesDiagonal (a : ℕ → ℂ) {M : ℝ} (ha : ∀ n, ‖a n‖ ≤ M)
    (f : CenterSeries) : CenterSeries :=
  ⟨PowerSeries.mk (fun n => a n * coeff n (f : PowerSeries ℂ)), by
    change Summable (centerWeightedTerm (fun n => coeff n (PowerSeries.mk _)))
    apply (f.2.mul_left M).of_nonneg_of_le (fun n => by unfold centerWeightedTerm; positivity)
    intro n
    simp only [centerWeightedTerm, PowerSeries.coeff_mk, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha n) (by positivity)⟩

@[simp] theorem centerSeriesDiagonal_coeff (a : ℕ → ℂ) {M : ℝ} (ha : ∀ n, ‖a n‖ ≤ M)
    (f : CenterSeries) (n : ℕ) :
    coeff n (centerSeriesDiagonal a ha f : PowerSeries ℂ) = a n * coeff n (f : PowerSeries ℂ) := by
  simp [centerSeriesDiagonal]

theorem centerSeriesDiagonal_norm (a : ℕ → ℂ) {M : ℝ} (ha : ∀ n, ‖a n‖ ≤ M)
    (f : CenterSeries) : ‖centerSeriesDiagonal a ha f‖ ≤ M * ‖f‖ := by
  rw [centerSeries_norm (centerSeriesDiagonal a ha f), centerSeries_norm f, centerWeightedNorm,
    centerWeightedNorm, ← tsum_mul_left]
  apply (centerSeriesDiagonal a ha f).2.tsum_le_tsum _ (f.2.mul_left M)
  intro n
  simp only [centerWeightedTerm, centerSeriesDiagonal_coeff, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha n) (by positivity)

theorem centerSeriesDiagonal_sub (a : ℕ → ℂ) {M : ℝ} (ha : ∀ n, ‖a n‖ ≤ M)
    (f g : CenterSeries) :
    centerSeriesDiagonal a ha f - centerSeriesDiagonal a ha g =
      centerSeriesDiagonal a ha (f - g) := by
  apply Subtype.ext
  ext n
  simp [mul_sub]

/-- Norm of the geometric inverse of the perturbation of the unit. -/
theorem centerSeries_inverse_one_sub_norm {f : CenterSeries} {r : ℝ}
    (hf : ‖f‖ ≤ r) (hr : r < 1) : ‖Ring.inverse (1 - f)‖ ≤ (1 - r)⁻¹ := by
  have hsmall := hf.trans_lt hr
  have hr₀ := (norm_nonneg f).trans hf
  have hg := summable_geometric_of_lt_one hr₀ hr
  rw [NormedRing.inverse_one_sub _ hsmall]
  change ‖∑' n : ℕ, f ^ n‖ ≤ _
  calc
    _ ≤ ∑' n : ℕ, ‖f ^ n‖ := norm_tsum_le_tsum_norm (summable_norm_geometric_of_norm_lt_one hsmall)
    _ ≤ ∑' n : ℕ, r ^ n := (summable_norm_geometric_of_norm_lt_one hsmall).tsum_le_tsum
      (fun n => (norm_pow_le f n).trans (pow_le_pow_left₀ (norm_nonneg _) hf _)) hg
    _ = _ := tsum_geometric_of_lt_one hr₀ hr

private theorem exp_term_le_geometric {f : CenterSeries} {r : ℝ} (hf : ‖f‖ ≤ r) (n : ℕ) :
    ‖(n.factorial : ℂ)⁻¹ • f ^ n‖ ≤ r ^ n := by
  have hn : ‖(n.factorial : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n))
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans
    (by simpa only [one_mul] using
      (norm_pow_le f n).trans (pow_le_pow_left₀ (norm_nonneg _) hf n))

theorem centerSeries_exp_norm {f : CenterSeries} {r : ℝ}
    (hf : ‖f‖ ≤ r) (hr : r < 1) : ‖NormedSpace.exp f‖ ≤ (1 - r)⁻¹ := by
  have hr₀ := (norm_nonneg f).trans hf
  have hs := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) f
  rw [NormedSpace.exp_eq_tsum ℂ]
  calc
    _ ≤ ∑' n : ℕ, ‖(n.factorial : ℂ)⁻¹ • f ^ n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, r ^ n := hs.tsum_le_tsum (exp_term_le_geometric hf)
      (summable_geometric_of_lt_one hr₀ hr)
    _ = _ := tsum_geometric_of_lt_one hr₀ hr

theorem centerSeries_exp_sub_le {f g : CenterSeries} {r : ℝ}
    (hf : ‖f‖ ≤ r) (hg : ‖g‖ ≤ r) (hr : r < 1) :
    ‖NormedSpace.exp f - NormedSpace.exp g‖ ≤ (1 - r)⁻¹ * ‖f - g‖ := by
  let B := Metric.closedBall (0 : CenterSeries) r
  have hB : Convex ℝ B := convex_closedBall _ _
  have hf' : f ∈ B := by simpa only [B, Metric.mem_closedBall, dist_zero_right] using hf
  have hg' : g ∈ B := by simpa only [B, Metric.mem_closedBall, dist_zero_right] using hg
  refine hB.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := NormedSpace.exp) (f' := fun z => NormedSpace.exp z • (1 : CenterSeries →L[ℝ] CenterSeries))
    (fun z _ => (hasFDerivAt_exp (𝕂 := ℝ) (x := z)).hasFDerivWithinAt) ?_ hg' hf'
  intro z hz
  have hzr : ‖z‖ ≤ r := by simpa only [B, Metric.mem_closedBall, dist_zero_right] using hz
  exact (ContinuousLinearMap.opNorm_smul_le _ _).trans (by
    simpa only [norm_one, mul_one] using centerSeries_exp_norm hzr hr)

theorem centerSeries_exp_sub_one_le {f : CenterSeries} {r : ℝ} (hf : ‖f‖ ≤ r) (hr : r < 1) :
    ‖NormedSpace.exp f - 1‖ ≤ r / (1 - r) := by
  have hr₀ := (norm_nonneg f).trans hf
  have h := centerSeries_exp_sub_le hf (show ‖(0 : CenterSeries)‖ ≤ r by simpa using hr₀) hr
  rw [NormedSpace.exp_zero, sub_zero] at h
  exact h.trans (by
    rw [div_eq_mul_inv, mul_comm r]
    exact mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr (sub_nonneg.mpr hr.le)))

def centerSeriesInverse (κ : ℂ) (v : CenterSeries) : CenterSeries :=
  centerSeriesConstant κ⁻¹ * Ring.inverse (1 - -(centerSeriesConstant κ⁻¹ * v))

theorem centerSeriesInverse_bounds {κ : ℂ} {v : CenterSeries}
    (hκ : 0.597 ≤ ‖κ‖) (hv : ‖v‖ ≤ 0.008) :
    (centerSeriesConstant κ + v) * centerSeriesInverse κ v = 1 ∧
      ‖centerSeriesInverse κ v‖ ≤ 1.7 := by
  have hpos : 0 < ‖κ‖ := lt_of_lt_of_le (by norm_num) hκ
  have hκ₀ : κ ≠ 0 := norm_pos_iff.mp hpos
  let Q := centerSeriesConstant κ
  let P := centerSeriesConstant κ⁻¹
  let z := -(P * v)
  have hP : ‖P‖ ≤ (0.597 : ℝ)⁻¹ := by
    rw [show ‖P‖ = ‖κ⁻¹‖ from centerSeriesConstant_norm _, norm_inv]
    exact inv_anti₀ (by norm_num) hκ
  have hz : ‖z‖ ≤ (0.597 : ℝ)⁻¹ * 0.008 := by
    rw [show z = -(P * v) from rfl, norm_neg]
    exact (norm_mul_le _ _).trans (mul_le_mul hP hv (norm_nonneg _) (by norm_num))
  have hz₁ := hz.trans_lt (by norm_num : (0.597 : ℝ)⁻¹ * 0.008 < 1)
  have hQP : Q * P = 1 := Subtype.ext (by
    change C κ * C κ⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ hκ₀, map_one])
  constructor
  · change (Q + v) * (P * Ring.inverse (1 - z)) = 1
    rw [← mul_assoc, add_mul, hQP, mul_comm v P]
    rw [show 1 + P * v = 1 - z from by simp [z]]
    exact Ring.mul_inverse_cancel _ (by simpa only [Units.val_oneSub] using (Units.oneSub z hz₁).isUnit)
  · change ‖P * Ring.inverse (1 - z)‖ ≤ 1.7
    refine (norm_mul_le _ _).trans ((mul_le_mul hP
      (centerSeries_inverse_one_sub_norm hz (by norm_num)) (norm_nonneg _) (by norm_num)).trans ?_)
    norm_num

theorem centerSeriesInverse_sub {κ : ℂ} {v w : CenterSeries}
    (hκ : 0.597 ≤ ‖κ‖) (hv : ‖v‖ ≤ 0.008) (hw : ‖w‖ ≤ 0.008) :
    ‖centerSeriesInverse κ v - centerSeriesInverse κ w‖ ≤ 1.7 ^ 2 * ‖v - w‖ := by
  obtain ⟨ha, hna⟩ := centerSeriesInverse_bounds hκ hv
  obtain ⟨hb, hnb⟩ := centerSeriesInverse_bounds hκ hw
  let a := centerSeriesInverse κ v
  let b := centerSeriesInverse κ w
  have he : a - b = a * b * (w - v) := by
    calc
      _ = a * ((centerSeriesConstant κ + w) * b) - ((centerSeriesConstant κ + v) * a) * b := by
        rw [hb, ha, mul_one, one_mul]
      _ = _ := by ring
  change ‖a - b‖ ≤ _
  rw [he]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_sub_rev w v]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (norm_mul_le _ _).trans (by rw [pow_two]; exact mul_le_mul hna hnb (norm_nonneg _) (by norm_num))

end

end RadialImplosion.Center
