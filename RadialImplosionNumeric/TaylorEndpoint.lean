import RadialImplosion.TaylorCoefficients
import LeanCert.Core.IntervalRat.Basic

open LeanCert.Core Finset Set
open scoped ContDiff

namespace RadialImplosion.Numeric

/-- Sum coefficient enclosures with exact rational interval addition. -/
def sumBoxes (B : ℕ → IntervalRat) : ℕ → IntervalRat
  | 0 => IntervalRat.singleton 0
  | n + 1 => (sumBoxes B n).add (B n)

theorem mem_sumBoxes (B : ℕ → IntervalRat) (c : ℕ → ℝ) (n : ℕ)
    (h : ∀ j < n, c j ∈ B j) : (∑ j ∈ range n, c j) ∈ sumBoxes B n := by
  induction n with
  | zero => simpa [sumBoxes] using IntervalRat.mem_singleton 0
  | succ n ih =>
    rw [sum_range_succ]
    exact IntervalRat.mem_add (ih fun j hj => h j (hj.trans n.lt_succ_self))
      (h n n.lt_succ_self)

theorem taylorWithinEval_at_zero (f : ℝ → ℝ) (S : Set ℝ) (n : ℕ) (x : ℝ) :
    taylorWithinEval f n S 0 x = ∑ j ∈ range (n + 1), timeCoefficient S 0 f j * x ^ j := by
  induction n with
  | zero => simp
  | succ n hn =>
    rw [taylorWithinEval_succ, hn]
    conv_rhs => rw [sum_range_succ]
    simp only [sub_zero, smul_eq_mul, timeCoefficient, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, div_eq_mul_inv]
    ring

theorem taylorAtOne_eq_sum (y : ℝ → ℝ) (S : Set ℝ) (n : ℕ) :
    taylorWithinEval y n S 0 1 =
      ∑ j ∈ range (n + 1), timeCoefficient S 0 y j := by
  simp [taylorWithinEval_at_zero]

/-- Convert a bound on the next normalized derivative into a residual
bound after exact cancellation of the preceding Taylor coefficients. -/
theorem residual_le_of_vanishing_jet {f : ℝ → ℝ} {h M : ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) f (Icc 0 h))
    (hzero : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) f 0)
    (hbase : ∀ j ≤ n, iteratedDeriv j f 0 = 0)
    (hhigh : ∀ y ∈ Ioo 0 h, |iteratedDeriv (n + 1) f y / (n + 1).factorial| ≤ M)
    {x : ℝ} (hx : x ∈ Icc 0 h) : |f x| ≤ M * x ^ (n + 1) := by
  rcases eq_or_lt_of_le hx.1 with h0 | hpos
  · subst x
    simpa using hbase 0 (Nat.zero_le n)
  have hh : uIcc (0 : ℝ) x = Icc 0 x := uIcc_of_le hpos.le
  have hf' : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) f (uIcc 0 x) := by
    rw [hh]
    exact hf.mono (Icc_subset_Icc_right hx.2)
  obtain ⟨y, hy, hr⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hpos.ne hf'
  have hy' : y ∈ Ioo 0 h := by
    rw [uIoo_of_le hpos.le] at hy
    exact ⟨hy.1, hy.2.trans_le hx.2⟩
  have hpoly : taylorWithinEval f n (uIcc 0 x) 0 x = 0 := by
    rw [taylorWithinEval_at_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hx0 : (0 : ℝ) ∈ uIcc 0 x := by rw [hh]; exact ⟨le_rfl, hpos.le⟩
    have hs := uniqueDiffOn_uIcc hpos.ne
    have hd : ContDiffAt ℝ (j : WithTop ℕ∞) f 0 := hzero.of_le (by exact_mod_cast hj'.trans n.le_succ)
    rw [timeCoefficient, iteratedDerivWithin_eq_iteratedDeriv hs hd hx0, hbase j hj', zero_div, zero_mul]
  rw [hpoly, sub_zero, sub_zero] at hr
  have he : f x = (iteratedDeriv (n + 1) f y / (n + 1).factorial) * x ^ (n + 1) := hr.trans (by ring)
  rw [he, abs_mul, abs_of_nonneg (pow_nonneg hx.1 _)]
  exact mul_le_mul_of_nonneg_right (hhigh y hy') (pow_nonneg hx.1 _)

/-- Interval enclosure of the Taylor remainder at the end of a unit step. -/
theorem taylorRemainder_mem {y : ℝ → ℝ} (n : ℕ)
    (R : IntervalRat) (hy : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) y (Icc 0 1))
    (hR : ∀ u ∈ Ioo (0 : ℝ) 1, timeCoefficient (Icc 0 1) u y (n + 1) ∈ R) :
    y 1 - taylorWithinEval y n (Icc 0 1) 0 1 ∈ R := by
  have hS := uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num)
  apply (IntervalRat.mem_iff_mem_Icc _ _).2
  apply short_flow_value_enclosure y n _ _ hy
  intro u hu
  have hd : ContDiffAt ℝ (↑(n + 1) : WithTop ℕ∞) y u := by
    simpa only [Nat.cast_add, Nat.cast_one] using hy.contDiffAt (Icc_mem_nhds_iff.mpr hu)
  have heq := iteratedDerivWithin_eq_iteratedDeriv hS hd (Ioo_subset_Icc_self hu)
  rw [← heq]
  exact (IntervalRat.mem_iff_mem_Icc _ _).1 (hR u hu)

/-- Endpoint enclosure certified from the Taylor coefficients at the
initial node and an enclosure of the normalized remainder derivative on
the tube. -/
theorem taylorEndpoint_mem {y : ℝ → ℝ} (n : ℕ) (B : ℕ → IntervalRat)
    (R : IntervalRat) (hy : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) y (Icc 0 1))
    (hB : ∀ j ≤ n, timeCoefficient (Icc 0 1) 0 y j ∈ B j)
    (hR : ∀ u ∈ Ioo (0 : ℝ) 1, timeCoefficient (Icc 0 1) u y (n + 1) ∈ R) :
    y 1 ∈ (sumBoxes B (n + 1)).add R := by
  have hrem := taylorRemainder_mem n R hy hR
  have hpoly : taylorWithinEval y n (Icc 0 1) 0 1 ∈ sumBoxes B (n + 1) := by
    rw [taylorAtOne_eq_sum]
    exact mem_sumBoxes B _ _ (fun j hj => hB j (Nat.le_of_lt_succ hj))
  have h := IntervalRat.mem_add hpoly hrem
  have hsum : taylorWithinEval y n (Icc 0 1) 0 1 +
      (y 1 - taylorWithinEval y n (Icc 0 1) 0 1) = y 1 := by ring
  rwa [hsum] at h

end RadialImplosion.Numeric
