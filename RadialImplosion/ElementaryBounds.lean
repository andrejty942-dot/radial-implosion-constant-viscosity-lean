module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

@[expose] public section

open Finset Set

namespace RadialImplosion

noncomputable section

def expTaylor (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, x ^ i / i.factorial

/-- The enclosure used by the degree-16 exponential routine, before the
six squarings. The polynomial contains terms of degrees 0 through 16. -/
theorem exp_degree16_error {x : ℝ} (hx : |x| ≤ 1 / 4) :
    |Real.exp x - expTaylor x 17| ≤ 2 * (1 / 4 : ℝ) ^ 17 / (17 : ℕ).factorial := by
  have h₁ : |x| ≤ 1 := by linarith
  have h₂ := Real.exp_bound h₁ (n := 17) (by decide)
  have h₃ := pow_le_pow_left₀ (abs_nonneg x) hx 17
  unfold expTaylor
  refine h₂.trans ?_
  calc
    |x| ^ 17 * (((17 : ℕ).succ : ℝ) / ((17 : ℕ).factorial * (17 : ℝ)))
        ≤ (1 / 4 : ℝ) ^ 17 * (((17 : ℕ).succ : ℝ) / ((17 : ℕ).factorial * (17 : ℝ))) :=
      mul_le_mul_of_nonneg_right h₃ (by norm_num)
    _ ≤ _ := by norm_num

theorem exp_reduce_by_64 (x : ℝ) : Real.exp x = Real.exp (x / 64) ^ (64 : ℕ) := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

def logTaylor (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, x ^ (2 * i + 1) / (2 * i + 1)

/-- The exact geometric upper bound of the log series used in the
checker. The factor `2*n+1` is kept in the denominator. -/
theorem log_series_remainder {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) (n : ℕ) :
    0 ≤ (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) - logTaylor x n ∧
    (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) - logTaylor x n ≤
      x ^ (2 * n + 1) / ((2 * n + 1) * (1 - x ^ 2)) := by
  let F := fun y : ℝ => 1 / 2 * Real.log ((1 + y) / (1 - y)) - logTaylor y n
  let P := fun y : ℝ => y ^ (2 * n + 1) / ((2 * n + 1) * (1 - x ^ 2))
  have hdx : 0 < 1 - x ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hx₁) (by linarith : 0 < 1 + x)]
  have hn : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hP (y : ℝ) : HasDerivAt P ((y ^ 2) ^ n / (1 - x ^ 2)) y := by
    have hd := (hasDerivAt_pow (2 * n + 1) y).div_const ((2 * (n : ℝ) + 1) * (1 - x ^ 2))
    convert hd using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      pow_mul]
    field_simp
  have hF (y : ℝ) (hy : y ∈ Icc 0 x) :
      HasDerivAt F ((y ^ 2) ^ n / (1 - y ^ 2)) y :=
    Real.hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range n
      (by linarith [hy.1]) (hy.2.trans_lt hx₁)
  have hdiff (y : ℝ) (hy : y ∈ Icc 0 x) :
      HasDerivAt (fun t => F t - P t)
        ((y ^ 2) ^ n / (1 - y ^ 2) - (y ^ 2) ^ n / (1 - x ^ 2)) y :=
    (hF y hy).sub (hP y)
  have hanti : AntitoneOn (fun y => F y - P y) (Icc 0 x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
    · exact fun y hy => (hdiff y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hdiff y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' := interior_subset hy
      rw [(hdiff y hy').deriv]
      apply sub_nonpos.mpr
      exact div_le_div_of_nonneg_left (by positivity) hdx
        (sub_le_sub_left (pow_le_pow_left₀ hy'.1 hy'.2 2) 1)
  have hz : F 0 - P 0 = 0 := by
    simp [F, P, logTaylor]
  have hmax : F x - P x ≤ F 0 - P 0 := hanti ⟨le_rfl, hx₀⟩ ⟨hx₀, le_rfl⟩ hx₀
  refine ⟨sub_nonneg.mpr (Real.sum_range_le_log_div hx₀ hx₁ n), ?_⟩
  rw [hz] at hmax
  exact sub_nonpos.mp hmax

def matchS : ℝ := 467 / 5000
def logArgument : ℝ := (1 - matchS) / (1 + matchS)

/-- The input `log(s_m)` to the matching flow in §3 and Appendix C. -/
theorem match_log_enclosure :
    (-2 * logTaylor logArgument 160 -
      2 * logArgument ^ 321 / (321 * (1 - logArgument ^ 2))) ≤ Real.log matchS ∧
      Real.log matchS ≤ -2 * logTaylor logArgument 160 := by
  have h := log_series_remainder
    (show 0 ≤ logArgument by norm_num [logArgument, matchS])
    (show logArgument < 1 by norm_num [logArgument, matchS]) 160
  have hi : (1 + logArgument) / (1 - logArgument) = matchS⁻¹ := by
    norm_num [logArgument, matchS]
  rw [hi, Real.log_inv] at h
  norm_num only [Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat] at h
  rcases h with ⟨hlo, hhi⟩
  constructor
  · rw [mul_div_assoc]
    linarith
  · linarith

end

end RadialImplosion
