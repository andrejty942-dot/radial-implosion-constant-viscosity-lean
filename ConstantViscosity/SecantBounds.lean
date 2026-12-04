import Mathlib.Analysis.Calculus.Taylor

open Set

namespace ConstantViscosity

/-- The first-order error along a parameter line, expressed using the
unscaled second derivative. -/
theorem parameter_line_quadratic_bound {f : ℝ → ℝ} {a M : ℝ} (ha : 0 < a)
    (hf : ContDiff ℝ 2 f) (h₂ : ∀ s ∈ Icc (-a) a, |iteratedDeriv 2 f s| ≤ M)
    {x : ℝ} (hx : x ∈ Icc (-a) a) :
    |f x - (f 0 + deriv f 0 * x)| ≤ M * x ^ 2 / 2 := by
  by_cases hz : x = 0
  · simp [hz]
  have hsub : uIcc (0 : ℝ) x ⊆ Icc (-a) a := by
    intro r hr
    exact ⟨(le_min (by linarith) hx.1).trans hr.1, hr.2.trans (max_le ha.le hx.2)⟩
  have hdiff : ContDiffOn ℝ (1 + 1) f (uIcc 0 x) := hf.contDiffOn
  obtain ⟨s, hs, hEq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) (Ne.symm hz) hdiff
  have hT : taylorWithinEval f 1 (uIcc 0 x) 0 x = f 0 + deriv f 0 * x := by
    change taylorWithinEval f (0 + 1) (uIcc 0 x) 0 x = _
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm hz))
      (hf.contDiffAt.of_le (by norm_num)) (left_mem_uIcc), iteratedDeriv_one]
    simp only [Nat.zero_add, sub_zero, pow_one, smul_eq_mul]
    ring
  rw [hT] at hEq
  rw [hEq, abs_div, abs_mul, sub_zero, abs_of_nonneg (sq_nonneg x)]
  norm_num
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h₂ s (hsub (Ioo_subset_Icc_self hs))) (sq_nonneg x))
    (by norm_num)

/-- The centered secant estimate used in the far-field affine start calculation. -/
theorem symmetric_secant_error {f : ℝ → ℝ} {a M : ℝ} (ha : 0 < a)
    (hf : ContDiff ℝ 2 f) (h₂ : ∀ s ∈ Icc (-a) a, |iteratedDeriv 2 f s| ≤ M) :
    |(f a - f (-a)) / (2 * a) - deriv f 0| ≤ M * a / 2 := by
  let R (x : ℝ) := f x - (f 0 + deriv f 0 * x)
  have hp : |R a| ≤ M * a ^ 2 / 2 :=
    parameter_line_quadratic_bound ha hf h₂ ⟨by linarith, le_rfl⟩
  have hm : |R (-a)| ≤ M * a ^ 2 / 2 := by
    simpa [R] using parameter_line_quadratic_bound ha hf h₂
      (x := -a) ⟨le_rfl, by linarith⟩
  have he : (f a - f (-a)) / (2 * a) - deriv f 0 = (R a - R (-a)) / (2 * a) := by
    dsimp [R]
    field_simp [ha.ne']
    ring
  rw [he, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * a)]
  calc
    _ ≤ (M * a ^ 2 / 2 + M * a ^ 2 / 2) / (2 * a) :=
      div_le_div_of_nonneg_right ((abs_sub_le (R a) 0 (R (-a))).trans
        (by simpa only [sub_zero, zero_sub, abs_neg] using add_le_add hp hm)) (by positivity)
    _ = _ := by field_simp [ha.ne']; ring

end ConstantViscosity
