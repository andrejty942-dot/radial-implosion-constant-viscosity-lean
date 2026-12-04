module

public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic

@[expose] public section

open Set

namespace RadialImplosion

noncomputable section

/-- The exact normalized remainder identity on the integration variable
`u ∈ [0,1]` in Appendix C. It applies to each component of a short flow. -/
theorem short_flow_integral_remainder (y : ℝ → ℝ) (m : ℕ)
    (hy : ContDiffOn ℝ (m + 1 : ℕ) y (Icc 0 1)) :
    y 1 - taylorWithinEval y m (Icc 0 1) 0 1 =
      ((m : ℝ) + 1) * ∫ u in (0 : ℝ)..1, (1 - u) ^ m *
        (iteratedDerivWithin (m + 1) y (Icc 0 1) u / (m + 1).factorial) := by
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hy' : ContDiffOn ℝ (m + 1 : ℕ) y (uIcc 0 1) := by rwa [hu]
  have h := taylor_integral_remainder hy'
  rw [hu] at h
  rw [h, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [smul_eq_mul, Nat.factorial_succ]
  push_cast
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  field_simp

/-- The value remainder lies in any interval enclosing the normalized
derivative throughout the step. This uses the Lagrange form of the same
Taylor remainder. The derivative-of-flow bounds need additional estimates. -/
theorem short_flow_value_enclosure (y : ℝ → ℝ) (m : ℕ) (lower upper : ℝ)
    (hy : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) y (Icc 0 1))
    (hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
      iteratedDeriv (m + 1) y u / (m + 1).factorial ∈ Icc lower upper) :
    y 1 - taylorWithinEval y m (Icc 0 1) 0 1 ∈ Icc lower upper := by
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hy' : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) y (uIcc 0 1) := by rwa [hu]
  obtain ⟨u, hmem, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (show (0 : ℝ) ≠ 1 by norm_num) hy'
  have hmem' : u ∈ Ioo (0 : ℝ) 1 := by simpa [uIoo_of_le zero_le_one] using hmem
  rw [hu, sub_zero, one_pow, mul_one] at h
  rw [h]
  exact hderiv u hmem'

end

end RadialImplosion
