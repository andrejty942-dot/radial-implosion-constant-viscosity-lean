module

public import RadialImplosion.Scaling
import Mathlib.Tactic

@[expose] public section

open Set RadialImplosion

namespace ConstantViscosity

noncomputable section

def epsilonInterval : Set ℝ := Icc 0.53873080994 0.53873081013

theorem epsilon_pos_of_mem {e : ℝ} (he : e ∈ epsilonInterval) : 0 < e :=
  (by norm_num : (0 : ℝ) < 0.53873080994).trans_le he.1

theorem a_zero : a 0 = 3 / 5 := by norm_num [a, gamma]
theorem b_zero : b 0 = 4 / 5 := by norm_num [b, a_zero]
theorem beta_zero : beta 0 = 3 / 4 := by norm_num [beta, a_zero, b_zero]
theorem sigma_zero : sigma 0 = 1 / 4 := by norm_num [sigma, b_zero]
theorem centerSlope_zero : centerSlope 0 = -(1 / 5) := by
  norm_num [centerSlope, a_zero]

end

end ConstantViscosity
