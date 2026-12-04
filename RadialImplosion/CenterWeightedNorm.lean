import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

namespace RadialImplosion.Center

open Finset Finset.Nat

noncomputable section

def centerWeightedTerm (f : ℕ → ℂ) (n : ℕ) : ℝ := ‖f n‖ * (1 / 2 : ℝ) ^ n

def centerWeightedNorm (f : ℕ → ℂ) : ℝ := ∑' n, centerWeightedTerm f n

theorem centerWeighted_mul {f g : ℕ → ℂ}
    (hf : Summable (centerWeightedTerm f)) (hg : Summable (centerWeightedTerm g)) :
    let fg := fun n => ∑ kl ∈ antidiagonal n, f kl.1 * g kl.2
    Summable (centerWeightedTerm fg) ∧
      centerWeightedNorm fg ≤ centerWeightedNorm f * centerWeightedNorm g := by
  intro fg
  have hprod := Summable.mul_of_nonneg hf hg
    (fun n => show 0 ≤ centerWeightedTerm f n by unfold centerWeightedTerm; positivity)
    (fun n => show 0 ≤ centerWeightedTerm g n by unfold centerWeightedTerm; positivity)
  have hS := summable_sum_mul_antidiagonal_of_summable_mul hprod
  have hle (n : ℕ) : centerWeightedTerm fg n ≤
      ∑ kl ∈ antidiagonal n, centerWeightedTerm f kl.1 * centerWeightedTerm g kl.2 := by
    unfold centerWeightedTerm
    calc
      _ ≤ (∑ kl ∈ antidiagonal n, ‖f kl.1 * g kl.2‖) * (1 / 2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro kl hkl
        rw [← mem_antidiagonal.mp hkl, pow_add, norm_mul]
        ring
  have hfg := Summable.of_nonneg_of_le
    (fun n => show 0 ≤ centerWeightedTerm fg n by unfold centerWeightedTerm; positivity) hle hS
  refine ⟨hfg, ?_⟩
  simp only [centerWeightedNorm]
  rw [hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg hprod]
  exact hfg.tsum_le_tsum hle hS

/-- The inverse of the diagonal operator in Appendix A, acting on the
coefficients with zero constant term. -/
theorem centerWeighted_resolvent {decay : ℂ} (hDecay : 1.54 ≤ decay.re)
    {f : ℕ → ℂ} (h₀ : f 0 = 0) (hf : Summable (centerWeightedTerm f)) :
    let g := fun n : ℕ => f n / (2 * (n : ℂ) + decay)
    Summable (centerWeightedTerm g) ∧ centerWeightedNorm g ≤ centerWeightedNorm f / 3.54 := by
  intro g
  have hb (n : ℕ) : centerWeightedTerm g n ≤ (3.54 : ℝ)⁻¹ * centerWeightedTerm f n := by
    rcases n with _ | n
    · simp [g, centerWeightedTerm, h₀]
    · have hN : (1 : ℝ) ≤ (n + 1 : ℕ) := by
        push_cast
        linarith [show (0 : ℝ) ≤ n by positivity]
      have hRe : 3.54 ≤ (2 * ((n + 1 : ℕ) : ℂ) + decay).re := by
        simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
          show (2 : ℂ).re = 2 by norm_num, mul_zero, sub_zero]
        linarith
      have hD : (3.54 : ℝ) ≤ ‖2 * ((n + 1 : ℕ) : ℂ) + decay‖ :=
        hRe.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      have hdiv : ‖f (n + 1)‖ / ‖2 * ((n + 1 : ℕ) : ℂ) + decay‖ ≤ ‖f (n + 1)‖ / 3.54 :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hD
      simp only [g, centerWeightedTerm, norm_div]
      calc
        _ ≤ (‖f (n + 1)‖ / 3.54) * (1 / 2 : ℝ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = _ := by ring
  have hscaled := hf.mul_left ((3.54 : ℝ)⁻¹)
  have hg : Summable (centerWeightedTerm g) :=
    Summable.of_nonneg_of_le (fun n => by unfold centerWeightedTerm; positivity) hb hscaled
  refine ⟨hg, ?_⟩
  have hsum := Summable.tsum_le_tsum hb hg hscaled
  simpa [centerWeightedNorm, tsum_mul_left, div_eq_mul_inv, mul_comm] using hsum

end

end RadialImplosion.Center
