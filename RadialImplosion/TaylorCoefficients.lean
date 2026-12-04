module

public import RadialImplosion.ShortFlow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

@[expose] public section

open Set Finset
open scoped ContDiff

namespace RadialImplosion

noncomputable section

/-- The coefficients propagated by the short-flow Taylor recurrence.
Within derivatives let us use the same definition at a mesh endpoint. -/
def timeCoefficient (S : Set ℝ) (x : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  iteratedDerivWithin n f S x / n.factorial

@[simp]
theorem timeCoefficient_zero {S : Set ℝ} {x : ℝ} {f : ℝ → ℝ} :
    timeCoefficient S x f 0 = f x := by
  simp [timeCoefficient]

theorem timeCoefficient_const_succ {S : Set ℝ} {x c : ℝ} {n : ℕ} :
    timeCoefficient S x (fun _ => c) (n + 1) = 0 := by
  simp [timeCoefficient, iteratedDerivWithin_const]

theorem timeCoefficient_congr {S : Set ℝ} {x : ℝ} {f g : ℝ → ℝ} (n : ℕ)
    (h : EqOn f g S) (hx : x ∈ S) :
    timeCoefficient S x f n = timeCoefficient S x g n := by
  unfold timeCoefficient
  rw [iteratedDerivWithin_congr h hx]

theorem timeCoefficient_add {S : Set ℝ} {x : ℝ} {f g : ℝ → ℝ} {n : ℕ}
    (hs : UniqueDiffOn ℝ S) (hx : x ∈ S)
    (hf : ContDiffWithinAt ℝ n f S x) (hg : ContDiffWithinAt ℝ n g S x) :
    timeCoefficient S x (f + g) n =
      timeCoefficient S x f n + timeCoefficient S x g n := by
  unfold timeCoefficient
  rw [iteratedDerivWithin_add hx hs hf hg, add_div]

theorem timeCoefficient_neg {S : Set ℝ} {x : ℝ} {f : ℝ → ℝ} {n : ℕ} :
    timeCoefficient S x (-f) n = -timeCoefficient S x f n := by
  simp [timeCoefficient, iteratedDerivWithin_neg, neg_div]

theorem timeCoefficient_const_mul {S : Set ℝ} {x c : ℝ} {f : ℝ → ℝ} {n : ℕ} :
    timeCoefficient S x (fun u => c * f u) n = c * timeCoefficient S x f n := by
  unfold timeCoefficient
  rw [iteratedDerivWithin_const_mul_field, mul_div_assoc]

/-- The normalized Leibniz rule is the convolution used by the checker. -/
theorem timeCoefficient_mul {S : Set ℝ} {x : ℝ} {f g : ℝ → ℝ} {n : ℕ}
    (hs : UniqueDiffOn ℝ S) (hx : x ∈ S)
    (hf : ContDiffWithinAt ℝ n f S x) (hg : ContDiffWithinAt ℝ n g S x) :
    timeCoefficient S x (f * g) n =
      ∑ j ∈ range (n + 1), timeCoefficient S x f j * timeCoefficient S x g (n - j) := by
  unfold timeCoefficient
  rw [iteratedDerivWithin_mul hx hs hf hg, Finset.sum_div]
  apply sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [Nat.cast_choose ℝ hj']
  have hn (k : ℕ) : (k.factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos k).ne'
  field_simp

theorem timeCoefficient_deriv {S : Set ℝ} {x : ℝ} {f : ℝ → ℝ} (n : ℕ) :
    timeCoefficient S x (derivWithin f S) n =
      ((n : ℝ) + 1) * timeCoefficient S x f (n + 1) := by
  unfold timeCoefficient
  rw [iteratedDerivWithin_succ', Nat.factorial_succ]
  push_cast
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Inversion uses only the lower coefficients of the reciprocal. -/
theorem timeCoefficient_inv_succ {S : Set ℝ} {x : ℝ} {f : ℝ → ℝ} (n : ℕ)
    (hs : UniqueDiffOn ℝ S) (hx : x ∈ S)
    (hf : ContDiffOn ℝ ∞ f S) (hnz : ∀ y ∈ S, f y ≠ 0) :
    timeCoefficient S x f⁻¹ (n + 1) =
      -(f x)⁻¹ * ∑ j ∈ range (n + 1),
        timeCoefficient S x f (j + 1) * timeCoefficient S x f⁻¹ (n - j) := by
  have hg : ContDiffOn ℝ ∞ f⁻¹ S := hf.inv hnz
  have hone : EqOn (f * f⁻¹) (fun _ : ℝ => (1 : ℝ)) S := fun y hy =>
    mul_inv_cancel₀ (hnz y hy)
  have h0 : timeCoefficient S x (f * f⁻¹) (n + 1) = 0 :=
    (timeCoefficient_congr (n + 1) hone hx).trans timeCoefficient_const_succ
  rw [timeCoefficient_mul hs hx ((hf.of_le (by simp)).contDiffWithinAt hx)
    ((hg.of_le (by simp)).contDiffWithinAt hx), sum_range_succ'] at h0
  simp only [Nat.add_sub_add_right, Nat.sub_zero, timeCoefficient_zero] at h0
  calc
    _ = -(∑ j ∈ range (n + 1),
          timeCoefficient S x f (j + 1) * timeCoefficient S x f⁻¹ (n - j)) / f x :=
      (eq_div_iff (hnz x hx)).2 (by linarith)
    _ = _ := by ring

/-- The exponential recurrence used by the interval Taylor checker. -/
theorem timeCoefficient_exp_succ {S : Set ℝ} {x : ℝ} {f : ℝ → ℝ} (n : ℕ)
    (hs : UniqueDiffOn ℝ S) (hx : x ∈ S) (hf : ContDiffOn ℝ ∞ f S) :
    ((n : ℝ) + 1) * timeCoefficient S x (fun y => Real.exp (f y)) (n + 1) =
      ∑ j ∈ range (n + 1), ((j : ℝ) + 1) * timeCoefficient S x f (j + 1) *
        timeCoefficient S x (fun y => Real.exp (f y)) (n - j) := by
  let e := fun y => Real.exp (f y)
  have he : ContDiffOn ℝ ∞ e S := Real.contDiff_exp.comp_contDiffOn hf
  have hdf : ContDiffOn ℝ ∞ (derivWithin f S) S := hf.derivWithin hs (by simp)
  have heq : EqOn (derivWithin e S) (derivWithin f S * e) S := by
    intro y hy
    have hd := (hf.differentiableOn (by simp) y hy).hasDerivWithinAt
    simpa [e, mul_comm] using (hd.exp.derivWithin (hs y hy))
  change ((n : ℝ) + 1) * timeCoefficient S x e (n + 1) = _
  rw [← timeCoefficient_deriv n, timeCoefficient_congr n heq hx,
    timeCoefficient_mul hs hx ((hdf.of_le (by simp)).contDiffWithinAt hx)
      ((he.of_le (by simp)).contDiffWithinAt hx)]
  apply sum_congr rfl
  intro j _
  rw [timeCoefficient_deriv]

/-- The ODE recurrence divides the field coefficient by the next order.
The factor `h` accounts for normalizing a physical step to the unit interval. -/
theorem timeCoefficient_flow_succ {S : Set ℝ} {x h : ℝ} {y F : ℝ → ℝ} (n : ℕ)
    (hs : UniqueDiffOn ℝ S) (hx : x ∈ S)
    (hy : ∀ u ∈ S, HasDerivWithinAt y (h * F u) S u) :
    timeCoefficient S x y (n + 1) = h * timeCoefficient S x F n / ((n : ℝ) + 1) := by
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  apply (eq_div_iff hpos.ne').2
  rw [mul_comm, ← timeCoefficient_deriv n]
  exact (timeCoefficient_congr n (fun u hu => (hy u hu).derivWithin (hs u hu)) hx).trans
    timeCoefficient_const_mul

end

end RadialImplosion
