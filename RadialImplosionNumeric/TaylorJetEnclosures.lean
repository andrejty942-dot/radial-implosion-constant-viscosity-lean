import RadialImplosionNumeric.TaylorEndpoint

open LeanCert.Core Finset Set
open scoped ContDiff

namespace RadialImplosion.Numeric

def scaleBox (q : ℚ) (B : IntervalRat) : IntervalRat :=
  B.scale q

theorem mem_scaleBox {q : ℚ} {x : ℝ} {B : IntervalRat} (hx : x ∈ B) :
    (q : ℝ) * x ∈ scaleBox q B :=
  IntervalRat.mem_scale q hx

def productCoefficientBox (A B : ℕ → IntervalRat) (n : ℕ) : IntervalRat :=
  sumBoxes (fun j => (A j).mul (B (n - j))) (n + 1)

theorem productCoefficientBox_sound {S : Set ℝ} {x : ℝ} {f g : ℝ → ℝ} {n : ℕ}
    {A B : ℕ → IntervalRat} (hs : UniqueDiffOn ℝ S) (hx : x ∈ S)
    (hf : ContDiffWithinAt ℝ n f S x) (hg : ContDiffWithinAt ℝ n g S x)
    (hA : ∀ j ≤ n, timeCoefficient S x f j ∈ A j)
    (hB : ∀ j ≤ n, timeCoefficient S x g j ∈ B j) :
    timeCoefficient S x (f * g) n ∈ productCoefficientBox A B n := by
  rw [timeCoefficient_mul hs hx hf hg]
  exact mem_sumBoxes _ _ _ (fun j hj => IntervalRat.mem_mul
    (hA j (Nat.le_of_lt_succ hj)) (hB (n - j) (Nat.sub_le _ _)))

def inverseCoefficientBox (A B : ℕ → IntervalRat) (I : IntervalRat.IntervalRatNonzero)
    (n : ℕ) : IntervalRat :=
  (IntervalRat.invNonzero I).neg.mul
    (sumBoxes (fun j => (A (j + 1)).mul (B (n - j))) (n + 1))

theorem inverseCoefficientBox_sound {S : Set ℝ} {x : ℝ} {f : ℝ → ℝ}
    {n : ℕ} {A B : ℕ → IntervalRat} {I : IntervalRat.IntervalRatNonzero}
    (hs : UniqueDiffOn ℝ S) (hx : x ∈ S)
    (hf : ContDiffOn ℝ ∞ f S) (hnz : ∀ u ∈ S, f u ≠ 0)
    (hI : f x ∈ I.toIntervalRat)
    (hA : ∀ j ≤ n + 1, timeCoefficient S x f j ∈ A j)
    (hB : ∀ j ≤ n, timeCoefficient S x f⁻¹ j ∈ B j) :
    timeCoefficient S x f⁻¹ (n + 1) ∈ inverseCoefficientBox A B I n := by
  rw [timeCoefficient_inv_succ n hs hx hf hnz]
  apply IntervalRat.mem_mul (IntervalRat.mem_neg (IntervalRat.mem_invNonzero hI (hnz x hx)))
  exact mem_sumBoxes _ _ _ (fun j hj =>
    IntervalRat.mem_mul (hA (j + 1) (by omega)) (hB (n - j) (Nat.sub_le _ _)))

def expCoefficientBox (A B : ℕ → IntervalRat) (n : ℕ) : IntervalRat :=
  scaleBox ((n + 1 : ℚ)⁻¹)
    (sumBoxes (fun j => (scaleBox (j + 1 : ℚ) (A (j + 1))).mul (B (n - j))) (n + 1))

theorem expCoefficientBox_sound {S : Set ℝ} {x : ℝ} {f : ℝ → ℝ}
    {n : ℕ} {A B : ℕ → IntervalRat} (hs : UniqueDiffOn ℝ S) (hx : x ∈ S)
    (hf : ContDiffOn ℝ ∞ f S)
    (hA : ∀ j ≤ n + 1, timeCoefficient S x f j ∈ A j)
    (hB : ∀ j ≤ n, timeCoefficient S x (fun u => Real.exp (f u)) j ∈ B j) :
    timeCoefficient S x (fun u => Real.exp (f u)) (n + 1) ∈ expCoefficientBox A B n := by
  let d := ((n : ℝ) + 1)
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have he := timeCoefficient_exp_succ n hs hx hf
  have he' : timeCoefficient S x (fun u => Real.exp (f u)) (n + 1) * d =
      ∑ j ∈ range (n + 1), ((j : ℝ) + 1) * timeCoefficient S x f (j + 1) *
        timeCoefficient S x (fun u => Real.exp (f u)) (n - j) := by
    rw [mul_comm]
    exact he
  rw [(eq_div_iff hd).2 he', div_eq_mul_inv, mul_comm _ d⁻¹]
  have hsums := mem_sumBoxes
    (fun j => (scaleBox (j + 1 : ℚ) (A (j + 1))).mul (B (n - j)))
    (fun j => ((j : ℝ) + 1) * timeCoefficient S x f (j + 1) *
      timeCoefficient S x (fun u => Real.exp (f u)) (n - j)) (n + 1) (fun j hj =>
    IntervalRat.mem_mul
      (by simpa only [Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using
        mem_scaleBox (q := (j + 1 : ℚ)) (hA (j + 1) (by omega)))
      (hB (n - j) (Nat.sub_le _ _)))
  simpa only [expCoefficientBox, d, Rat.cast_inv, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using
    mem_scaleBox (q := ((n + 1 : ℚ)⁻¹)) hsums

end RadialImplosion.Numeric
