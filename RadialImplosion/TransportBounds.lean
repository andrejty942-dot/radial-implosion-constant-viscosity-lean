module

public import RadialImplosion.Matching
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace RadialImplosion

noncomputable section

abbrev StateMatrix := Matrix (Fin 3) (Fin 3) ℝ

def absoluteMatrix (M : StateMatrix) : StateMatrix := fun i j => |M i j|

/-- An independently verified componentwise enclosure for matrix-vector
multiplication. The matrix entries in this lemma are exact real numbers. -/
theorem abs_matvec_le (M : StateMatrix) (x E : State)
    (h : ∀ j, |x j| ≤ E j) (i : Fin 3) :
    |(M.mulVec x) i| ≤ ((absoluteMatrix M).mulVec E) i := by
  unfold Matrix.mulVec dotProduct absoluteMatrix
  calc
    |∑ j, M i j * x j| ≤ ∑ j, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |M i j| * E j := Finset.sum_le_sum (fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _))

def transportErrorBound (M : ℕ → StateMatrix) (B : ℕ → State) : ℕ → State
  | 0 => B 0
  | i + 1 => (absoluteMatrix (M i)).mulVec (transportErrorBound M B i) + B (i + 1)

/-- Soundness of the forward error accumulation used in the Schur test. -/
theorem transport_error_bound (M : ℕ → StateMatrix) (g B e : ℕ → State)
    (hB : ∀ i j, |g i j| ≤ B i j) (h₀ : e 0 = -g 0)
    (hnext : ∀ i, e (i + 1) = (M i).mulVec (e i) - g (i + 1)) :
    ∀ i j, |e i j| ≤ transportErrorBound M B i j := by
  intro i
  induction i with
  | zero =>
    intro j
    simpa [h₀, transportErrorBound] using hB 0 j
  | succ i ih =>
    intro j
    rw [hnext]
    change |((M i).mulVec (e i)) j - g (i + 1) j| ≤
      ((absoluteMatrix (M i)).mulVec (transportErrorBound M B i)) j + B (i + 1) j
    exact (abs_sub _ _).trans (add_le_add (abs_matvec_le _ _ _ ih j) (hB _ _))

end

end RadialImplosion
