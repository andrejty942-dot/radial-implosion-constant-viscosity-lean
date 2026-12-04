module

public import Mathlib.Analysis.Normed.Order.Lattice

@[expose] public section

open Set

namespace RadialImplosion

/-- Three-dimensional vectors with the supremum norm. -/
abbrev Box3 := Fin 3 → ℝ

/-- The closed rectangular box determined by coordinate bounds. -/
def box3 (lo hi : Fin 3 → ℝ) : Set Box3 :=
  {x | ∀ i, lo i ≤ x i ∧ x i ≤ hi i}

/-- Coordinatewise projection onto a nonempty rectangular box. -/
def boxProjection (lo hi : Fin 3 → ℝ) (x : Box3) : Box3 :=
  fun i => max (lo i) (min (hi i) (x i))

theorem boxProjection_mem (lo hi : Fin 3 → ℝ) (hlohi : ∀ i, lo i ≤ hi i)
    (x : Box3) : boxProjection lo hi x ∈ box3 lo hi := by
  intro i
  constructor
  · exact le_max_left _ _
  · exact max_le (hlohi i) (min_le_left _ _)

theorem boxProjection_eq_self {lo hi : Fin 3 → ℝ}
    {x : Box3} (hx : x ∈ box3 lo hi) : boxProjection lo hi x = x := by
  funext i
  dsimp [boxProjection]
  rw [min_eq_right (hx i).2, max_eq_right (hx i).1]

theorem lipschitzWith_boxProjection (lo hi : Fin 3 → ℝ) :
    LipschitzWith 1 (boxProjection lo hi) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  simp only [NNReal.coe_one, one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).2
  intro i
  have hmax :
      |max (lo i) (min (hi i) (x i)) - max (lo i) (min (hi i) (y i))| ≤
        |min (hi i) (x i) - min (hi i) (y i)| := by
    calc
      _ ≤ max |lo i - lo i|
          |min (hi i) (x i) - min (hi i) (y i)| := abs_max_sub_max_le_max _ _ _ _
      _ = _ := by simp
  have hmin :
      |min (hi i) (x i) - min (hi i) (y i)| ≤ |x i - y i| := by
    calc
      _ ≤ max |hi i - hi i| |x i - y i| := abs_min_sub_min_le_max _ _ _ _
      _ = _ := by simp
  calc
    ‖boxProjection lo hi x i - boxProjection lo hi y i‖
        = |boxProjection lo hi x i - boxProjection lo hi y i| := Real.norm_eq_abs _
    _ ≤ |x i - y i| := hmax.trans hmin
    _ = ‖x i - y i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖x - y‖ := by simpa only [Pi.sub_apply] using norm_le_pi_norm (x - y) i

end RadialImplosion
