import RadialImplosionNumeric.JetArrays
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

open LeanCert.Core Finset Set

namespace RadialImplosion.Numeric

/-- An interval at the reference argument, an interval at the displaced
argument, and coefficients that represent their exact difference. -/
structure AffineBox (n : ℕ) where
  reference : IntervalRat
  value : IntervalRat
  slope : Fin n → IntervalRat

namespace AffineBox

variable {n : ℕ}

def Encloses (B : AffineBox n) (x y : ℝ) (δ : Fin n → ℝ) : Prop :=
  x ∈ B.reference ∧ y ∈ B.value ∧
    ∃ d : Fin n → ℝ, (∀ i, d i ∈ B.slope i) ∧ y - x = ∑ i, d i * δ i

def constant (I : IntervalRat) : AffineBox n :=
  ⟨I, I, fun _ => IntervalRat.singleton 0⟩

/-- A Taylor coefficient whose two values are known to vanish. -/
def isZero (B : AffineBox n) : Bool :=
  decide (B.reference.lo = 0 ∧ B.reference.hi = 0 ∧ B.value.lo = 0 ∧ B.value.hi = 0)

theorem eq_zero_of_isZero {B : AffineBox n} {x y : ℝ} {δ : Fin n → ℝ}
    (h : B.Encloses x y δ) (h0 : B.isZero = true) : x = 0 ∧ y = 0 := by
  obtain ⟨hl, hh, hl', hh'⟩ := of_decide_eq_true h0
  exact ⟨le_antisymm (by simpa only [hh, Rat.cast_zero] using h.1.2)
      (by simpa only [hl, Rat.cast_zero] using h.1.1),
    le_antisymm (by simpa only [hh', Rat.cast_zero] using h.2.1.2)
      (by simpa only [hl', Rat.cast_zero] using h.2.1.1)⟩

def add (A B : AffineBox n) : AffineBox n :=
  if A.isZero then B else if B.isZero then A else
    ⟨A.reference.add B.reference, A.value.add B.value, fun i => (A.slope i).add (B.slope i)⟩

def neg (B : AffineBox n) : AffineBox n :=
  ⟨B.reference.neg, B.value.neg, fun i => (B.slope i).neg⟩

def mul (A B : AffineBox n) : AffineBox n :=
  if A.isZero || B.isZero then constant (IntervalRat.singleton 0) else
    ⟨A.reference.mul B.reference, A.value.mul B.value,
      fun i => (A.value.mul (B.slope i)).add (B.reference.mul (A.slope i))⟩

def round (B : AffineBox n) : AffineBox n :=
  if B.isZero then constant (IntervalRat.singleton 0) else
    let roundedSlopes : Vector IntervalRat n := Vector.ofFn fun i => roundJetInterval (B.slope i)
    ⟨roundJetInterval B.reference, roundJetInterval B.value, fun i => roundedSlopes[i.val]⟩

def variableBox (A B : IntervalRat) (j : Fin n) : AffineBox n :=
  ⟨A, B, fun i => IntervalRat.singleton (if i = j then 1 else 0)⟩

theorem encloses_constant {I : IntervalRat} {x : ℝ} {δ : Fin n → ℝ} (h : x ∈ I) :
    (constant I).Encloses x x δ := by
  refine ⟨h, h, fun _ => 0, fun _ => ?_, by simp⟩
  norm_num [constant, IntervalRat.mem_def, IntervalRat.singleton]

theorem encloses_variable {A B : IntervalRat} {x : ℝ} {δ : Fin n → ℝ} (j : Fin n)
    (hx : x ∈ A) (hy : x + δ j ∈ B) :
    (variableBox A B j).Encloses x (x + δ j) δ := by
  refine ⟨hx, hy, fun i => if i = j then 1 else 0, fun i => ?_, ?_⟩
  · by_cases he : i = j <;> norm_num [variableBox, IntervalRat.mem_def, IntervalRat.singleton, he]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp

theorem encloses_round {B : AffineBox n} {x y : ℝ} {δ : Fin n → ℝ} (h : B.Encloses x y δ) :
    B.round.Encloses x y δ := by
  unfold round
  split
  · rename_i h0
    obtain ⟨rfl, rfl⟩ := eq_zero_of_isZero h h0
    exact encloses_constant (by norm_num [IntervalRat.mem_def, IntervalRat.singleton])
  obtain ⟨hx, hy, d, hd, he⟩ := h
  refine ⟨mem_roundJetInterval hx, mem_roundJetInterval hy, d, fun i => ?_, he⟩
  simpa using mem_roundJetInterval (hd i)

theorem encloses_add {A B : AffineBox n} {x y w z : ℝ} {δ : Fin n → ℝ}
    (hA : A.Encloses x y δ) (hB : B.Encloses w z δ) :
    (A.add B).Encloses (x + w) (y + z) δ := by
  unfold add
  split
  · rename_i h0
    obtain ⟨rfl, rfl⟩ := eq_zero_of_isZero hA h0
    simpa only [zero_add] using hB
  split
  · rename_i h0
    obtain ⟨rfl, rfl⟩ := eq_zero_of_isZero hB h0
    simpa only [add_zero] using hA
  obtain ⟨hx, hy, a, ha, hA⟩ := hA
  obtain ⟨hw, hz, b, hb, hB⟩ := hB
  refine ⟨IntervalRat.mem_add hx hw, IntervalRat.mem_add hy hz,
    fun i => a i + b i, fun i => IntervalRat.mem_add (ha i) (hb i), ?_⟩
  simp only [add_mul, sum_add_distrib, ← hA, ← hB]
  ring

theorem encloses_neg {B : AffineBox n} {x y : ℝ} {δ : Fin n → ℝ} (h : B.Encloses x y δ) :
    B.neg.Encloses (-x) (-y) δ := by
  obtain ⟨hx, hy, a, ha, he⟩ := h
  refine ⟨IntervalRat.mem_neg hx, IntervalRat.mem_neg hy, fun i => -a i,
    fun i => IntervalRat.mem_neg (ha i), ?_⟩
  simp only [neg_mul, sum_neg_distrib, ← he]
  ring

theorem encloses_mul {A B : AffineBox n} {x y w z : ℝ} {δ : Fin n → ℝ}
    (hA : A.Encloses x y δ) (hB : B.Encloses w z δ) :
    (A.mul B).Encloses (x * w) (y * z) δ := by
  unfold mul
  split
  · rename_i h0
    have hz : (constant (IntervalRat.singleton 0) : AffineBox n).Encloses 0 0 δ :=
      encloses_constant (by norm_num [IntervalRat.mem_def, IntervalRat.singleton])
    rcases Bool.or_eq_true_iff.mp h0 with ha | hb
    · obtain ⟨rfl, rfl⟩ := eq_zero_of_isZero hA ha
      simpa only [zero_mul] using hz
    · obtain ⟨rfl, rfl⟩ := eq_zero_of_isZero hB hb
      simpa only [mul_zero] using hz
  obtain ⟨hx, hy, a, ha, hA⟩ := hA
  obtain ⟨hw, hz, b, hb, hB⟩ := hB
  refine ⟨IntervalRat.mem_mul hx hw, IntervalRat.mem_mul hy hz,
    fun i => y * b i + w * a i,
    fun i => IntervalRat.mem_add (IntervalRat.mem_mul hy (hb i)) (IntervalRat.mem_mul hw (ha i)), ?_⟩
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, ← hA, ← hB]
  ring

def inv (B : AffineBox n) : Option (AffineBox n) :=
  if h₀ : B.reference.containsZero then none else
  if h₁ : B.value.containsZero then none else
    let X := IntervalRat.invNonzero ⟨B.reference, h₀⟩
    let Y := IntervalRat.invNonzero ⟨B.value, h₁⟩
    let product := (X.mul Y).neg
    some ⟨X, Y, fun i => product.mul (B.slope i)⟩

theorem encloses_inv {B D : AffineBox n} {x y : ℝ} {δ : Fin n → ℝ}
    (h : B.Encloses x y δ) (hD : B.inv = some D) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    D.Encloses x⁻¹ y⁻¹ δ := by
  obtain ⟨hx, hy, a, ha, he⟩ := h
  unfold inv at hD
  split at hD
  · contradiction
  rename_i h₀
  split at hD
  · contradiction
  rename_i h₁
  injection hD with hB
  subst D
  have hX := IntervalRat.mem_invNonzero (I := ⟨B.reference, h₀⟩) hx hx0
  have hY := IntervalRat.mem_invNonzero (I := ⟨B.value, h₁⟩) hy hy0
  refine ⟨hX, hY, fun i => -(x⁻¹ * y⁻¹) * a i,
    fun i => IntervalRat.mem_mul (IntervalRat.mem_neg (IntervalRat.mem_mul hX hY)) (ha i), ?_⟩
  simp only [mul_assoc, ← mul_sum, ← he]
  field_simp [hx0, hy0]
  ring

private def hull (A B : IntervalRat) : IntervalRat :=
  ⟨min A.lo B.lo, max A.hi B.hi, (min_le_left _ _).trans (A.le.trans (le_max_left _ _))⟩

private theorem mem_hull_left {A B : IntervalRat} {x : ℝ} (h : x ∈ A) : x ∈ hull A B := by
  have hl : ((min A.lo B.lo : ℚ) : ℝ) ≤ (A.lo : ℝ) := by exact_mod_cast min_le_left A.lo B.lo
  have hh : (A.hi : ℝ) ≤ ((max A.hi B.hi : ℚ) : ℝ) := by exact_mod_cast le_max_left A.hi B.hi
  exact ⟨hl.trans h.1, h.2.trans hh⟩

private theorem mem_hull_right {A B : IntervalRat} {x : ℝ} (h : x ∈ B) : x ∈ hull A B := by
  have hl : ((min A.lo B.lo : ℚ) : ℝ) ≤ (B.lo : ℝ) := by exact_mod_cast min_le_right A.lo B.lo
  have hh : (B.hi : ℝ) ≤ ((max A.hi B.hi : ℚ) : ℝ) := by exact_mod_cast le_max_right A.hi B.hi
  exact ⟨hl.trans h.1, h.2.trans hh⟩

private theorem exp_secant {I : IntervalRat} {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    ∃ z ∈ I, Real.exp y - Real.exp x = Real.exp z * (y - x) := by
  rcases lt_trichotomy x y with h | h | h
  · obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope Real.exp h Real.continuous_exp.continuousOn
      Real.differentiable_exp.differentiableOn
    rw [Real.deriv_exp] at he
    exact ⟨c, ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩,
      ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm⟩
  · subst y
    exact ⟨x, hx, by ring⟩
  · obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope Real.exp h Real.continuous_exp.continuousOn
      Real.differentiable_exp.differentiableOn
    rw [Real.deriv_exp] at he
    have he' := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he
    exact ⟨c, ⟨hy.1.trans hc.1.le, hc.2.le.trans hx.2⟩, by linarith⟩

def exp (B : AffineBox n) : AffineBox n :=
  let derivative := expIntervalRounded (hull B.reference B.value)
  ⟨expIntervalRounded B.reference, expIntervalRounded B.value,
    fun i => derivative.mul (B.slope i)⟩

theorem encloses_exp {B : AffineBox n} {x y : ℝ} {δ : Fin n → ℝ} (h : B.Encloses x y δ) :
    B.exp.Encloses (Real.exp x) (Real.exp y) δ := by
  obtain ⟨hx, hy, a, ha, he⟩ := h
  obtain ⟨z, hz, hz'⟩ := exp_secant (mem_hull_left (B := B.value) hx) (mem_hull_right hy)
  refine ⟨mem_expIntervalRounded hx, mem_expIntervalRounded hy,
    fun i => Real.exp z * a i,
    fun i => IntervalRat.mem_mul (mem_expIntervalRounded hz) (ha i), ?_⟩
  simp only [mul_assoc, ← mul_sum, ← he, hz']

private theorem exp_midpoint_secant (x y : ℝ) :
    ∃ m, Real.exp ((x + y) / 2) ≤ m ∧ m ≤ (Real.exp x + Real.exp y) / 2 ∧
      Real.exp y - Real.exp x = m * (y - x) := by
  wlog hxy : x ≤ y generalizing x y
  · obtain ⟨m, hlo, hhi, he⟩ := this y x (le_of_not_ge hxy)
    exact ⟨m, by simpa only [add_comm y x] using hlo,
      by simpa only [add_comm (Real.exp y) (Real.exp x)] using hhi, by linarith⟩
  rcases hxy.eq_or_lt with rfl | hxy
  · refine ⟨Real.exp x, ?_, ?_, by ring⟩
    · rw [show (x + x) / 2 = x by ring]
    · linarith
  let a := (y - x) / 2
  let mid := (x + y) / 2
  have ha : 0 < a := half_pos (sub_pos.mpr hxy)
  have hm₁ : mid + a = y := by dsimp [mid, a]; ring
  have hm₂ : mid + -a = x := by dsimp [mid, a]; ring
  have hupper : Real.sinh a ≤ Real.cosh a * a := by
    have hd (t : ℝ) (ht : t ∈ Set.Icc 0 a) : ‖Real.cosh t‖ ≤ Real.cosh a := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.cosh_pos t).le]
      exact Real.cosh_le_cosh.mpr (by simpa only [abs_of_nonneg ht.1, abs_of_pos ha] using ht.2)
    have h := (convex_Icc (0 : ℝ) a).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (Real.hasDerivAt_sinh t).hasDerivWithinAt) hd
      (Set.left_mem_Icc.mpr ha.le) (Set.right_mem_Icc.mpr ha.le)
    exact (le_abs_self _).trans (by
      simpa only [Real.sinh_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg ha.le] using h)
  have hsinh : Real.exp y - Real.exp x = 2 * (Real.exp mid * Real.sinh a) := by
    rw [Real.sinh_eq, ← mul_div_assoc, mul_sub, ← Real.exp_add, ← Real.exp_add, hm₁, hm₂]
    ring
  have hcosh : Real.exp mid * Real.cosh a = (Real.exp x + Real.exp y) / 2 := by
    rw [Real.cosh_eq, ← mul_div_assoc, mul_add, ← Real.exp_add, ← Real.exp_add, hm₁, hm₂]
    ring
  refine ⟨Real.exp mid * (Real.sinh a / a), ?_, ?_, ?_⟩
  · conv_lhs => change Real.exp mid; rw [← mul_one (Real.exp mid)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    exact (le_div_iff₀ ha).2 (by simpa only [one_mul] using Real.self_le_sinh_iff.2 ha.le)
  · rw [← hcosh]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).2 hupper) (Real.exp_nonneg _)
  · rw [hsinh, show y - x = 2 * a by dsimp [a]; ring]
    field_simp [ha.ne'] <;> ring

/-- A narrower enclosure of the exponential secant. Convexity places the
secant between the derivative at the midpoint and the mean of the
derivatives at the endpoints. -/
def expMidpoint (B : AffineBox n) : AffineBox n :=
  let X := expIntervalRounded B.reference
  let Y := expIntervalRounded B.value
  let L := expIntervalRounded ((B.reference.add B.value).scale (1 / 2))
  let U := (X.add Y).scale (1 / 2)
  let derivative := IntervalRat.hull L U
  ⟨X, Y, fun i => derivative.mul (B.slope i)⟩

theorem encloses_expMidpoint {B : AffineBox n} {x y : ℝ} {δ : Fin n → ℝ}
    (h : B.Encloses x y δ) : B.expMidpoint.Encloses (Real.exp x) (Real.exp y) δ := by
  obtain ⟨hx, hy, a, ha, he⟩ := h
  obtain ⟨m, hlo, hhi, hm⟩ := exp_midpoint_secant x y
  have hX := mem_expIntervalRounded hx
  have hY := mem_expIntervalRounded hy
  have hL : Real.exp ((x + y) / 2) ∈ expIntervalRounded ((B.reference.add B.value).scale (1 / 2)) := by
    apply mem_expIntervalRounded
    convert IntervalRat.mem_scale (1 / 2) (IntervalRat.mem_add hx hy) using 1
    push_cast
    ring
  have hU : (Real.exp x + Real.exp y) / 2 ∈
      ((expIntervalRounded B.reference).add (expIntervalRounded B.value)).scale (1 / 2) := by
    convert IntervalRat.mem_scale (1 / 2) (IntervalRat.mem_add hX hY) using 1
    push_cast
    ring
  have hM : m ∈ IntervalRat.hull _ _ :=
    ⟨(IntervalRat.mem_hull_left (J := _) hL).1.trans hlo,
      hhi.trans (IntervalRat.mem_hull_right (I := _) hU).2⟩
  refine ⟨hX, hY, fun i => m * a i, fun i => IntervalRat.mem_mul hM (ha i), ?_⟩
  simp only [mul_assoc, ← Finset.mul_sum, ← he, hm]

def defectBound (B : AffineBox n) (target : ℚ) (M : Fin n → ℚ) (r : ℚ) : ℚ :=
  (B.reference.sub (IntervalRat.singleton target)).maxAbs +
    r * ∑ i, ((B.slope i).sub (IntervalRat.singleton (M i))).maxAbs

/-- An affine enclosure gives a uniform bound on the error after the
prescribed linear part is removed, without subtracting whole wide intervals. -/
theorem defectBound_sound {B : AffineBox n} {x y : ℝ} {δ : Fin n → ℝ}
    (h : B.Encloses x y δ) (target : ℚ) (M : Fin n → ℚ) {r : ℚ}
    (hr : 0 ≤ r) (hδ : ∀ i, |δ i| ≤ (r : ℝ)) :
    |y - (target : ℝ) - ∑ i, (M i : ℝ) * δ i| ≤ (B.defectBound target M r : ℝ) := by
  obtain ⟨hx, _, d, hd, he⟩ := h
  have hbase := IntervalRat.abs_le_maxAbs (IntervalRat.mem_sub hx (IntervalRat.mem_singleton target))
  have hchange : y - (target : ℝ) - ∑ i, (M i : ℝ) * δ i =
      (x - (target : ℝ)) + ∑ i, (d i - (M i : ℝ)) * δ i := by
    simp only [sub_mul, sum_sub_distrib, ← he]
    ring
  have hr' : 0 ≤ (r : ℝ) := by exact_mod_cast hr
  rw [hchange]
  calc
    _ ≤ |x - (target : ℝ)| + |∑ i, (d i - (M i : ℝ)) * δ i| := abs_add_le _ _
    _ ≤ |x - (target : ℝ)| + ∑ i, |(d i - (M i : ℝ)) * δ i| :=
      add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ _ := by
      simp only [defectBound, Rat.cast_add, Rat.cast_mul, Rat.cast_sum, mul_sum]
      apply add_le_add hbase (Finset.sum_le_sum ?_)
      intro i _
      rw [abs_mul, mul_comm]
      exact mul_le_mul (hδ i)
        (IntervalRat.abs_le_maxAbs (IntervalRat.mem_sub (hd i) (IntervalRat.mem_singleton (M i))))
        (abs_nonneg _) hr'

end AffineBox

end RadialImplosion.Numeric
