import RadialImplosionNumeric.AffineArithmetic
import RadialImplosionNumeric.JetExpressions

open LeanCert.Core Finset Set
open scoped ContDiff

namespace RadialImplosion.Numeric

abbrev AffineJet (d : ℕ) := Array (AffineBox d)

namespace AffineJet

variable {d : ℕ}

def read (J : AffineJet d) (j : ℕ) : AffineBox d :=
  (J[j]?).getD (.constant (IntervalRat.singleton 0))

def tabulate (n : ℕ) (F : ℕ → AffineBox d) : AffineJet d :=
  Array.ofFn fun j : Fin (n + 1) => (F j).round

theorem read_tabulate {n j : ℕ} (F : ℕ → AffineBox d) (hj : j ≤ n) :
    read (tabulate n F) j = (F j).round := by
  simp [read, tabulate, Nat.lt_succ_of_le hj]

def sum (B : ℕ → AffineBox d) : ℕ → AffineBox d
  | 0 => .constant (IntervalRat.singleton 0)
  | n + 1 => (sum B n).add (B n)

theorem encloses_sum (B : ℕ → AffineBox d) (f g : ℕ → ℝ) (n : ℕ) {δ : Fin d → ℝ}
    (h : ∀ j < n, (B j).Encloses (f j) (g j) δ) :
    (sum B n).Encloses (∑ j ∈ range n, f j) (∑ j ∈ range n, g j) δ := by
  induction n with
  | zero =>
    simpa only [sum, sum_range_zero] using
      (AffineBox.encloses_constant (δ := δ) (I := IntervalRat.singleton 0) (x := 0) (by
        norm_num [IntervalRat.mem_def, IntervalRat.singleton]))
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, sum]
    exact AffineBox.encloses_add (ih fun j hj => h j (hj.trans n.lt_succ_self)) (h n n.lt_succ_self)

def scale (c : ℚ) (B : AffineBox d) : AffineBox d :=
  ⟨B.reference.scale c, B.value.scale c, fun i => (B.slope i).scale c⟩

theorem encloses_scale {B : AffineBox d} {x y : ℝ} {δ : Fin d → ℝ} {c : ℚ}
    (h : B.Encloses x y δ) :
    (scale c B).Encloses ((c : ℝ) * x) ((c : ℝ) * y) δ := by
  obtain ⟨hx, hy, a, ha, he⟩ := h
  refine ⟨IntervalRat.mem_scale c hx, IntervalRat.mem_scale c hy, fun i => (c : ℝ) * a i,
    fun i => IntervalRat.mem_scale c (ha i), ?_⟩
  simp only [mul_assoc, ← Finset.mul_sum, ← he]
  ring

def build (base : AffineBox d) (next : ℕ → (ℕ → AffineBox d) → AffineBox d) :
    ℕ → AffineJet d
  | 0 => #[base.round]
  | n + 1 =>
    let prev := build base next n
    prev.push (next n (read prev)).round

@[simp] theorem build_size (base : AffineBox d) (next : ℕ → (ℕ → AffineBox d) → AffineBox d)
    (n : ℕ) : (build base next n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [build, ih]

theorem build_encloses (base : AffineBox d) (next : ℕ → (ℕ → AffineBox d) → AffineBox d)
    (a b : ℕ → ℝ) (n : ℕ) {δ : Fin d → ℝ} (h0 : base.Encloses (a 0) (b 0) δ)
    (hs : ∀ k < n, ∀ J : AffineJet d,
      (∀ j ≤ k, (read J j).Encloses (a j) (b j) δ) →
      (next k (read J)).Encloses (a (k + 1)) (b (k + 1)) δ) :
    ∀ j ≤ n, (read (build base next n) j).Encloses (a j) (b j) δ := by
  induction n with
  | zero =>
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact AffineBox.encloses_round h0
  | succ n ih =>
    have hp := ih (fun k hk => hs k (hk.trans n.lt_succ_self))
    intro j hj
    rw [build, read, Array.getElem?_push, build_size]
    by_cases he : j = n + 1
    · subst j
      rw [ite_eq_left rfl]
      exact AffineBox.encloses_round (hs n n.lt_succ_self _ hp)
    · rw [ite_eq_right he]
      exact hp j (by omega)

def productCoefficient (A B : ℕ → AffineBox d) (n : ℕ) : AffineBox d :=
  sum (fun j => (A j).mul (B (n - j))) (n + 1)

theorem encloses_productCoefficient {S : Set ℝ} {x : ℝ} {f g F G : ℝ → ℝ} {n : ℕ}
    {A B : ℕ → AffineBox d} {δ : Fin d → ℝ} (hs : UniqueDiffOn ℝ S) (hx : x ∈ S)
    (hf : ContDiffWithinAt ℝ n f S x) (hg : ContDiffWithinAt ℝ n g S x)
    (hF : ContDiffWithinAt ℝ n F S x) (hG : ContDiffWithinAt ℝ n G S x)
    (hA : ∀ j ≤ n, (A j).Encloses (timeCoefficient S x f j) (timeCoefficient S x F j) δ)
    (hB : ∀ j ≤ n, (B j).Encloses (timeCoefficient S x g j) (timeCoefficient S x G j) δ) :
    (productCoefficient A B n).Encloses (timeCoefficient S x (f * g) n)
      (timeCoefficient S x (F * G) n) δ := by
  rw [timeCoefficient_mul hs hx hf hg, timeCoefficient_mul hs hx hF hG]
  exact encloses_sum _ _ _ _ (fun j hj => AffineBox.encloses_mul
    (hA j (Nat.le_of_lt_succ hj)) (hB (n - j) (Nat.sub_le _ _)))

def invert (A : AffineJet d) (n : ℕ) : Option (AffineJet d) := do
  let K ← (read A 0).inv
  return build K (fun k B => K.neg.mul (sum (fun j => (read A (j + 1)).mul (B (k - j))) (k + 1))) n

theorem encloses_invert {S : Set ℝ} {x : ℝ} {f F : ℝ → ℝ}
    {A B : AffineJet d} {n : ℕ} {δ : Fin d → ℝ} (hs : UniqueDiffOn ℝ S) (hx : x ∈ S)
    (hf : ContDiffOn ℝ ∞ f S) (hF : ContDiffOn ℝ ∞ F S)
    (hnf : ∀ t ∈ S, f t ≠ 0) (hnF : ∀ t ∈ S, F t ≠ 0)
    (hA : ∀ j ≤ n, (read A j).Encloses (timeCoefficient S x f j) (timeCoefficient S x F j) δ)
    (hB : invert A n = some B) :
    ∀ j ≤ n, (read B j).Encloses (timeCoefficient S x f⁻¹ j) (timeCoefficient S x F⁻¹ j) δ := by
  unfold invert at hB
  cases hk : (read A 0).inv with
  | none => simp [hk] at hB
  | some K =>
    simp [hk] at hB
    subst B
    have hA0 := hA 0 (Nat.zero_le n)
    rw [timeCoefficient_zero, timeCoefficient_zero] at hA0
    have hK := AffineBox.encloses_inv hA0 hk (hnf x hx) (hnF x hx)
    apply build_encloses
    · simpa only [timeCoefficient_zero, Pi.inv_apply] using hK
    · intro k hk B hb
      rw [timeCoefficient_inv_succ k hs hx hf hnf, timeCoefficient_inv_succ k hs hx hF hnF]
      apply AffineBox.encloses_mul (AffineBox.encloses_neg hK)
      exact encloses_sum _ _ _ _ (fun i hi => AffineBox.encloses_mul
        (hA (i + 1) (by omega)) (hb (k - i) (Nat.sub_le _ _)))

def exponentialWith (A : AffineJet d) (n : ℕ) (midpoint : Bool) : AffineJet d :=
  build (if midpoint then (read A 0).expMidpoint else (read A 0).exp)
    (fun k B => scale ((k + 1 : ℚ)⁻¹)
      (sum (fun j => (scale (j + 1 : ℚ) (read A (j + 1))).mul (B (k - j))) (k + 1))) n

abbrev exponential (A : AffineJet d) (n : ℕ) : AffineJet d := exponentialWith A n false

theorem encloses_exponentialWith {S : Set ℝ} {x : ℝ} {f F : ℝ → ℝ}
    {A : AffineJet d} {n : ℕ} {midpoint : Bool} {δ : Fin d → ℝ}
    (hs : UniqueDiffOn ℝ S) (hx : x ∈ S)
    (hf : ContDiffOn ℝ ∞ f S) (hF : ContDiffOn ℝ ∞ F S)
    (hA : ∀ j ≤ n, (read A j).Encloses (timeCoefficient S x f j) (timeCoefficient S x F j) δ) :
    ∀ j ≤ n, (read (exponentialWith A n midpoint) j).Encloses
      (timeCoefficient S x (fun t => Real.exp (f t)) j)
      (timeCoefficient S x (fun t => Real.exp (F t)) j) δ := by
  unfold exponentialWith
  apply build_encloses
  · have h := hA 0 (Nat.zero_le n)
    simp only [timeCoefficient_zero] at h ⊢
    split
    · exact AffineBox.encloses_expMidpoint h
    · exact AffineBox.encloses_exp h
  · intro k hk B hB
    have he {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f S) :
        timeCoefficient S x (fun t => Real.exp (f t)) (k + 1) =
          ((k : ℝ) + 1)⁻¹ * ∑ j ∈ range (k + 1), ((j : ℝ) + 1) *
            timeCoefficient S x f (j + 1) *
              timeCoefficient S x (fun t => Real.exp (f t)) (k - j) := by
      have h := timeCoefficient_exp_succ k hs hx hf
      rw [← h, ← mul_assoc, inv_mul_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0), one_mul]
    rw [he hf, he hF]
    apply (show ∀ {C : AffineBox d} {u v : ℝ}, C.Encloses u v δ →
      (scale ((k + 1 : ℚ)⁻¹) C).Encloses (((k : ℝ) + 1)⁻¹ * u) (((k : ℝ) + 1)⁻¹ * v) δ from
        fun h => by simpa only [Rat.cast_inv, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using
          (encloses_scale (c := (k + 1 : ℚ)⁻¹) h))
    apply encloses_sum
    intro j hj
    apply AffineBox.encloses_mul _ (hB (k - j) (Nat.sub_le _ _))
    simpa only [Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using
      encloses_scale (c := (j + 1 : ℚ)) (hA (j + 1) (by omega))

theorem encloses_exponential {S : Set ℝ} {x : ℝ} {f F : ℝ → ℝ}
    {A : AffineJet d} {n : ℕ} {δ : Fin d → ℝ} (hs : UniqueDiffOn ℝ S) (hx : x ∈ S)
    (hf : ContDiffOn ℝ ∞ f S) (hF : ContDiffOn ℝ ∞ F S)
    (hA : ∀ j ≤ n, (read A j).Encloses (timeCoefficient S x f j) (timeCoefficient S x F j) δ) :
    ∀ j ≤ n, (read (exponential A n) j).Encloses
      (timeCoefficient S x (fun t => Real.exp (f t)) j)
      (timeCoefficient S x (fun t => Real.exp (F t)) j) δ :=
  encloses_exponentialWith hs hx hf hF hA

end AffineJet

end RadialImplosion.Numeric
