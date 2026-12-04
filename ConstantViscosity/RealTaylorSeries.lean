import ConstantViscosity.TailStart
import RadialImplosion.TaylorCoefficients

open Filter Finset RadialImplosion Set
open scoped ContDiff Topology

namespace ConstantViscosity

noncomputable section

namespace RealTaylorSeries

abbrev coefficient (f : ℝ → ℝ) (n : ℕ) : ℝ := timeCoefficient univ 0 f n

def Represents (f : ℝ → ℝ) (c : List ℝ) : Prop :=
  ∀ k < c.length, c.getD k 0 = coefficient f k

theorem getD_append_left {c d : List ℝ} {k : ℕ} (hk : k < c.length) :
    (c ++ d).getD k 0 = c.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hk]

@[simp] theorem getD_append_last (c : List ℝ) (a : ℝ) : (c ++ [a]).getD c.length 0 = a := by
  simp [List.getD_eq_getElem?_getD]

private theorem Represents.append {f : ℝ → ℝ} {c : List ℝ} (hc : Represents f c)
    {a : ℝ} (ha : a = coefficient f c.length) : Represents f (c ++ [a]) := by
  intro j hj
  by_cases h : j < c.length
  · rw [getD_append_left h, hc j h]
  · have hj' : j = c.length := by simp at hj; omega
    rw [hj', getD_append_last, ha]

private theorem smoothWithin {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (n : ℕ) :
    ContDiffWithinAt ℝ n f univ 0 :=
  (hf.of_le (by simp)).contDiffWithinAt

theorem coefficient_add {f g : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    (hg : ContDiffAt ℝ ∞ g 0) (n : ℕ) :
    coefficient (f + g) n = coefficient f n + coefficient g n :=
  timeCoefficient_add uniqueDiffOn_univ (mem_univ _) (smoothWithin hf n) (smoothWithin hg n)

theorem coefficient_sub {f g : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    (hg : ContDiffAt ℝ ∞ g 0) (n : ℕ) :
    coefficient (f - g) n = coefficient f n - coefficient g n := by
  rw [sub_eq_add_neg, coefficient_add (g := -g) hf hg.neg n]
  simp only [timeCoefficient_neg, sub_eq_add_neg]

theorem coefficient_mul {f g : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    (hg : ContDiffAt ℝ ∞ g 0) (n : ℕ) :
    coefficient (f * g) n =
      ∑ j ∈ range (n + 1), coefficient f j * coefficient g (n - j) :=
  timeCoefficient_mul uniqueDiffOn_univ (mem_univ _) (smoothWithin hf n) (smoothWithin hg n)

theorem eval_smooth (c : List ℝ) : ContDiff ℝ ∞ (rpsEval c) := by
  unfold rpsEval
  exact ContDiff.sum fun k _ => (contDiff_const.mul (contDiff_id.pow k))

theorem coefficient_eval (c : List ℝ) (n : ℕ) :
    coefficient (rpsEval c) n = c.getD n 0 := by
  have hsum : coefficient (rpsEval c) n = ∑ k ∈ range c.length,
      (Nat.choose k n : ℝ) * c.getD k 0 * (0 : ℝ) ^ (k - n) := by
    unfold coefficient timeCoefficient rpsEval
    rw [iteratedDerivWithin_univ, iteratedDeriv_fun_sum (I := range c.length)]
    · rw [Finset.sum_div]
      refine sum_congr rfl fun k _ => ?_
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow, Nat.descFactorial_eq_factorial_mul_choose]
      have hfact : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      field_simp [hfact]
      push_cast
      ring
    · intro k _
      exact ((contDiff_const.mul (contDiff_id.pow k)).contDiffAt : ContDiffAt ℝ ∞ _ _).of_le (by simp)
  rw [hsum]
  have hz (k : ℕ) (h : k ≠ n) :
      (Nat.choose k n : ℝ) * c.getD k 0 * (0 : ℝ) ^ (k - n) = 0 := by
    rcases lt_or_gt_of_ne h with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [zero_pow (show k - n ≠ 0 by omega)]
  by_cases hn : n < c.length
  · rw [sum_eq_single n (fun k _ hk => hz k hk)
      (fun h => (h (mem_range.mpr hn)).elim)]
    simp
  · rw [sum_eq_zero (fun k hk => hz k (by have := mem_range.mp hk; omega))]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_not_gt hn)]

theorem represents_eval (c : List ℝ) : Represents (rpsEval c) c :=
  fun k _ => (coefficient_eval c k).symm

theorem coefficient_id (k : ℕ) : coefficient id k = if k = 1 then 1 else 0 := by
  unfold coefficient timeCoefficient
  rw [iteratedDerivWithin_id (mem_univ (0 : ℝ)) uniqueDiffOn_univ]
  rcases k with _ | _ | k <;> simp

theorem coefficient_id_mul {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (k : ℕ) :
    coefficient (id * f) k = if k = 0 then 0 else coefficient f (k - 1) := by
  rw [coefficient_mul contDiffAt_id hf]
  cases k with
  | zero => simp [coefficient_id]
  | succ k =>
    rw [sum_eq_single 1]
    · simp [coefficient_id]
    · intro j _ hj
      simp [coefficient_id, hj]
    · intro h
      exact (h (mem_range.mpr (by omega))).elim

theorem Represents.add {f g : ℝ → ℝ} {c d : List ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (hc : Represents f c) (hd : Represents g d) : Represents (f + g) (rpsAdd c d) := by
  intro k hk
  have h := show k < min c.length d.length by simpa [rpsAdd] using hk
  have h₁ := h.trans_le (min_le_left _ _)
  have h₂ := h.trans_le (min_le_right _ _)
  rw [coefficient_add hf hg]
  simpa only [rpsAdd, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, Option.getD_some] using
    congrArg₂ (· + ·) (hc k h₁) (hd k h₂)

theorem Represents.neg {f : ℝ → ℝ} {c : List ℝ} (hc : Represents f c) :
    Represents (-f) (rpsNeg c) := by
  intro k hk
  have h : k < c.length := by simpa [rpsNeg] using hk
  change _ = timeCoefficient univ 0 (-f) k
  rw [timeCoefficient_neg]
  simpa only [rpsNeg, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem h, Option.map_some, Option.getD_some] using congrArg Neg.neg (hc k h)

theorem Represents.sub {f g : ℝ → ℝ} {c d : List ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (hc : Represents f c) (hd : Represents g d) : Represents (f - g) (rpsSub c d) := by
  rw [sub_eq_add_neg]
  exact hc.add hf hg.neg hd.neg

theorem Represents.scale (a : ℝ) {f : ℝ → ℝ} {c : List ℝ} (hc : Represents f c) :
    Represents (fun s => a * f s) (rpsScale a c) := by
  intro k hk
  have h : k < c.length := by simpa [rpsScale] using hk
  change _ = timeCoefficient univ 0 (fun s => a * f s) k
  rw [timeCoefficient_const_mul]
  simpa only [rpsScale, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem h, Option.map_some, Option.getD_some] using
    congrArg (fun x : ℝ => a * x) (hc k h)

theorem Represents.mul {f g : ℝ → ℝ} {c d : List ℝ} (hlen : c.length ≤ d.length)
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (hc : Represents f c) (hd : Represents g d) : Represents (f * g) (rpsMul c d) := by
  intro k hk
  have h : k < c.length := by simpa [rpsMul] using hk
  simp only [rpsMul, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h,
    Option.map_some, Option.getD_some]
  rw [coefficient_mul hf hg]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  change c.getD j 0 * d.getD (k - j) 0 = _
  rw [hc _ (by omega), hd _ (by omega)]

/-- If the left factor vanishes at zero, calculation through order n needs
only orders strictly below n of the right factor. -/
theorem Represents.mul_truncated {f g : ℝ → ℝ} {c d : List ℝ} (hlen : c.length ≤ d.length + 1)
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (hc : Represents f c) (hd : Represents g d) (hzero : f 0 = 0) :
    Represents (f * g) (rpsMul c (d ++ [0])) := by
  intro k hk
  have h : k < c.length := by simpa [rpsMul] using hk
  simp only [rpsMul, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h,
    Option.map_some, Option.getD_some]
  rw [coefficient_mul hf hg]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  change c.getD j 0 * (d ++ [0]).getD (k - j) 0 = _
  rw [hc _ (by omega)]
  by_cases hj₀ : j = 0
  · subst j
    simp [hzero]
  · have hin : k - j < d.length := by omega
    rw [getD_append_left hin, hd _ hin]

private theorem sum_Ico_nat_succ (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Ico 1 (n + 1), f j) = ∑ j ∈ range n, f (j + 1) := by
  rw [sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, add_comm 1]

theorem inv_length (c : List ℝ) : (rpsInv c).length = c.length := by
  have h : ∀ (n : ℕ) (acc : List ℝ),
      (rpsInv.loop c (c.getD 0 0) n acc).length = acc.length + n := by
    intro n
    induction n with
    | zero => intro acc; simp [rpsInv.loop]
    | succ n ih => intro acc; rw [rpsInv.loop, ih]; simp; omega
  cases hn : c.length with
  | zero => simp [rpsInv, hn]
  | succ n =>
    simp only [rpsInv, hn, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [h]
    simp [Nat.add_comm]

theorem exp_length (c : List ℝ) : (rpsExp c).length = c.length := by
  have h : ∀ (n : ℕ) (acc : List ℝ), (rpsExp.loop c n acc).length = acc.length + n := by
    intro n
    induction n with
    | zero => intro acc; simp [rpsExp.loop]
    | succ n ih => intro acc; rw [rpsExp.loop, ih]; simp; omega
  cases hn : c.length with
  | zero => simp [rpsExp, hn]
  | succ n => simp [rpsExp, hn, h, Nat.add_comm]

theorem Represents.inv {f : ℝ → ℝ} {c : List ℝ} (hc : Represents f c)
    (hf : ContDiffAt ℝ ∞ f 0) (hf₀ : f 0 ≠ 0) : Represents f⁻¹ (rpsInv c) := by
  have hnext (k : ℕ) :
      coefficient f⁻¹ (k + 1) =
        -(∑ j ∈ range (k + 1), coefficient f (j + 1) * coefficient f⁻¹ (k - j)) / f 0 := by
    have heq : f * f⁻¹ =ᶠ[𝓝 (0 : ℝ)] fun _ => 1 := by
      filter_upwards [hf.continuousAt.eventually_ne hf₀] with x hx
      exact mul_inv_cancel₀ hx
    have h0 : coefficient (f * f⁻¹) (k + 1) = 0 := by
      simp only [timeCoefficient, iteratedDerivWithin_univ, heq.iteratedDeriv_eq,
        iteratedDeriv_const]
      simp
    rw [coefficient_mul hf (hf.inv hf₀), sum_range_succ'] at h0
    simp only [Nat.add_sub_add_right, Nat.sub_zero, timeCoefficient_zero] at h0
    apply (eq_div_iff hf₀).mpr
    linarith [mul_comm (f 0) (coefficient f⁻¹ (k + 1))]
  cases hn : c.length with
  | zero => simp [Represents, rpsInv, hn]
  | succ n =>
    have hc₀ : c.getD 0 0 = f 0 := by simpa using hc 0 (by omega)
    have hloop : ∀ m acc, 0 < (acc : List ℝ).length → acc.length + m ≤ c.length →
        Represents f⁻¹ acc → Represents f⁻¹ (rpsInv.loop c (c.getD 0 0) m acc) := by
      intro m
      induction m with
      | zero => intro acc _ _ hacc; simpa [rpsInv.loop] using hacc
      | succ m ih =>
        intro acc hp hlen hacc
        rw [rpsInv.loop]
        apply ih _ (by simp) (by simp; omega)
        apply hacc.append
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
        rw [hc₀, sum_Ico_nat_succ, hk, hnext]
        congr 2
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        rw [hc _ (by omega), hacc _ (by omega)]
        congr 2
        omega
    simpa [rpsInv, hn] using hloop n [(c.getD 0 0)⁻¹] (by simp) (by simp [hn, Nat.add_comm]) (by
      intro j hj
      have : j = 0 := by simp at hj; omega
      subst j
      simpa [List.getD_eq_getElem?_getD] using congrArg Inv.inv hc₀)

theorem Represents.exp {f : ℝ → ℝ} {c : List ℝ} (hc : Represents f c)
    (hf : ContDiff ℝ ∞ f) : Represents (fun s => Real.exp (f s)) (rpsExp c) := by
  let g (s : ℝ) := Real.exp (f s)
  have hnext (k : ℕ) :
      coefficient g (k + 1) = (∑ j ∈ range (k + 1),
        ((j : ℝ) + 1) * coefficient f (j + 1) * coefficient g (k - j)) / ((k : ℝ) + 1) := by
    have hr := timeCoefficient_exp_succ k uniqueDiffOn_univ (mem_univ (0 : ℝ)) hf.contDiffOn
    exact (eq_div_iff (by positivity)).mpr (by
      change ((k : ℝ) + 1) * coefficient g (k + 1) = _ at hr
      simpa only [mul_comm (coefficient g (k + 1)) ((k : ℝ) + 1)] using hr)
  cases hn : c.length with
  | zero => simp [Represents, rpsExp, hn]
  | succ n =>
    have hc₀ : c.getD 0 0 = f 0 := by simpa using hc 0 (by omega)
    have hloop : ∀ m acc, 0 < (acc : List ℝ).length → acc.length + m ≤ c.length →
        Represents g acc → Represents g (rpsExp.loop c m acc) := by
      intro m
      induction m with
      | zero => intro acc _ _ hacc; simpa [rpsExp.loop] using hacc
      | succ m ih =>
        intro acc hp hlen hacc
        rw [rpsExp.loop]
        apply ih _ (by simp) (by simp; omega)
        apply hacc.append
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
        rw [sum_Ico_nat_succ, hk, hnext, Nat.cast_succ]
        congr 1
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        rw [hc _ (by omega), hacc _ (by omega), Nat.cast_succ]
        congr 2
        omega
    simpa [rpsExp, hn] using hloop n [Real.exp (c.getD 0 0)] (by simp) (by simp [hn, Nat.add_comm]) (by
      intro j hj
      have : j = 0 := by simp at hj; omega
      subst j
      simpa [g, List.getD_eq_getElem?_getD] using congrArg Real.exp hc₀)

end RealTaylorSeries

end

end ConstantViscosity
