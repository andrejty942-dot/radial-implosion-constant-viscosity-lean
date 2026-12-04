import ConstantViscosity.RealTaylorSeries

open Finset RadialImplosion
open scoped ContDiff

namespace ConstantViscosity

noncomputable section

/-- Smoothness in the finitely many coefficient coordinates. -/
structure SmoothCoefficients {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (c : α → List ℝ) (n : ℕ) : Prop where
  length_eq : ∀ x, (c x).length = n
  getD : ∀ j, ContDiff ℝ 2 (fun x => (c x).getD j 0)

namespace SmoothCoefficients

variable {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]

theorem const (c : List ℝ) : SmoothCoefficients (fun _ : α => c) c.length :=
  ⟨fun _ => rfl, fun _ => contDiff_const⟩

private theorem getD_outside (c : List ℝ) (j : ℕ) (h : c.length ≤ j) :
    c.getD j 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem snoc {c : α → List ℝ} {a : α → ℝ} {n : ℕ}
    (hc : SmoothCoefficients c n) (ha : ContDiff ℝ 2 a) :
    SmoothCoefficients (fun x => c x ++ [a x]) (n + 1) := by
  have hlen (x : α) : (c x ++ [a x]).length = n + 1 := by simp [hc.length_eq]
  refine ⟨hlen, fun j => ?_⟩
  rcases lt_trichotomy j n with h | h | h
  · have he (x : α) : (c x ++ [a x]).getD j 0 = (c x).getD j 0 :=
      RealTaylorSeries.getD_append_left (by simpa only [hc.length_eq] using h)
    simpa only [he] using hc.getD j
  · subst j
    have he (x : α) : (c x ++ [a x]).getD n 0 = a x := by
      rw [← hc.length_eq x, RealTaylorSeries.getD_append_last]
    simpa only [he] using ha
  · have he (x : α) : (c x ++ [a x]).getD j 0 = 0 :=
      getD_outside _ _ (by rw [hlen]; omega)
    simpa only [he] using (contDiff_const : ContDiff ℝ 2 (fun _ : α => (0 : ℝ)))

theorem single {a : α → ℝ} (ha : ContDiff ℝ 2 a) :
    SmoothCoefficients (fun x => [a x]) 1 := (const []).snoc ha

theorem scale {c : α → List ℝ} {a : α → ℝ} {n : ℕ}
    (hc : SmoothCoefficients c n) (ha : ContDiff ℝ 2 a) :
    SmoothCoefficients (fun x => rpsScale (a x) (c x)) n := by
  have hlen (x : α) : (rpsScale (a x) (c x)).length = n := by simp [rpsScale, hc.length_eq]
  refine ⟨hlen, fun j => ?_⟩
  by_cases hj : j < n
  · have h (x : α) : (rpsScale (a x) (c x)).getD j 0 = a x * (c x).getD j 0 := by
      have h' : j < (c x).length := by simpa [hc.length_eq] using hj
      simp [rpsScale, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h']
    have hcont : ContDiff ℝ 2 (fun x => a x * (c x).getD j 0) := ha.mul (hc.getD j)
    simpa only [h] using hcont
  · have h (x : α) : (rpsScale (a x) (c x)).getD j 0 =
        0 := getD_outside _ _ (by rw [hlen]; omega)
    simpa only [h] using (contDiff_const : ContDiff ℝ 2 (fun _ : α => (0 : ℝ)))

theorem add {c d : α → List ℝ} {n : ℕ} (hc : SmoothCoefficients c n)
    (hd : SmoothCoefficients d n) :
    SmoothCoefficients (fun x => rpsAdd (c x) (d x)) n := by
  have hlen (x : α) : (rpsAdd (c x) (d x)).length = n :=
    by simp [rpsAdd, hc.length_eq, hd.length_eq]
  refine ⟨hlen, fun j => ?_⟩
  by_cases hj : j < n
  · have h (x : α) : (rpsAdd (c x) (d x)).getD j 0 = (c x).getD j 0 + (d x).getD j 0 := by
      have hc' : j < (c x).length := by simpa [hc.length_eq] using hj
      have hd' : j < (d x).length := by simpa [hd.length_eq] using hj
      simp [rpsAdd, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
        List.getElem?_eq_getElem hc', List.getElem?_eq_getElem hd']
    have hcont : ContDiff ℝ 2 (fun x => (c x).getD j 0 + (d x).getD j 0) :=
      (hc.getD j).add (hd.getD j)
    simpa only [h] using hcont
  · have h (x : α) : (rpsAdd (c x) (d x)).getD j 0 =
        0 := getD_outside _ _ (by rw [hlen]; omega)
    simpa only [h] using (contDiff_const : ContDiff ℝ 2 (fun _ : α => (0 : ℝ)))

theorem sub {c d : α → List ℝ} {n : ℕ} (hc : SmoothCoefficients c n)
    (hd : SmoothCoefficients d n) :
    SmoothCoefficients (fun x => rpsSub (c x) (d x)) n := by
  simpa only [rpsSub, rpsNeg, rpsScale, neg_one_mul] using
    hc.add (hd.scale (contDiff_const : ContDiff ℝ 2 (fun _ : α => (-1 : ℝ))))

theorem mul {c d : α → List ℝ} {n m : ℕ} (hc : SmoothCoefficients c n)
    (hd : SmoothCoefficients d m) :
    SmoothCoefficients (fun x => rpsMul (c x) (d x)) n := by
  have hlen (x : α) : (rpsMul (c x) (d x)).length = n := by simp [rpsMul, hc.length_eq]
  refine ⟨hlen, fun j => ?_⟩
  by_cases hj : j < n
  · have h (x : α) : (rpsMul (c x) (d x)).getD j 0 =
        ∑ k ∈ range (j + 1), (c x).getD k 0 * (d x).getD (j - k) 0 := by
      simp [rpsMul, hc.length_eq, List.getD_eq_getElem?_getD, List.getElem?_range hj]
    have hs : ContDiff ℝ 2 (fun x => ∑ k ∈ range (j + 1), (c x).getD k 0 * (d x).getD (j - k) 0) :=
      ContDiff.sum fun k _ => (hc.getD k).mul (hd.getD (j - k))
    simpa only [h] using hs
  · have h (x : α) : (rpsMul (c x) (d x)).getD j 0 =
        0 := getD_outside _ _ (by rw [hlen]; omega)
    simpa only [h] using (contDiff_const : ContDiff ℝ 2 (fun _ : α => (0 : ℝ)))

private theorem invLoop {c : α → List ℝ} {n : ℕ} (hc : SmoothCoefficients c n)
    (h₀ : ∀ x, (c x).getD 0 0 ≠ 0) (k : ℕ) {a : α → List ℝ} {m : ℕ}
    (ha : SmoothCoefficients a m) :
    SmoothCoefficients (fun x => rpsInv.loop (c x) ((c x).getD 0 0) k (a x)) (m + k) := by
  induction k generalizing a m with
  | zero => simpa only [rpsInv.loop, Nat.add_zero] using ha
  | succ k ih =>
    have hnext : ContDiff ℝ 2 (fun x =>
        -(∑ j ∈ Ico 1 (m + 1), (c x).getD j 0 * (a x).getD (m - j) 0) / (c x).getD 0 0) :=
      (ContDiff.sum fun j _ => (hc.getD j).mul (ha.getD (m - j))).neg.div (hc.getD 0) h₀
    simpa only [rpsInv.loop, ha.length_eq, Nat.add_right_comm m 1 k, Nat.add_assoc] using ih (ha.snoc hnext)

theorem inv {c : α → List ℝ} {n : ℕ} (hc : SmoothCoefficients c n)
    (h₀ : ∀ x, (c x).getD 0 0 ≠ 0) :
    SmoothCoefficients (fun x => rpsInv (c x)) n := by
  cases n with
  | zero => simpa only [rpsInv, hc.length_eq, ↓reduceIte, List.length_nil] using (const ([] : List ℝ))
  | succ n =>
    have hs : SmoothCoefficients (fun x => [((c x).getD 0 0)⁻¹]) 1 :=
      single ((hc.getD 0).inv h₀)
    simpa only [rpsInv, hc.length_eq, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Nat.add_comm 1 n] using invLoop hc h₀ n hs

private theorem expLoop {c : α → List ℝ} {n : ℕ} (hc : SmoothCoefficients c n)
    (k : ℕ) {a : α → List ℝ} {m : ℕ} (ha : SmoothCoefficients a m) :
    SmoothCoefficients (fun x => rpsExp.loop (c x) k (a x)) (m + k) := by
  induction k generalizing a m with
  | zero => simpa only [rpsExp.loop, Nat.add_zero] using ha
  | succ k ih =>
    have hnext : ContDiff ℝ 2 (fun x =>
        (∑ j ∈ Ico 1 (m + 1), (j : ℝ) * (c x).getD j 0 * (a x).getD (m - j) 0) / (m : ℝ)) :=
      (ContDiff.sum fun j _ => (contDiff_const.mul (hc.getD j)).mul
        (ha.getD (m - j))).div_const _
    simpa only [rpsExp.loop, ha.length_eq, Nat.add_right_comm m 1 k, Nat.add_assoc] using ih (ha.snoc hnext)

theorem exp {c : α → List ℝ} {n : ℕ} (hc : SmoothCoefficients c n) :
    SmoothCoefficients (fun x => rpsExp (c x)) n := by
  cases n with
  | zero => simpa only [rpsExp, hc.length_eq, ↓reduceIte, List.length_nil] using (const ([] : List ℝ))
  | succ n =>
    have hs : SmoothCoefficients (fun x => [Real.exp ((c x).getD 0 0)]) 1 :=
      single (Real.contDiff_exp.comp (hc.getD 0))
    simpa only [rpsExp, hc.length_eq, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Nat.add_comm 1 n] using expLoop hc n hs

theorem eval_const {c : α → List ℝ} {n : ℕ} (hc : SmoothCoefficients c n) (s : ℝ) :
    ContDiff ℝ 2 (fun x => rpsEval (c x) s) := by
  simp only [rpsEval, hc.length_eq]
  exact ContDiff.sum fun j _ => (hc.getD j).mul contDiff_const

end SmoothCoefficients

private theorem parameter_smooth (j : Fin 3) : ContDiff ℝ 2 (fun p : Parameter => p j) :=
  contDiff_apply ℝ (fun _ : Fin 3 => ℝ) j

private theorem rhs_smooth (n : ℕ) {ℓ ψ w : Parameter → List ℝ}
    (hℓ : SmoothCoefficients ℓ (n + 1)) (hψ : SmoothCoefficients ψ (n + 1))
    (hw : SmoothCoefficients w (n + 1)) :
    let s := (([0, 1] : List ℝ) ++ List.replicate (n - 1) 0).take (n + 1)
    let rhs := fun p : Parameter => tailRhsStep (p 0) (p 1) s (ℓ p) (ψ p) (w p)
    SmoothCoefficients (fun p => (rhs p).1) (n + 1) ∧
      SmoothCoefficients (fun p => (rhs p).2) (n + 1) := by
  let s := (([0, 1] : List ℝ) ++ List.replicate (n - 1) 0).take (n + 1)
  let one : List ℝ := 1 :: List.replicate n 0
  let b₀ : ℝ := 4 / 5
  let β₀ : ℝ := 3 / 4
  let σ₀ : ℝ := 1 / 4
  let γ₀ : ℝ := 5 / 3
  have hslen : s.length = n + 1 := by
    simp only [s, List.length_take, List.length_append, List.length_cons, List.length_nil,
      Nat.zero_add, List.length_replicate]
    omega
  have hs : SmoothCoefficients (fun _ : Parameter => s) (n + 1) := by
    simpa only [hslen] using (SmoothCoefficients.const (α := Parameter) s)
  have h1 : SmoothCoefficients (fun _ : Parameter => one) (n + 1) := by
    simpa [one] using (SmoothCoefficients.const (α := Parameter) one)
  have hc (v : ℝ) : ContDiff ℝ 2 (fun _ : Parameter => v) := contDiff_const
  have hν : ContDiff ℝ 2 (fun p : Parameter => 2 * p 0 * Real.exp (-p 1)) :=
    ((hc 2).mul (parameter_smooth 0)).mul
      (Real.contDiff_exp.comp (parameter_smooth 1).neg)
  have hpow : ContDiff ℝ 2 (fun p : Parameter => Real.exp ((γ₀ - 1) * p 1)) :=
    Real.contDiff_exp.comp ((hc (γ₀ - 1)).mul (parameter_smooth 1))
  let d (p : Parameter) := rpsAdd one (rpsScale (1 / b₀) (rpsMul s (ψ p)))
  have hd : SmoothCoefficients d (n + 1) := h1.add ((hs.mul hψ).scale (hc (1 / b₀)))
  have hd₀ (p : Parameter) : (d p).getD 0 0 ≠ 0 := by
    simp [d, rpsAdd, rpsScale, rpsMul, one, s, List.getD_eq_getElem?_getD]
  have hsw := hs.mul hw
  have hF := ((hψ.scale (hc (2 - σ₀ - β₀))).sub (hsw.scale (hc (1 / b₀)))).mul (hd.inv hd₀)
  have hL := (hψ.scale (hc (-σ₀))).sub (hsw.scale (hc (1 / b₀)))
  have hU := (h1.scale (hc β₀)).add ((hs.mul hF).scale (hc (1 / b₀)))
  have hJ := ((hL.scale (hc (1 - σ₀))).sub (hψ.scale (hc 2))).add
    (hsw.scale (hc ((σ₀ + 1 / b₀) / b₀)))
  have hm := hℓ.exp
  have hmγ := (hℓ.scale (hc γ₀)).exp
  have hH := (((h1.sub (hm.mul hd)).mul hw).sub ((hm.mul (hψ.mul hψ)).scale (hc σ₀))).sub
    ((hmγ.mul hU).scale hpow) |>.sub (hJ.scale hν)
  exact ⟨by simpa only [tailRhsStep, hslen, Nat.add_sub_cancel, s, one, d, b₀, β₀, σ₀] using hF,
    by simpa only [tailRhsStep, hslen, Nat.add_sub_cancel, s, one, d, b₀, β₀, σ₀, γ₀] using hH⟩

private def tailKappa (p : Parameter) : ℝ :=
  (4 / 5 : ℝ) * (4 / 5) / (2 * p 0 * Real.exp (-p 1))

private theorem tailKappa_inv_smooth : ContDiff ℝ 2 (fun p : Parameter => (tailKappa p)⁻¹) := by
  have he : (fun p : Parameter => (tailKappa p)⁻¹) =
      fun p => (25 / 16 : ℝ) * (2 * p 0 * Real.exp (-p 1)) := by
    funext p
    rw [tailKappa, inv_div, div_eq_mul_inv]
    norm_num
    ring
  rw [he]
  have h0 := parameter_smooth 0
  have h1 := parameter_smooth 1
  fun_prop

attribute [local irreducible] tailRhsStep

private theorem loop_smooth (k n : ℕ) {ℓ ψ w : Parameter → List ℝ}
    (hℓ : SmoothCoefficients ℓ (n + 1)) (hψ : SmoothCoefficients ψ (n + 1))
    (hw : SmoothCoefficients w n) :
    let out := fun p : Parameter =>
      tailPoly.loop (p 0) (p 1) (tailKappa p) k (ℓ p) (ψ p) (w p)
    SmoothCoefficients (fun p => (out p).1) (n + k + 1) ∧
      SmoothCoefficients (fun p => (out p).2.1) (n + k + 1) ∧
      SmoothCoefficients (fun p => (out p).2.2) (n + k) := by
  induction k generalizing n ℓ ψ w with
  | zero => exact ⟨hℓ, hψ, hw⟩
  | succ k ih =>
    let s := (([0, 1] : List ℝ) ++ List.replicate (n - 1) 0).take (n + 1)
    let rhs (p : Parameter) := tailRhsStep (p 0) (p 1) s (ℓ p) (ψ p) (w p ++ [0])
    have hw' : SmoothCoefficients (fun p => w p ++ [0]) (n + 1) :=
      hw.snoc contDiff_const
    obtain ⟨hF, hH⟩ := rhs_smooth n hℓ hψ hw'
    change SmoothCoefficients (fun p => (rhs p).1) (n + 1) at hF
    change SmoothCoefficients (fun p => (rhs p).2) (n + 1) at hH
    let a (p : Parameter) := if n = 0 then (rhs p).2.getD 0 0 else
      (rhs p).2.getD n 0 - ((n - 1 : ℕ) : ℝ) * (w p).getD (n - 1) 0 / tailKappa p
    have ha : ContDiff ℝ 2 a := by
      by_cases hn : n = 0
      · simpa only [a, hn, ↓reduceIte] using hH.getD 0
      · have hk : ContDiff ℝ 2 (fun p : Parameter =>
            ((n - 1 : ℕ) : ℝ) * (w p).getD (n - 1) 0 / tailKappa p) :=
          by simpa only [div_eq_mul_inv] using (contDiff_const.mul (hw.getD (n - 1))).mul tailKappa_inv_smooth
        have he : ContDiff ℝ 2 (fun p : Parameter =>
            (rhs p).2.getD n 0 - ((n - 1 : ℕ) : ℝ) * (w p).getD (n - 1) 0 / tailKappa p) :=
          (hH.getD n).sub hk
        simpa only [a, hn, ↓reduceIte] using he
    have he : ContDiff ℝ 2 (fun p : Parameter => (rhs p).1.getD n 0 / ((n + 1 : ℕ) : ℝ)) :=
      (hF.getD n).div_const _
    have hf := ih (n + 1) (hℓ.snoc he) (hψ.snoc (ha.div_const ((n + 1 : ℕ) : ℝ))) (hw.snoc ha)
    simpa only [tailPoly.loop, hw.length_eq, Nat.add_right_comm n 1 k, Nat.add_assoc, s, rhs, a] using hf

private theorem tailPoly_eq_loop (p : Parameter) (n : ℕ) :
    tailPoly p n = tailPoly.loop (p 0) (p 1) (tailKappa p) (n + 1) [0] [p 2] [] := rfl

theorem tailPoly_coefficients_smooth :
    SmoothCoefficients (fun p : Parameter => (tailPoly p 28).1) 30 ∧
    SmoothCoefficients (fun p : Parameter => (tailPoly p 28).2.1) 30 ∧
    SmoothCoefficients (fun p : Parameter => (tailPoly p 28).2.2) 29 := by
  simpa only [tailPoly_eq_loop] using loop_smooth 29 0
    (SmoothCoefficients.const (α := Parameter) [0])
    (SmoothCoefficients.single (parameter_smooth 2))
    (SmoothCoefficients.const (α := Parameter) [])

end

end ConstantViscosity
