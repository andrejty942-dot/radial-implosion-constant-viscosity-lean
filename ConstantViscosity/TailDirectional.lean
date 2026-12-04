import ConstantViscosity.TailStartBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open RadialImplosion Set

namespace ConstantViscosity.TailStartVerification

open scoped ContDiff

/-- A directional interval encloses the value, the first derivative and
half of the second derivative of a coefficient along a parameter line. -/
def Dir.Holds (A : Dir) (f : ℝ → ℝ) (s : ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ DI.mem (f s) A.x ∧ DI.mem (deriv f s) A.d ∧
    DI.mem (iteratedDeriv 2 f s / 2) A.e

theorem Dir.holds_zero (s : ℝ) : Dir.zero.Holds (fun _ => 0) s := by
  refine ⟨contDiff_const, DI.zero_mem, ?_, ?_⟩ <;>
    simpa [Dir.zero, iteratedDeriv_succ] using DI.zero_mem

theorem Dir.holds_const (q : ℚ) (s : ℝ) : (Dir.const q).Holds (fun _ => (q : ℝ)) s := by
  refine ⟨contDiff_const, DI.ofRat_mem q, ?_, ?_⟩ <;>
    simpa [Dir.const, iteratedDeriv_succ] using DI.zero_mem

theorem Dir.Holds.add {A B : Dir} {f g : ℝ → ℝ} {s : ℝ}
    (hA : A.Holds f s) (hB : B.Holds g s) :
    (A.add B).Holds (fun t => f t + g t) s := by
  obtain ⟨hf, hx, hd, he⟩ := hA
  obtain ⟨hg, hy, hk, hl⟩ := hB
  refine ⟨hf.add hg, DI.add_mem hx hy, ?_, ?_⟩
  · rw [deriv_fun_add ((hf.differentiable (by norm_num)).differentiableAt)
      ((hg.differentiable (by norm_num)).differentiableAt)]
    exact DI.add_mem hd hk
  · rw [iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]
    exact DI.add_mem he hl

theorem Dir.Holds.neg {A : Dir} {f : ℝ → ℝ} {s : ℝ} (h : A.Holds f s) :
    A.neg.Holds (fun t => -f t) s := by
  obtain ⟨hf, hx, hd, he⟩ := h
  refine ⟨hf.neg, DI.neg_mem hx, ?_, ?_⟩
  · have h := (((hf.differentiable (by norm_num)).differentiableAt (x := s)).hasDerivAt.neg).deriv
    change deriv (fun t => -f t) s = -deriv f s at h
    rw [h]
    exact DI.neg_mem hd
  · rw [iteratedDeriv_fun_neg, neg_div]
    exact DI.neg_mem he

theorem Dir.Holds.sub {A B : Dir} {f g : ℝ → ℝ} {s : ℝ}
    (hA : A.Holds f s) (hB : B.Holds g s) :
    (A.sub B).Holds (fun t => f t - g t) s := by
  simpa only [Dir.sub, sub_eq_add_neg] using hA.add hB.neg

theorem Dir.Holds.mul {A B : Dir} {f g : ℝ → ℝ} {s : ℝ}
    (hA : A.Holds f s) (hB : B.Holds g s) :
    (A.mul B).Holds (fun t => f t * g t) s := by
  obtain ⟨hf, hx, hd, he⟩ := hA
  obtain ⟨hg, hy, hk, hl⟩ := hB
  refine ⟨hf.mul hg, DI.mul_mem hx hy, ?_, ?_⟩
  · rw [deriv_fun_mul ((hf.differentiable (by norm_num)).differentiableAt)
      ((hg.differentiable (by norm_num)).differentiableAt), add_comm]
    exact DI.add_mem (DI.mul_mem hx hk) (DI.mul_mem hd hy)
  · have hs : iteratedDeriv 2 (fun t => f t * g t) s / 2 =
        f s * (iteratedDeriv 2 g s / 2) + deriv f s * deriv g s +
          (iteratedDeriv 2 f s / 2) * g s := by
      rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt]
      norm_num [Finset.sum_range_succ, iteratedDeriv_one]
      ring
    rw [hs]
    exact DI.add_mem (DI.add_mem (DI.mul_mem hx hl) (DI.mul_mem hd hk)) (DI.mul_mem he hy)

theorem Dir.Holds.exp {A : Dir} {f : ℝ → ℝ} {s : ℝ}
    (hA : A.Holds f s) (hmax : A.x.absMax ≤ 10 * diScale) :
    A.exp.Holds (fun t => Real.exp (f t)) s := by
  obtain ⟨hf, hx, hd, he⟩ := hA
  have f' : Differentiable ℝ f := hf.differentiable (by norm_num)
  have df' : Differentiable ℝ (deriv f) :=
    (show ContDiff ℝ 1 (deriv f) from hf.deriv').differentiable (by norm_num)
  have h0 := DI.exp_mem_of_absMax hmax hx
  have h1 : deriv (fun t => Real.exp (f t)) = (fun t => Real.exp (f t) * deriv f t) :=
    funext fun _ => deriv_exp f'.differentiableAt
  refine ⟨Real.contDiff_exp.comp hf, h0, ?_, ?_⟩
  · rw [h1]
    exact DI.mul_mem h0 hd
  · have h2 : iteratedDeriv 2 (fun t => Real.exp (f t)) s / 2 =
        Real.exp (f s) * (iteratedDeriv 2 f s / 2 + deriv f s * deriv f s * (1 / 2)) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h1,
        deriv_fun_mul f'.differentiableAt.exp df'.differentiableAt,
        deriv_exp f'.differentiableAt,
        show iteratedDeriv 2 f s = deriv (deriv f) s by rw [show (2 : ℕ) = 1 + 1 from rfl,
          iteratedDeriv_succ, iteratedDeriv_one]]
      ring
    rw [h2]
    exact DI.mul_mem h0 (DI.add_mem he (DI.mul_mem (DI.mul_mem hd hd)
      (by simpa using DI.ofRat_mem (1 / 2))))

private def HoldsList (A : List Dir) (f : ℝ → List ℝ) (s : ℝ) : Prop :=
  (∀ t, (f t).length = A.length) ∧ ∀ k, (A.getD k Dir.zero).Holds (fun t => (f t).getD k 0) s

private theorem holdsList_single {f : ℝ → ℝ} {a : Dir} {s : ℝ} (h : a.Holds f s) :
    HoldsList [a] (fun t => [f t]) s := by
  refine ⟨fun _ => rfl, fun k => ?_⟩
  cases k with
  | zero => simpa [List.getD_eq_getElem?_getD] using h
  | succ k => simpa [List.getD_eq_getElem?_getD] using Dir.holds_zero s

private theorem holdsList_zeros (n : ℕ) (s : ℝ) :
    HoldsList (List.replicate n Dir.zero) (fun _ => List.replicate n 0) s := by
  refine ⟨fun _ => by simp, fun k => ?_⟩
  by_cases hk : k < n <;> simpa [List.getD_eq_getElem?_getD, hk] using Dir.holds_zero s

private theorem HoldsList.append {A B : List Dir} {f g : ℝ → List ℝ} {s : ℝ}
    (hf : HoldsList A f s) (hg : HoldsList B g s) :
    HoldsList (A ++ B) (fun t => f t ++ g t) s := by
  refine ⟨fun t => by simp [hf.1 t, hg.1 t], fun k => ?_⟩
  by_cases hk : k < A.length
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left, hf.1, hk] using hf.2 k
  · have hk' : A.length ≤ k := Nat.le_of_not_gt hk
    simpa [List.getD_eq_getElem?_getD, List.getElem?_append_right, hf.1, hk'] using hg.2 (k - A.length)

private theorem HoldsList.take {A : List Dir} {f : ℝ → List ℝ} {s : ℝ}
    (hf : HoldsList A f s) (n : ℕ) :
    HoldsList (A.take n) (fun t => (f t).take n) s := by
  refine ⟨fun t => by simp [hf.1 t], fun k => ?_⟩
  by_cases hk : k < n
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_take, hk] using hf.2 k
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_take, hk] using Dir.holds_zero s

private theorem HoldsList.map {A : List Dir} {f : ℝ → List ℝ} {s : ℝ}
    {eval : ℝ → ℝ → ℝ} {op : Dir → Dir} (hf : HoldsList A f s)
    (h : ∀ {d : Dir} {g : ℝ → ℝ}, d.Holds g s → (op d).Holds (fun t => eval t (g t)) s) :
    HoldsList (A.map op) (fun t => (f t).map (eval t)) s := by
  refine ⟨fun t => by simp [hf.1 t], fun k => ?_⟩
  by_cases hk : k < A.length
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hf.1, hk] using h (hf.2 k)
  · simpa [List.getD_eq_getElem?_getD, hf.1, hk] using Dir.holds_zero s

private theorem HoldsList.add {A B : List Dir} {f g : ℝ → List ℝ} {s : ℝ}
    (hf : HoldsList A f s) (hg : HoldsList B g s) :
    HoldsList (DAdd A B) (fun t => rpsAdd (f t) (g t)) s := by
  refine ⟨fun t => by simp [DAdd, rpsAdd, hf.1 t, hg.1 t], fun k => ?_⟩
  by_cases hk : k < min A.length B.length
  · have hA := hk.trans_le (min_le_left A.length B.length)
    have hB := hk.trans_le (min_le_right A.length B.length)
    simpa [DAdd, rpsAdd, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
      List.getElem?_eq_getElem, hf.1, hg.1, hA, hB] using (hf.2 k).add (hg.2 k)
  · simpa [DAdd, rpsAdd, List.getD_eq_getElem?_getD, hf.1, hg.1, hk] using Dir.holds_zero s

private theorem HoldsList.neg {A : List Dir} {f : ℝ → List ℝ} {s : ℝ}
    (hf : HoldsList A f s) : HoldsList (DNeg A) (fun t => rpsNeg (f t)) s :=
  hf.map (fun h => h.neg)

private theorem HoldsList.sub {A B : List Dir} {f g : ℝ → List ℝ} {s : ℝ}
    (hf : HoldsList A f s) (hg : HoldsList B g s) :
    HoldsList (DSub A B) (fun t => rpsSub (f t) (g t)) s :=
  hf.add hg.neg

private theorem HoldsList.scale {A : List Dir} {f : ℝ → List ℝ} {s : ℝ}
    {a : Dir} {c : ℝ → ℝ} (hc : a.Holds c s) (hf : HoldsList A f s) :
    HoldsList (DScale a A) (fun t => rpsScale (c t) (f t)) s :=
  hf.map (fun h => hc.mul h)

private theorem holds_sum {s : ℝ} {a : ℕ → Dir} {f : ℕ → ℝ → ℝ}
    (h : ∀ k, (a k).Holds (f k) s) (n : ℕ) :
    ((List.range n).foldl (fun acc k => acc.add (a k)) Dir.zero).Holds
      (fun t => ∑ k ∈ Finset.range n, f k t) s := by
  induction n with
  | zero => simpa using Dir.holds_zero s
  | succ n ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    exact ih.add (h n)

private theorem HoldsList.mul {A B : List Dir} {f g : ℝ → List ℝ} {s : ℝ}
    (hf : HoldsList A f s) (hg : HoldsList B g s) :
    HoldsList (DMul A B) (fun t => rpsMul (f t) (g t)) s := by
  refine ⟨fun t => by simp [DMul, rpsMul, hf.1 t], fun n => ?_⟩
  by_cases hn : n < A.length
  · simpa only [DMul, rpsMul, List.getD_eq_getElem?_getD, List.getElem?_map, hf.1,
      List.getElem?_range hn, Option.map_some, Option.getD_some] using
        holds_sum (fun k => (hf.2 k).mul (hg.2 (n - k))) (n + 1)
  · simpa [DMul, rpsMul, List.getD_eq_getElem?_getD, hf.1, hn] using Dir.holds_zero s

private theorem dirOne_inv : (Dir.const 1).inv = Dir.const 1 := by decide +native

private theorem HoldsList.inv_one {A : List Dir} {f : ℝ → List ℝ} {s : ℝ}
    (hf : HoldsList A f s) (h0 : A.getD 0 Dir.zero = Dir.const 1)
    (h1 : ∀ t, (f t).getD 0 0 = 1) :
    HoldsList (DInv A) (fun t => rpsInv (f t)) s := by
  have hloop (m : ℕ) {G : List Dir} {g : ℝ → List ℝ} (hg : HoldsList G g s) :
      HoldsList (DInv.loop A (Dir.const 1) m G) (fun t => rpsInv.loop (f t) 1 m (g t)) s := by
    induction m generalizing G g with
    | zero => exact hg
    | succ m ih =>
      let n := G.length
      let nSum (k : ℕ) := (A.getD (k + 1) Dir.zero).mul (G.getD (n - (k + 1)) Dir.zero)
      let rSum (t : ℝ) := ∑ k ∈ Finset.range n, (f t).getD (k + 1) 0 * (g t).getD (n - (k + 1)) 0
      have h := holds_sum (a := nSum) (f := fun k t => (f t).getD (k + 1) 0 *
        (g t).getD (n - (k + 1)) 0) (fun k => (hf.2 (k + 1)).mul (hg.2 (n - (k + 1)))) n
      have hnext := h.neg.mul (Dir.holds_const 1 s)
      have hrec (t : ℝ) : ∑ k ∈ Finset.Ico 1 (G.length + 1),
          (f t).getD k 0 * (g t).getD (G.length - k) 0 = rSum t := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp only [rSum, n, Nat.add_sub_cancel, add_comm 1]
      simpa only [DInv.loop, rpsInv.loop, nSum, n, hg.1, hrec, rSum, Rat.cast_one, mul_one, div_one] using
        ih (hg.append (holdsList_single hnext))
  by_cases hn : A.length = 0
  · simp [DInv, rpsInv, hn, hf.1, HoldsList, List.getD_eq_getElem?_getD, Dir.holds_zero]
  · have hOne : (1 : ℝ)⁻¹ = 1 := by norm_num
    simpa only [DInv, rpsInv, hn, ite_false, hf.1, h0, h1, dirOne_inv, hOne, Rat.cast_one] using
      hloop (A.length - 1) (holdsList_single (Dir.holds_const 1 s))

private theorem HoldsList.exp {A : List Dir} {f : ℝ → List ℝ} {s : ℝ}
    (hf : HoldsList A f s) (h0 : (A.getD 0 Dir.zero).x.absMax ≤ 10 * diScale) :
    HoldsList (DExp A) (fun t => rpsExp (f t)) s := by
  have hloop (m : ℕ) {G : List Dir} {g : ℝ → List ℝ} (hg : HoldsList G g s) :
      HoldsList (DExp.loop A m G) (fun t => rpsExp.loop (f t) m (g t)) s := by
    induction m generalizing G g with
    | zero => exact hg
    | succ m ih =>
      let n := G.length
      let nSum (k : ℕ) := ((Dir.const ((k + 1 : ℕ) : ℚ)).mul (A.getD (k + 1) Dir.zero)).mul
        (G.getD (n - (k + 1)) Dir.zero)
      let rSum (t : ℝ) := ∑ k ∈ Finset.range n,
        ((k + 1 : ℕ) : ℝ) * (f t).getD (k + 1) 0 * (g t).getD (n - (k + 1)) 0
      have h := holds_sum (a := nSum) (f := fun k t => ((k + 1 : ℕ) : ℝ) *
        (f t).getD (k + 1) 0 * (g t).getD (n - (k + 1)) 0) (fun k => by
          simpa only [Rat.cast_natCast] using
            ((Dir.holds_const ((k + 1 : ℕ) : ℚ) s).mul (hf.2 (k + 1))).mul (hg.2 (n - (k + 1)))) n
      have hnext := h.mul (Dir.holds_const (1 / (n : ℚ)) s)
      have hrec (t : ℝ) : ∑ k ∈ Finset.Ico 1 (G.length + 1),
          (k : ℝ) * (f t).getD k 0 * (g t).getD (G.length - k) 0 = rSum t := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp only [rSum, n, Nat.add_sub_cancel, add_comm 1]
      simpa only [DExp.loop, rpsExp.loop, nSum, n, hg.1, hrec, rSum, Rat.cast_div, Rat.cast_inv,
        Rat.cast_one, Rat.cast_natCast, div_eq_mul_inv, one_mul] using ih (hg.append (holdsList_single hnext))
  by_cases hn : A.length = 0
  · simp [DExp, rpsExp, hn, hf.1, HoldsList, List.getD_eq_getElem?_getD, Dir.holds_zero]
  · simpa only [DExp, rpsExp, hn, ite_false, hf.1] using
      hloop (A.length - 1) (holdsList_single ((hf.2 0).exp h0))

private theorem holdsList_nil (s : ℝ) : HoldsList [] (fun _ => []) s := by
  refine ⟨fun _ => rfl, fun k => ?_⟩
  simpa only [List.getD_nil] using Dir.holds_zero s

private theorem dir_const_real (s : ℝ) (q : ℚ) (a : ℝ) (h : (q : ℝ) = a) :
    (Dir.const q).Holds (fun _ => a) s := by
  rw [← h]
  exact Dir.holds_const q s

private theorem dir_zero_mul (a : Dir) : Dir.zero.mul a = Dir.zero := by
  simp [Dir.mul, Dir.zero, DI.mul, DI.add, DI.zero]

private theorem dir_mul_zero (a : Dir) : a.mul Dir.zero = Dir.zero := by
  simp [Dir.mul, Dir.zero, DI.mul, DI.add, DI.zero]

private theorem dir_add_zero (a : Dir) : a.add Dir.zero = a := by
  cases a with
  | mk x d e =>
    cases x
    cases d
    cases e
    simp [Dir.add, Dir.zero, DI.add, DI.zero]

private theorem dir_zero_add (a : Dir) : Dir.zero.add a = a := by
  cases a with
  | mk x d e =>
    cases x
    cases d
    cases e
    simp [Dir.add, Dir.zero, DI.add, DI.zero]

private theorem holds_tail_rhs {q : ℝ} {ε logA : ℝ → ℝ} {nu power : Dir}
    (hnu : nu.Holds (fun t => 2 * ε t * Real.exp (-logA t)) q)
    (hpow : power.Holds (fun t => Real.exp (((5 / 3 : ℝ) - 1) * logA t)) q)
    {S L P W : List Dir} {sr lr pr wr : ℝ → List ℝ}
    (hs : HoldsList S sr q) (hl : HoldsList L lr q) (hp : HoldsList P pr q)
    (hw : HoldsList W wr q) (hs_pos : 0 < S.length)
    (hs₀ : S.getD 0 Dir.zero = Dir.zero) (hs₁ : ∀ t, (sr t).getD 0 0 = 0)
    (hl₀ : L.getD 0 Dir.zero = Dir.zero) :
    HoldsList (tailDRhs S L P W nu power).1 (fun t => (tailRhsStep (ε t) (logA t) (sr t) (lr t) (pr t) (wr t)).1) q ∧
    HoldsList (tailDRhs S L P W nu power).2 (fun t => (tailRhsStep (ε t) (logA t) (sr t) (lr t) (pr t) (wr t)).2) q := by
  have hb := dir_const_real q (5 / 4) (1 / (4 / 5)) (by norm_num)
  have hβ := dir_const_real q (3 / 4) (3 / 4) (by norm_num)
  have hσ := dir_const_real q (1 / 4) (1 / 4) (by norm_num)
  have hOne := (holdsList_single (Dir.holds_const 1 q)).append (holdsList_zeros (S.length - 1) q)
  have hOne' : HoldsList (Dir.const 1 :: List.replicate (S.length - 1) Dir.zero)
      (fun t => 1 :: List.replicate ((sr t).length - 1) 0) q := by
    simpa only [hs.1, Rat.cast_one, List.singleton_append] using hOne
  have hsp := hs.mul hp
  have hsw := hs.mul hw
  have hd := hOne'.add (hsp.scale hb)
  have hS0 : S[0] = Dir.zero := by simpa [List.getD_eq_getElem?_getD, hs_pos] using hs₀
  have hmul0 : (DMul S P)[0]? = some Dir.zero := by
    simp [DMul, hs_pos, hS0, List.getD_eq_getElem?_getD, dir_zero_mul, dir_add_zero]
  have hd0 : (DAdd (Dir.const 1 :: List.replicate (S.length - 1) Dir.zero)
      (DScale (Dir.const (5 / 4)) (DMul S P))).getD 0 Dir.zero = Dir.const 1 := by
    simp [DAdd, DScale, List.getD_eq_getElem?_getD, List.getElem?_zipWith, hmul0,
      dir_mul_zero, dir_add_zero]
  have hdr (t : ℝ) : (rpsAdd (1 :: List.replicate ((sr t).length - 1) 0)
      (rpsScale (1 / (4 / 5)) (rpsMul (sr t) (pr t)))).getD 0 0 = 1 := by
    have ht : 0 < (sr t).length := by simpa only [hs.1] using hs_pos
    have h0 : (sr t)[0] = 0 := by
      simpa [List.getD_eq_getElem?_getD, ht] using hs₁ t
    have hm : (rpsMul (sr t) (pr t))[0]? = some 0 := by
      simp [rpsMul, ht, h0, List.getD_eq_getElem?_getD]
    simp [rpsAdd, rpsScale, List.getD_eq_getElem?_getD, List.getElem?_zipWith, hm]
  have hInv := hd.inv_one hd0 hdr
  have hF := (hp.sub (hsw.scale hb)).mul hInv
  have hL := (hp.scale (dir_const_real q (-1 / 4) (-(1 / 4)) (by norm_num))).sub (hsw.scale hb)
  have hU := (hOne'.scale hβ).add ((hs.mul hF).scale hb)
  have hJ := ((hL.scale (dir_const_real q (3 / 4) (1 - 1 / 4) (by norm_num))).sub
    (hp.scale (dir_const_real q 2 2 (by norm_num)))).add
      (hsw.scale (dir_const_real q (15 / 8) ((1 / 4 + 1 / (4 / 5)) / (4 / 5)) (by norm_num)))
  have hlmax : (L.getD 0 Dir.zero).x.absMax ≤ 10 * diScale := by
    rw [hl₀]
    norm_num [Dir.zero, DI.zero, DI.absMax, diScale]
  have hlgmax : ((DScale (Dir.const (5 / 3)) L).getD 0 Dir.zero).x.absMax ≤ 10 * diScale := by
    by_cases h : 0 < L.length
    · have hL0 : L[0] = Dir.zero := by simpa [List.getD_eq_getElem?_getD, h] using hl₀
      simp only [DScale, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem h, hL0, Option.map_some, Option.getD_some, dir_mul_zero]
      norm_num [Dir.zero, DI.zero, DI.absMax, diScale]
    · simp [DScale, List.getD_eq_getElem?_getD, h, Dir.zero, DI.zero, DI.absMax, diScale]
  have hm := hl.exp hlmax
  have hmG := (hl.scale (dir_const_real q (5 / 3) (5 / 3) (by norm_num))).exp hlgmax
  have hH := (((hOne'.sub (hm.mul hd)).mul hw).sub ((hm.mul (hp.mul hp)).scale hσ)).sub
    ((hmG.mul hU).scale hpow)
  have hone (r : List ℝ) : rpsScale 1 r = r := by simp [rpsScale]
  have hcoeff : (2 : ℝ) - 1 / 4 - 3 / 4 = 1 := by norm_num
  exact ⟨by simpa only [tailRhsStep, tailDRhs, hcoeff, hone] using hF,
    by simpa only [tailRhsStep, tailDRhs, hcoeff, hone] using hH.sub (hJ.scale hnu)⟩

private theorem holds_tail_loop {q : ℝ} {ε logA κ : ℝ → ℝ} {nu power κInv : Dir}
    (hnu : nu.Holds (fun t => 2 * ε t * Real.exp (-logA t)) q)
    (hpow : power.Holds (fun t => Real.exp (((5 / 3 : ℝ) - 1) * logA t)) q)
    (hκ : κInv.Holds (fun t => (κ t)⁻¹) q)
    (m : ℕ) {L P W : List Dir} {lr pr wr : ℝ → List ℝ}
    (hl : HoldsList L lr q) (hp : HoldsList P pr q) (hw : HoldsList W wr q)
    (hl_pos : 0 < L.length) (hl_zero : L.getD 0 Dir.zero = Dir.zero) :
    HoldsList (tailDEndpoint.loop nu κInv power m L P W).1
      (fun t => (tailPoly.loop (ε t) (logA t) (κ t) m (lr t) (pr t) (wr t)).1) q ∧
    HoldsList (tailDEndpoint.loop nu κInv power m L P W).2.1
      (fun t => (tailPoly.loop (ε t) (logA t) (κ t) m (lr t) (pr t) (wr t)).2.1) q ∧
    HoldsList (tailDEndpoint.loop nu κInv power m L P W).2.2
      (fun t => (tailPoly.loop (ε t) (logA t) (κ t) m (lr t) (pr t) (wr t)).2.2) q := by
  induction m generalizing L P W lr pr wr with
  | zero => exact ⟨hl, hp, hw⟩
  | succ m ih =>
    let n := W.length
    let S := ([Dir.zero, Dir.const 1] ++ List.replicate (n - 1) Dir.zero).take (n + 1)
    let s (t : ℝ) : List ℝ :=
      (([0, 1] : List ℝ) ++ List.replicate ((wr t).length - 1) 0).take ((wr t).length + 1)
    have hS : HoldsList S s q := by
      simpa only [S, s, hw.1, n, Rat.cast_one, List.append_assoc, List.singleton_append] using
        (((holdsList_single (Dir.holds_zero q)).append
          (holdsList_single (Dir.holds_const 1 q))).append (holdsList_zeros (n - 1) q)).take (n + 1)
    have hSpos : 0 < S.length := by simp [S]
    have hS0 : S.getD 0 Dir.zero = Dir.zero := by simp [S, List.getD_eq_getElem?_getD]
    have hs0 (t : ℝ) : (s t).getD 0 0 = 0 := by
      simp [s, List.getD_eq_getElem?_getD]
    let FH := tailDRhs S L P (W ++ [Dir.zero]) nu power
    let fh (t : ℝ) := tailRhsStep (ε t) (logA t) (s t) (lr t) (pr t) (wr t ++ [0])
    obtain ⟨hF, hH⟩ := holds_tail_rhs hnu hpow hS hl hp
      (hw.append (holdsList_single (Dir.holds_zero q))) hSpos hS0 hs0 hl_zero
    change HoldsList FH.1 (fun t => (fh t).1) q at hF
    change HoldsList FH.2 (fun t => (fh t).2) q at hH
    let wn := if n = 0 then FH.2.getD 0 Dir.zero else
      (FH.2.getD n Dir.zero).sub (((Dir.const ((n - 1 : ℕ) : ℚ)).mul (W.getD (n - 1) Dir.zero)).mul κInv)
    let w (t : ℝ) := if (wr t).length = 0 then (fh t).2.getD 0 0 else
      (fh t).2.getD (wr t).length 0 - (( (wr t).length - 1 : ℕ) : ℝ) *
        (wr t).getD ((wr t).length - 1) 0 / κ t
    have hw' : wn.Holds w q := by
      by_cases hn : n = 0
      · simpa only [wn, w, hw.1, ← show n = W.length from rfl, hn, ite_true] using hH.2 0
      · have hcoef : (Dir.const ((n - 1 : ℕ) : ℚ)).Holds (fun _ => ((n - 1 : ℕ) : ℝ)) q :=
          dir_const_real q _ _ (by norm_num)
        simpa only [wn, w, hw.1, ← show n = W.length from rfl, hn, ite_false, div_eq_mul_inv] using
          (hH.2 n).sub ((hcoef.mul (hw.2 (n - 1))).mul hκ)
    let a := Dir.const (1 / ((n + 1 : ℕ) : ℚ))
    have ha : a.Holds (fun _ => (((n + 1 : ℕ) : ℝ))⁻¹) q :=
      dir_const_real q _ _ (by push_cast; simp [one_div])
    have hNext := hl.append (holdsList_single ((hF.2 n).mul ha))
    have hNextP := hp.append (holdsList_single (hw'.mul ha))
    have hNextW := hw.append (holdsList_single hw')
    have hpos : 0 < (L ++ [(FH.1.getD n Dir.zero).mul a]).length := by simp
    have hzero : (L ++ [(FH.1.getD n Dir.zero).mul a]).getD 0 Dir.zero = Dir.zero := by
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_left hl_pos] using hl_zero
    simpa only [tailDEndpoint.loop, tailPoly.loop, a, n, FH, fh, S, s, wn, w, hw.1, div_eq_mul_inv] using
      ih hNext hNextP hNextW hpos hzero

private theorem evalDirAtH_holds {q : ℝ} {A : List Dir} {f : ℝ → List ℝ}
    (hf : HoldsList A f q) : (evalDirAtH A).Holds (fun t => rpsEval (f t) tailH) q := by
  have h (k : ℕ) : (Dir.const ((1 / 50 : ℚ) ^ k)).Holds (fun _ => tailH ^ k) q :=
    dir_const_real q _ _ (by push_cast; rfl)
  simpa only [evalDirAtH, rpsEval, hf.1] using holds_sum (fun k => (hf.2 k).mul (h k)) A.length

attribute [local irreducible] tailDEndpoint.loop tailPoly.loop

theorem tailDEndpoint_holds {q : ℝ} {p : ℝ → Parameter} {E L B : Dir}
    (he : E.Holds (fun t => p t 0) q) (hl : L.Holds (fun t => p t 1) q)
    (hb : B.Holds (fun t => p t 2) q)
    (hlmax : L.neg.x.absMax ≤ 10 * diScale)
    (hpmax : ((Dir.const (2 / 3)).mul L).x.absMax ≤ 10 * diScale) (j : Fin 3) :
    (tailDEndpoint E L B j).Holds (fun t => polynomialTailStart (p t) j) q := by
  let ν := (Dir.const 2).mul (E.mul L.neg.exp)
  let κInv := (Dir.const (25 / 16)).mul ν
  let pow := ((Dir.const (2 / 3)).mul L).exp
  let κ (t : ℝ) := (4 / 5 : ℝ) * (4 / 5) / (2 * p t 0 * Real.exp (-p t 1))
  have hz : ν.Holds (fun t => 2 * p t 0 * Real.exp (-p t 1)) q := by
    simpa only [ν, mul_assoc, Rat.cast_ofNat] using (Dir.holds_const 2 q).mul (he.mul (hl.neg.exp hlmax))
  have hk : κInv.Holds (fun t => (κ t)⁻¹) q := by
    have hEq : (fun t => (κ t)⁻¹) = fun t =>
        ((25 / 16 : ℚ) : ℝ) * (2 * p t 0 * Real.exp (-p t 1)) := by
      funext t
      dsimp only [κ]
      rw [inv_div, div_eq_mul_inv]
      norm_num
      ring
    rw [hEq]
    exact (Dir.holds_const (25 / 16) q).mul hz
  have hpow : pow.Holds (fun t => Real.exp (((5 / 3 : ℝ) - 1) * p t 1)) q :=
    ((dir_const_real q (2 / 3) ((5 / 3 : ℝ) - 1) (by norm_num)).mul hl).exp hpmax
  obtain ⟨heval, hψ, hW⟩ := holds_tail_loop hz hpow hk 29
    (holdsList_single (Dir.holds_zero q)) (holdsList_single hb) (holdsList_nil q) (by simp) (by rfl)
  have hL := evalDirAtH_holds heval
  have hP := evalDirAtH_holds hψ
  have hw := (evalDirAtH_holds hW).mul (Dir.holds_const (1 / 16) q)
  fin_cases j
  · change ((evalDirAtH (tailDEndpoint.loop ν κInv pow 29 [Dir.zero] [B] []).1).add L).Holds
      (fun t => p t 1 + rpsEval (tailPoly.loop (p t 0) (p t 1) (κ t) 29 [0] [p t 2] []).1 tailH) q
    simpa only [add_comm] using hL.add hl
  · exact hP
  · change ((evalDirAtH (tailDEndpoint.loop ν κInv pow 29 [Dir.zero] [B] []).2.2).mul (Dir.const (1 / 16))).Holds
      (fun t => rpsEval (tailPoly.loop (p t 0) (p t 1) (κ t) 29 [0] [p t 2] []).2.2 tailH / 16) q
    have hdiv (x : ℝ) : x * ((1 / 16 : ℚ) : ℝ) = x / 16 := by norm_num <;> ring
    simpa only [hdiv] using hw

end ConstantViscosity.TailStartVerification
