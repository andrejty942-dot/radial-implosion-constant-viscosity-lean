import RadialImplosionNumeric.TaylorJetEnclosures
import LeanCert.Core.IntervalDyadic
import LeanCert.Core.IntervalRat.Taylor

open LeanCert.Core
open scoped ContDiff

namespace RadialImplosion.Numeric

abbrev TaylorJet := Array IntervalRat

def readJet (J : TaylorJet) (j : ℕ) : IntervalRat :=
  (J[j]?).getD (IntervalRat.singleton 0)

/-- Rounding every stored coefficient to a dyadic grid bounds the size of
the intermediate rationals without losing the real enclosure. -/
def roundJetInterval (I : IntervalRat) : IntervalRat :=
  (IntervalDyadic.ofIntervalRat I (-80)).toIntervalRat

theorem mem_roundJetInterval {v : ℝ} {I : IntervalRat} (hv : v ∈ I) :
    v ∈ roundJetInterval I :=
  IntervalDyadic.mem_toIntervalRat.mp (IntervalDyadic.mem_ofIntervalRat hv (-80))

private def expPointPolynomial (q : ℚ) (coefficients : List ℚ) : IntervalRat :=
  coefficients.foldr (fun c I => roundJetInterval ((IntervalRat.singleton c).add (I.scale q)))
    (IntervalRat.singleton 0)

private theorem mem_expPointPolynomial (q : ℚ) (coefficients : List ℚ) {x : ℝ}
    (hx : x ∈ IntervalRat.evalTaylorSeries coefficients (IntervalRat.singleton q)) :
    x ∈ expPointPolynomial q coefficients := by
  let value := coefficients.foldr (fun c r => c + r * q) 0
  have he : IntervalRat.evalTaylorSeries coefficients (IntervalRat.singleton q) =
      IntervalRat.singleton value := by
    clear hx
    induction coefficients with
    | nil => rfl
    | cons c cs ih =>
      simp only [value, IntervalRat.evalTaylorSeries, List.foldr_cons] at ih ⊢
      rw [ih]
      simp [IntervalRat.singleton, IntervalRat.add, IntervalRat.mul, IntervalRat.min4, IntervalRat.max4]
  have hv : (value : ℝ) ∈ expPointPolynomial q coefficients := by
    clear hx he
    induction coefficients with
    | nil => exact IntervalRat.mem_singleton 0
    | cons c cs ih =>
      simp only [value, List.foldr_cons, Rat.cast_add, Rat.cast_mul, expPointPolynomial] at ih ⊢
      exact mem_roundJetInterval (IntervalRat.mem_add (IntervalRat.mem_singleton c)
        (by simpa only [mul_comm] using IntervalRat.mem_scale q ih))
  rw [he] at hx
  have hx' : x = (value : ℝ) := le_antisymm hx.2 hx.1
  exact hx'.symm ▸ hv

private def expPointReduced (q : ℚ) : IntervalRat :=
  roundJetInterval ((expPointPolynomial q (IntervalRat.expTaylorCoeffs 30)).add
    (IntervalRat.expRemainderBoundComputable (IntervalRat.singleton q) 30))

private theorem mem_expPointReduced (q : ℚ) : Real.exp q ∈ expPointReduced q := by
  let p := ∑ i ∈ Finset.range (30 + 1), (1 / i.factorial : ℝ) * (q : ℝ) ^ i
  have hpoly : p ∈ expPointPolynomial q (IntervalRat.expTaylorCoeffs 30) :=
    mem_expPointPolynomial q _ (IntervalRat.mem_evalTaylorSeries_exp (IntervalRat.mem_singleton q) 30)
  have hrem : Real.exp q - p ∈ IntervalRat.expRemainderBoundComputable (IntervalRat.singleton q) 30 := by
    simpa only [p, IntervalRat.iteratedDeriv_exp_zero] using
      IntervalRat.exp_taylor_remainder_in_interval (IntervalRat.mem_singleton q) 30
  have hs := mem_roundJetInterval (IntervalRat.mem_add hpoly hrem)
  rwa [add_sub_cancel] at hs

/-- Round the Taylor computation at a reduced argument before raising
the enclosure to a power. -/
private def expPointRounded (q : ℚ) : IntervalRat :=
  if q = 0 then IntervalRat.singleton 1 else
    let m : ℕ := 2 ^ (Nat.log2 (Nat.ceil |q| + 1) + 1)
    let base := expPointReduced (q / m)
    roundJetInterval (base.pow m)

private theorem mem_expPointRounded (q : ℚ) : Real.exp q ∈ expPointRounded q := by
  unfold expPointRounded
  split
  · rename_i h
    simpa [h] using (IntervalRat.mem_singleton 1)
  · let m : ℕ := 2 ^ (Nat.log2 (Nat.ceil |q| + 1) + 1)
    let y : ℚ := q / m
    have hm : (m : ℝ) ≠ 0 := by
      have hn : m ≠ 0 := pow_ne_zero _ (by decide)
      exact_mod_cast hn
    have he : (m : ℝ) * (y : ℝ) = (q : ℝ) := by
      rw [mul_comm]
      simp only [y, Rat.cast_div, Rat.cast_natCast, div_mul_cancel₀ _ hm]
    have hp := mem_roundJetInterval (IntervalRat.mem_pow (mem_expPointReduced y) m)
    rw [← Real.exp_nat_mul, he] at hp
    exact hp

def expIntervalRounded (I : IntervalRat) : IntervalRat :=
  let L := expPointRounded I.lo
  if I.lo = I.hi then L else IntervalRat.hull L (expPointRounded I.hi)

theorem mem_expIntervalRounded {x : ℝ} {I : IntervalRat} (hx : x ∈ I) :
    Real.exp x ∈ expIntervalRounded I := by
  unfold expIntervalRounded
  split
  · rename_i h
    have hxeq : x = (I.lo : ℝ) := le_antisymm (by simpa only [h] using hx.2) hx.1
    rw [hxeq]
    exact mem_expPointRounded _
  · have hlo := IntervalRat.mem_hull_left (J := expPointRounded I.hi) (mem_expPointRounded I.lo)
    have hhi := IntervalRat.mem_hull_right (I := expPointRounded I.lo) (mem_expPointRounded I.hi)
    exact ⟨hlo.1.trans (Real.exp_le_exp.mpr hx.1), (Real.exp_le_exp.mpr hx.2).trans hhi.2⟩

def tabulateJet (n : ℕ) (f : ℕ → IntervalRat) : TaylorJet :=
  Array.ofFn fun j : Fin (n + 1) => roundJetInterval (f j)

theorem read_tabulateJet {n j : ℕ} (f : ℕ → IntervalRat) (hj : j ≤ n) :
    readJet (tabulateJet n f) j = roundJetInterval (f j) := by
  have hj' : j < n + 1 := Nat.lt_succ_of_le hj
  simp [readJet, tabulateJet, hj']

/-- Build coefficients in increasing order, retaining the prefix rather
than evaluating the previous coefficients again for every convolution. -/
def buildJet (base : IntervalRat) (next : ℕ → (ℕ → IntervalRat) → IntervalRat) :
    ℕ → TaylorJet
  | 0 => #[roundJetInterval base]
  | n + 1 =>
    let prev := buildJet base next n
    prev.push (roundJetInterval (next n (readJet prev)))

@[simp]
theorem buildJet_size (base : IntervalRat) (next : ℕ → (ℕ → IntervalRat) → IntervalRat)
    (n : ℕ) : (buildJet base next n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [buildJet, ih]

theorem buildJet_encloses (base : IntervalRat) (next : ℕ → (ℕ → IntervalRat) → IntervalRat)
    (c : ℕ → ℝ) (n : ℕ) (h0 : c 0 ∈ base)
    (hstep : ∀ k < n, ∀ J : TaylorJet, (∀ j ≤ k, c j ∈ readJet J j) →
      c (k + 1) ∈ next k (readJet J)) :
    ∀ j ≤ n, c j ∈ readJet (buildJet base next n) j := by
  induction n with
  | zero =>
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simpa [readJet, buildJet] using mem_roundJetInterval h0
  | succ n ih =>
    have hprev := ih (fun k hk => hstep k (hk.trans n.lt_succ_self))
    intro j hj
    have hnew := mem_roundJetInterval (hstep n n.lt_succ_self (buildJet base next n) hprev)
    rw [buildJet, readJet, Array.getElem?_push, buildJet_size]
    by_cases h : j = n + 1
    · subst j
      rw [ite_eq_left rfl]
      exact hnew
    · have hj' : j ≤ n := by omega
      rw [ite_eq_right h]
      exact hprev j hj'

def invertJet (J : TaylorJet) (n : ℕ) : Option TaylorJet :=
  if h : (readJet J 0).containsZero then none else
    let I : IntervalRat.IntervalRatNonzero := ⟨readJet J 0, h⟩
    some (buildJet (IntervalRat.invNonzero I)
      (fun k B => inverseCoefficientBox (readJet J) B I k) n)

theorem invertJet_sound {S : Set ℝ} {x : ℝ} {f : ℝ → ℝ} {n : ℕ} {J K : TaylorJet}
    (hs : UniqueDiffOn ℝ S) (hx : x ∈ S) (hf : ContDiffOn ℝ ∞ f S)
    (hnz : ∀ u ∈ S, f u ≠ 0) (hJ : ∀ j ≤ n, timeCoefficient S x f j ∈ readJet J j)
    (hK : invertJet J n = some K) :
    ∀ j ≤ n, timeCoefficient S x f⁻¹ j ∈ readJet K j := by
  unfold invertJet at hK
  split at hK
  · contradiction
  · rename_i h
    have h0 := hJ 0 (Nat.zero_le n)
    rw [timeCoefficient_zero] at h0
    injection hK with hK
    subst K
    apply buildJet_encloses
    · rw [timeCoefficient_zero]
      exact IntervalRat.mem_invNonzero h0 (hnz x hx)
    · intro k hk B hB
      exact inverseCoefficientBox_sound hs hx hf hnz h0
        (fun j hj => hJ j (by omega)) hB

def expJet (J : TaylorJet) (n : ℕ) : TaylorJet :=
  buildJet (expIntervalRounded (readJet J 0))
    (fun k B => expCoefficientBox (readJet J) B k) n

theorem expJet_sound {S : Set ℝ} {x : ℝ} {f : ℝ → ℝ} {n : ℕ} {J : TaylorJet}
    (hs : UniqueDiffOn ℝ S) (hx : x ∈ S) (hf : ContDiffOn ℝ ∞ f S)
    (hJ : ∀ j ≤ n, timeCoefficient S x f j ∈ readJet J j) :
    ∀ j ≤ n, timeCoefficient S x (fun t => Real.exp (f t)) j ∈ readJet (expJet J n) j := by
  unfold expJet
  have h0 := hJ 0 (Nat.zero_le n)
  rw [timeCoefficient_zero] at h0
  apply buildJet_encloses
  · rw [timeCoefficient_zero]
    exact mem_expIntervalRounded h0
  · intro k hk B hB
    exact expCoefficientBox_sound hs hx hf
      (fun j hj => hJ j (by omega)) hB

end RadialImplosion.Numeric
