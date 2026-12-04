import ConstantViscosity.TailStart
import ConstantViscosity.ReferenceMesh
import RadialImplosionNumeric.TaylorEndpoint
import Mathlib.Analysis.Complex.ExponentialBounds

open LeanCert.Core Metric Set RadialImplosion
open RadialImplosion.Numeric (TaylorJet readJet expressionJet expressionJet_head_eq
  expressionJet_sound expression_contDiffAt residual_le_of_vanishing_jet)
open scoped ContDiff

namespace ConstantViscosity

namespace TailStartVerification

section

def diScale : ℤ := (2 : ℤ) ^ 192

structure DI where
  lo : ℤ
  hi : ℤ
  deriving Repr, DecidableEq, Inhabited

def DI.mem (x : ℝ) (a : DI) : Prop :=
  (a.lo : ℝ) * (2 : ℝ) ^ (-192 : ℤ) ≤ x ∧ x ≤ (a.hi : ℝ) * (2 : ℝ) ^ (-192 : ℤ)

private lemma di_scale_pos : (0 : ℝ) < (2 : ℝ) ^ (-192 : ℤ) := by positivity

private lemma ediv_floor_le (a b : ℤ) (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by
  have h1 : (a / b) * b ≤ a := by
    have hdef : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
    have hmod := Int.emod_nonneg a hb.ne'
    linarith [mul_comm b (a / b)]
  exact_mod_cast h1

private lemma le_ediv_ceil (a b : ℤ) (hb : 0 < b) :
    (a : ℝ) ≤ ((-((-a) / b) : ℤ) : ℝ) * (b : ℝ) := by
  have h1 := ediv_floor_le (-a) b hb
  push_cast at h1 ⊢
  linarith

def DI.zero : DI := ⟨0, 0⟩
def DI.one : DI := ⟨diScale, diScale⟩

lemma DI.zero_mem : DI.mem 0 DI.zero := by
  simp [DI.mem, DI.zero]

lemma DI.one_mem : DI.mem 1 DI.one := by
  simp only [DI.mem, DI.one, diScale]
  constructor <;> norm_num

def DI.ofRat (q : ℚ) : DI :=
  let num := q.num * diScale
  let den := (q.den : ℤ)
  ⟨num / den, -((-num) / den)⟩

lemma DI.ofRat_mem (q : ℚ) : DI.mem (q : ℝ) (DI.ofRat q) := by
  have hden : (0 : ℤ) < (q.den : ℤ) := Int.natCast_pos.mpr q.den_pos
  have hdenR : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast hden
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  have hfl := ediv_floor_le (q.num * diScale) (q.den : ℤ) hden
  have hce := le_ediv_ceil (q.num * diScale) (q.den : ℤ) hden
  have hpow : (diScale : ℝ) * (2 : ℝ) ^ (-192 : ℤ) = 1 := by
    norm_num [diScale]
  simp only [DI.mem, DI.ofRat]
  constructor
  · rw [hq, le_div_iff₀ hdenR]
    calc
      ((q.num * diScale / ↑q.den : ℤ) : ℝ) * (2 : ℝ) ^ (-192 : ℤ) * ↑q.den
          = ((q.num * diScale / ↑q.den : ℤ) : ℝ) * ↑q.den * (2 : ℝ) ^ (-192 : ℤ) := by ring
      _ ≤ ((q.num * diScale : ℤ) : ℝ) * (2 : ℝ) ^ (-192 : ℤ) :=
          mul_le_mul_of_nonneg_right hfl di_scale_pos.le
      _ = (q.num : ℝ) * ((diScale : ℝ) * (2 : ℝ) ^ (-192 : ℤ)) := by push_cast; ring
      _ = (q.num : ℝ) := by rw [hpow, mul_one]
  · rw [hq, div_le_iff₀ hdenR]
    calc
      (q.num : ℝ) = (q.num : ℝ) * ((diScale : ℝ) * (2 : ℝ) ^ (-192 : ℤ)) := by rw [hpow, mul_one]
      _ = ((q.num * diScale : ℤ) : ℝ) * (2 : ℝ) ^ (-192 : ℤ) := by push_cast; ring
      _ ≤ ((-(-(q.num * diScale) / ↑q.den) : ℤ) : ℝ) * ↑q.den * (2 : ℝ) ^ (-192 : ℤ) :=
          mul_le_mul_of_nonneg_right hce di_scale_pos.le
      _ = ((-(-(q.num * diScale) / ↑q.den) : ℤ) : ℝ) * (2 : ℝ) ^ (-192 : ℤ) * ↑q.den := by ring

def DI.add (a b : DI) : DI := ⟨a.lo + b.lo, a.hi + b.hi⟩
def DI.sub (a b : DI) : DI := ⟨a.lo - b.hi, a.hi - b.lo⟩
def DI.neg (a : DI) : DI := ⟨-a.hi, -a.lo⟩

lemma DI.add_mem {x y : ℝ} {a b : DI} (hx : DI.mem x a) (hy : DI.mem y b) :
    DI.mem (x + y) (a.add b) := by
  simp only [DI.mem, DI.add, Int.cast_add, add_mul]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

lemma DI.sub_mem {x y : ℝ} {a b : DI} (hx : DI.mem x a) (hy : DI.mem y b) :
    DI.mem (x - y) (a.sub b) := by
  simp only [DI.mem, DI.sub, Int.cast_sub, sub_mul]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

lemma DI.neg_mem {x : ℝ} {a : DI} (hx : DI.mem x a) :
    DI.mem (-x) a.neg := by
  simp only [DI.mem, DI.neg, Int.cast_neg, neg_mul]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

def DI.mul (a b : DI) : DI :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  let plo := min (min p1 p2) (min p3 p4)
  let phi := max (max p1 p2) (max p3 p4)
  ⟨plo / diScale, -((-phi) / diScale)⟩

private lemma real_interval_mul_bounds {alo ahi blo bhi u v : ℝ}
    (hu : alo ≤ u ∧ u ≤ ahi) (hv : blo ≤ v ∧ v ≤ bhi) :
    min (min (alo * blo) (alo * bhi)) (min (ahi * blo) (ahi * bhi)) ≤ u * v ∧
    u * v ≤ max (max (alo * blo) (alo * bhi)) (max (ahi * blo) (ahi * bhi)) := by
  have h_end (c : ℝ) : min (c * blo) (c * bhi) ≤ c * v ∧ c * v ≤ max (c * blo) (c * bhi) := by
    by_cases hc : 0 ≤ c
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hv.1 hc),
        (mul_le_mul_of_nonneg_left hv.2 hc).trans (le_max_right _ _)⟩
    · have hc' : c ≤ 0 := le_of_not_ge hc
      exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hv.2 hc'),
        (mul_le_mul_of_nonpos_left hv.1 hc').trans (le_max_left _ _)⟩
  have h1 := h_end alo
  have h2 := h_end ahi
  by_cases hv0 : 0 ≤ v
  · exact ⟨(min_le_left _ _).trans (h1.1.trans (mul_le_mul_of_nonneg_right hu.1 hv0)),
      (mul_le_mul_of_nonneg_right hu.2 hv0).trans (h2.2.trans (le_max_right _ _))⟩
  · have hv0' : v ≤ 0 := le_of_not_ge hv0
    exact ⟨(min_le_right _ _).trans (h2.1.trans (mul_le_mul_of_nonpos_right hu.2 hv0')),
      (mul_le_mul_of_nonpos_right hu.1 hv0').trans (h1.2.trans (le_max_left _ _))⟩

lemma DI.mul_mem {x y : ℝ} {a b : DI} (hx : DI.mem x a) (hy : DI.mem y b) :
    DI.mem (x * y) (a.mul b) := by
  have hsc : (0 : ℤ) < diScale := by norm_num [diScale]
  have hscale : (diScale : ℝ) * (2 : ℝ) ^ (-384 : ℤ) = (2 : ℝ) ^ (-192 : ℤ) := by
    rw [diScale, Int.cast_pow, Int.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    norm_num
  let u := x * (2 : ℝ) ^ (192 : ℤ)
  let v := y * (2 : ℝ) ^ (192 : ℤ)
  have hu : (a.lo : ℝ) ≤ u ∧ u ≤ (a.hi : ℝ) := by
    have hp : (2 : ℝ) ^ (-192 : ℤ) * (2 : ℝ) ^ (192 : ℤ) = 1 := by norm_num
    constructor
    · calc (a.lo : ℝ) = (a.lo : ℝ) * (2 : ℝ) ^ (-192 : ℤ) * (2 : ℝ) ^ (192 : ℤ) := by rw [mul_assoc, hp, mul_one]
        _ ≤ u := mul_le_mul_of_nonneg_right hx.1 (by positivity)
    · calc u ≤ (a.hi : ℝ) * (2 : ℝ) ^ (-192 : ℤ) * (2 : ℝ) ^ (192 : ℤ) := mul_le_mul_of_nonneg_right hx.2 (by positivity)
        _ = (a.hi : ℝ) := by rw [mul_assoc, hp, mul_one]
  have hv : (b.lo : ℝ) ≤ v ∧ v ≤ (b.hi : ℝ) := by
    have hp : (2 : ℝ) ^ (-192 : ℤ) * (2 : ℝ) ^ (192 : ℤ) = 1 := by norm_num
    constructor
    · calc (b.lo : ℝ) = (b.lo : ℝ) * (2 : ℝ) ^ (-192 : ℤ) * (2 : ℝ) ^ (192 : ℤ) := by rw [mul_assoc, hp, mul_one]
        _ ≤ v := mul_le_mul_of_nonneg_right hy.1 (by positivity)
    · calc v ≤ (b.hi : ℝ) * (2 : ℝ) ^ (-192 : ℤ) * (2 : ℝ) ^ (192 : ℤ) := mul_le_mul_of_nonneg_right hy.2 (by positivity)
        _ = (b.hi : ℝ) := by rw [mul_assoc, hp, mul_one]
  have hb := real_interval_mul_bounds hu hv
  have hxy : x * y = (u * v) * (2 : ℝ) ^ (-384 : ℤ) := by
    dsimp [u, v]
    have hp : (2 : ℝ) ^ (192 : ℤ) * (2 : ℝ) ^ (192 : ℤ) * (2 : ℝ) ^ (-384 : ℤ) = 1 := by
      rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      norm_num
    calc x * y = (x * y) * ((2 : ℝ) ^ (192 : ℤ) * (2 : ℝ) ^ (192 : ℤ) * (2 : ℝ) ^ (-384 : ℤ)) := by rw [hp, mul_one]
      _ = (x * (2 : ℝ) ^ (192 : ℤ) * (y * (2 : ℝ) ^ (192 : ℤ))) * (2 : ℝ) ^ (-384 : ℤ) := by ring
  let plo := min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))
  let phi := max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))
  have hfl := ediv_floor_le plo diScale hsc
  have hce := le_ediv_ceil phi diScale hsc
  have hplo : (plo : ℝ) ≤ u * v := by simpa only [plo, Int.cast_min, Int.cast_mul] using hb.1
  have hphi : u * v ≤ (phi : ℝ) := by simpa only [phi, Int.cast_max, Int.cast_mul] using hb.2
  simp only [DI.mem, DI.mul]
  constructor
  · calc
      ((plo / diScale : ℤ) : ℝ) * (2 : ℝ) ^ (-192 : ℤ)
          = (((plo / diScale : ℤ) : ℝ) * (diScale : ℝ)) * (2 : ℝ) ^ (-384 : ℤ) := by rw [mul_assoc, hscale]
      _ ≤ (plo : ℝ) * (2 : ℝ) ^ (-384 : ℤ) := mul_le_mul_of_nonneg_right hfl (by positivity)
      _ ≤ (u * v) * (2 : ℝ) ^ (-384 : ℤ) := mul_le_mul_of_nonneg_right hplo (by positivity)
      _ = x * y := hxy.symm
  · calc
      x * y = (u * v) * (2 : ℝ) ^ (-384 : ℤ) := hxy
      _ ≤ (phi : ℝ) * (2 : ℝ) ^ (-384 : ℤ) := mul_le_mul_of_nonneg_right hphi (by positivity)
      _ ≤ ((-((-phi) / diScale) : ℤ) : ℝ) * (diScale : ℝ) * (2 : ℝ) ^ (-384 : ℤ) :=
          mul_le_mul_of_nonneg_right hce (by positivity)
      _ = ((-((-phi) / diScale) : ℤ) : ℝ) * (2 : ℝ) ^ (-192 : ℤ) := by rw [mul_assoc, hscale]

def DI.inv (a : DI) : DI :=
  let num := diScale * diScale
  ⟨num / a.hi, -((-num) / a.lo)⟩

private lemma DI.inv_mem {x : ℝ} {a : DI} (ha : 0 < a.lo) (hx : DI.mem x a) :
    DI.mem x⁻¹ a.inv := by
  have hlo : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast ha
  have hhi : (0 : ℤ) < a.hi := by
    have : (a.lo : ℝ) * (2 : ℝ) ^ (-192 : ℤ) ≤ (a.hi : ℝ) * (2 : ℝ) ^ (-192 : ℤ) := hx.1.trans hx.2
    exact_mod_cast hlo.trans_le (le_of_mul_le_mul_right this di_scale_pos)
  have hhiR : (0 : ℝ) < (a.hi : ℝ) := by exact_mod_cast hhi
  have hxpos : 0 < x := lt_of_lt_of_le (mul_pos hlo di_scale_pos) hx.1
  have hfl := ediv_floor_le (diScale * diScale) a.hi hhi
  have hce := le_ediv_ceil (diScale * diScale) a.lo ha
  have hpow : (diScale : ℝ) * (2 : ℝ) ^ (-192 : ℤ) = 1 := by norm_num [diScale]
  simp only [DI.mem, DI.inv]
  constructor
  · have h1 : ((diScale * diScale / a.hi : ℤ) : ℝ) * (2 : ℝ) ^ (-192 : ℤ) ≤ (a.hi : ℝ)⁻¹ * (2 : ℝ) ^ (192 : ℤ) := by
      rw [mul_comm ((a.hi : ℝ)⁻¹), ← div_eq_mul_inv, le_div_iff₀ hhiR]
      calc
        ((diScale * diScale / a.hi : ℤ) : ℝ) * (2 : ℝ) ^ (-192 : ℤ) * (a.hi : ℝ)
            = ((diScale * diScale / a.hi : ℤ) : ℝ) * (a.hi : ℝ) * (2 : ℝ) ^ (-192 : ℤ) := by ring
        _ ≤ ((diScale * diScale : ℤ) : ℝ) * (2 : ℝ) ^ (-192 : ℤ) :=
            mul_le_mul_of_nonneg_right hfl di_scale_pos.le
        _ = (diScale : ℝ) * ((diScale : ℝ) * (2 : ℝ) ^ (-192 : ℤ)) := by push_cast; ring
        _ = (2 : ℝ) ^ (192 : ℤ) := by rw [hpow, mul_one]; norm_num [diScale]
    have h2 : (a.hi : ℝ)⁻¹ * (2 : ℝ) ^ (192 : ℤ) ≤ x⁻¹ := by
      rw [show (a.hi : ℝ)⁻¹ * (2 : ℝ) ^ (192 : ℤ) = ((a.hi : ℝ) * (2 : ℝ) ^ (-192 : ℤ))⁻¹ by
        rw [mul_inv, zpow_neg, inv_inv, mul_comm]]
      exact inv_anti₀ hxpos hx.2
    exact h1.trans h2
  · have h1 : x⁻¹ ≤ (a.lo : ℝ)⁻¹ * (2 : ℝ) ^ (192 : ℤ) := by
      rw [show (a.lo : ℝ)⁻¹ * (2 : ℝ) ^ (192 : ℤ) = ((a.lo : ℝ) * (2 : ℝ) ^ (-192 : ℤ))⁻¹ by
        rw [mul_inv, zpow_neg, inv_inv, mul_comm]]
      exact (inv_le_inv₀ hxpos (mul_pos hlo di_scale_pos)).mpr hx.1
    have h2 : (a.lo : ℝ)⁻¹ * (2 : ℝ) ^ (192 : ℤ) ≤ ((-(-(diScale * diScale) / a.lo) : ℤ) : ℝ) * (2 : ℝ) ^ (-192 : ℤ) := by
      rw [mul_comm ((a.lo : ℝ)⁻¹), ← div_eq_mul_inv, div_le_iff₀ hlo]
      calc
        (2 : ℝ) ^ (192 : ℤ) = (diScale : ℝ) * ((diScale : ℝ) * (2 : ℝ) ^ (-192 : ℤ)) := by
            rw [hpow, mul_one]; norm_num [diScale]
        _ = ((diScale * diScale : ℤ) : ℝ) * (2 : ℝ) ^ (-192 : ℤ) := by push_cast; ring
        _ ≤ ((-(-(diScale * diScale) / a.lo) : ℤ) : ℝ) * (a.lo : ℝ) * (2 : ℝ) ^ (-192 : ℤ) :=
            mul_le_mul_of_nonneg_right hce di_scale_pos.le
        _ = ((-(-(diScale * diScale) / a.lo) : ℤ) : ℝ) * (2 : ℝ) ^ (-192 : ℤ) * (a.lo : ℝ) := by ring
    exact h1.trans h2

def DI.absMax (a : DI) : ℤ := max (abs a.lo) (abs a.hi)

lemma DI.abs_le_absMax {x : ℝ} {a : DI} (hx : DI.mem x a) :
    |x| ≤ (a.absMax : ℝ) * (2 : ℝ) ^ (-192 : ℤ) := by
  rw [abs_le]
  have h1 : -(a.absMax : ℝ) ≤ (a.lo : ℝ) := by
    have : -(abs a.lo) ≤ a.lo := neg_abs_le _
    have : (abs a.lo : ℤ) ≤ a.absMax := le_max_left _ _
    exact_mod_cast (by linarith : -(a.absMax) ≤ a.lo)
  have h2 : (a.hi : ℝ) ≤ (a.absMax : ℝ) := by
    have : a.hi ≤ abs a.hi := le_abs_self _
    have : (abs a.hi : ℤ) ≤ a.absMax := le_max_right _ _
    exact_mod_cast (by linarith : a.hi ≤ a.absMax)
  constructor
  · have hmul : (-(a.absMax : ℝ)) * (2 : ℝ) ^ (-192 : ℤ) ≤ (a.lo : ℝ) * (2 : ℝ) ^ (-192 : ℤ) :=
      mul_le_mul_of_nonneg_right h1 di_scale_pos.le
    rw [neg_mul] at hmul
    exact hmul.trans hx.1
  · exact hx.2.trans (mul_le_mul_of_nonneg_right h2 di_scale_pos.le)

private def DI.hull (a b : DI) : DI := ⟨min a.lo b.lo, max a.hi b.hi⟩

private lemma DI.hull_mem_left {x : ℝ} {a b : DI} (hx : DI.mem x a) : DI.mem x (a.hull b) :=
  ⟨(mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left a.lo b.lo) di_scale_pos.le).trans hx.1,
   hx.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left a.hi b.hi) di_scale_pos.le)⟩

private lemma DI.hull_mem_right {x : ℝ} {a b : DI} (hx : DI.mem x b) : DI.mem x (a.hull b) :=
  ⟨(mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right a.lo b.lo) di_scale_pos.le).trans hx.1,
   hx.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right a.hi b.hi) di_scale_pos.le)⟩

/-- Compute `exp(m * 2^(-192))` by halving 6 times (`|y| < 1/6`), 36 Taylor terms, and squaring 6 times.
Valid for `|m * 2^(-192)| ≤ 10`. -/
private def diExpPoint (m : ℤ) : DI :=
  let y : DI := ⟨m / 64, -((-m) / 64)⟩
  let rec taylor : ℕ → DI → DI → DI
    | 0, _, acc => acc
    | k + 1, term, acc =>
      let idx := 35 - k
      let nextTerm := (term.mul y).mul (DI.ofRat (1 / (idx : ℚ)))
      taylor k nextTerm (acc.add nextTerm)
  let s0 := taylor 35 DI.one DI.one
  -- Remainder on |y| ≤ 1/6 for 36 terms is < 2^(-220) < 2^(-191)
  let s := s0.add ⟨-2, 2⟩
  let s1 := s.mul s
  let s2 := s1.mul s1
  let s3 := s2.mul s2
  let s4 := s3.mul s3
  let s5 := s4.mul s4
  s5.mul s5

def DI.exp (a : DI) : DI :=
  let lo := diExpPoint a.lo
  let hi := diExpPoint a.hi
  ⟨lo.lo, hi.hi⟩

private lemma diExpPoint_mem {m : ℤ} (hm : |(m : ℝ) * (2 : ℝ) ^ (-192 : ℤ)| ≤ 10) :
    DI.mem (Real.exp ((m : ℝ) * (2 : ℝ) ^ (-192 : ℤ))) (diExpPoint m) := by
  let x : ℝ := (m : ℝ) * (2 : ℝ) ^ (-192 : ℤ)
  let yVal : ℝ := x / 64
  have hy_mem : DI.mem yVal ⟨m / 64, -((-m) / 64)⟩ := by
    have hfl := ediv_floor_le m 64 (by norm_num)
    have hce := le_ediv_ceil m 64 (by norm_num)
    simp only [DI.mem, yVal, x]
    constructor
    · calc ((m / 64 : ℤ) : ℝ) * (2 : ℝ) ^ (-192 : ℤ)
          = ((m / 64 : ℤ) : ℝ) * (64 : ℝ) * ((2 : ℝ) ^ (-192 : ℤ) / 64) := by ring
        _ ≤ (m : ℝ) * ((2 : ℝ) ^ (-192 : ℤ) / 64) := mul_le_mul_of_nonneg_right hfl (by positivity)
        _ = (m : ℝ) * (2 : ℝ) ^ (-192 : ℤ) / 64 := by ring
    · calc (m : ℝ) * (2 : ℝ) ^ (-192 : ℤ) / 64
          = (m : ℝ) * ((2 : ℝ) ^ (-192 : ℤ) / 64) := by ring
        _ ≤ ((-((-m) / 64) : ℤ) : ℝ) * (64 : ℝ) * ((2 : ℝ) ^ (-192 : ℤ) / 64) :=
            mul_le_mul_of_nonneg_right hce (by positivity)
        _ = ((-((-m) / 64) : ℤ) : ℝ) * (2 : ℝ) ^ (-192 : ℤ) := by ring
  have htaylor : ∀ (k : ℕ) (hk : k ≤ 35) (term acc : DI),
      DI.mem (yVal ^ (35 - k) / ((35 - k).factorial : ℝ)) term →
      DI.mem (∑ j ∈ Finset.range (36 - k), yVal ^ j / (j.factorial : ℝ)) acc →
      DI.mem (∑ j ∈ Finset.range 36, yVal ^ j / (j.factorial : ℝ))
        (diExpPoint.taylor ⟨m / 64, -((-m) / 64)⟩ k term acc) := by
    intro k
    induction k with
    | zero =>
      intro _ term acc _ hacc
      simpa [diExpPoint.taylor] using hacc
    | succ k ih =>
      intro hk term acc hterm hacc
      have hidx : 35 - k = (35 - (k + 1)) + 1 := by omega
      have hnext_eq : yVal ^ (35 - k) / ((35 - k).factorial : ℝ) =
          (yVal ^ (35 - (k + 1)) / ((35 - (k + 1)).factorial : ℝ) * yVal) *
            ((1 / ((35 - k : ℕ) : ℚ) : ℚ) : ℝ) := by
        rw [hidx, pow_succ, Nat.factorial_succ]
        push_cast
        have hne : ((35 - (k + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      have hterm' : DI.mem (yVal ^ (35 - k) / ((35 - k).factorial : ℝ))
          ((term.mul ⟨m / 64, -((-m) / 64)⟩).mul (DI.ofRat (1 / ((35 - k : ℕ) : ℚ)))) := by
        rw [hnext_eq]
        exact DI.mul_mem (DI.mul_mem hterm hy_mem) (DI.ofRat_mem _)
      have hsum_eq : ∑ j ∈ Finset.range (36 - k), yVal ^ j / (j.factorial : ℝ) =
          ∑ j ∈ Finset.range (36 - (k + 1)), yVal ^ j / (j.factorial : ℝ) +
            yVal ^ (35 - k) / ((35 - k).factorial : ℝ) := by
        rw [show 36 - k = (36 - (k + 1)) + 1 by omega, Finset.sum_range_succ,
          show 36 - (k + 1) = 35 - k by omega]
      have hacc' : DI.mem (∑ j ∈ Finset.range (36 - k), yVal ^ j / (j.factorial : ℝ))
          (acc.add ((term.mul ⟨m / 64, -((-m) / 64)⟩).mul (DI.ofRat (1 / ((35 - k : ℕ) : ℚ))))) := by
        rw [hsum_eq]
        exact DI.add_mem hacc hterm'
      exact ih (by omega) _ _ hterm' hacc'
  have hs0 : DI.mem (∑ j ∈ Finset.range 36, yVal ^ j / (j.factorial : ℝ))
      (diExpPoint.taylor ⟨m / 64, -((-m) / 64)⟩ 35 DI.one DI.one) :=
    htaylor 35 le_rfl DI.one DI.one (by simpa using DI.one_mem) (by simpa using DI.one_mem)
  have hy_le : |yVal| ≤ 1 := by
    have : |yVal| ≤ 10 / 64 := by
      dsimp [yVal, x]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
      exact div_le_div_of_nonneg_right hm (by norm_num)
    linarith
  have hrem := Real.exp_bound hy_le (by norm_num : 0 < 36)
  have hrem_le : |Real.exp yVal - ∑ j ∈ Finset.range 36, yVal ^ j / (j.factorial : ℝ)| ≤
      2 * (2 : ℝ) ^ (-192 : ℤ) := by
    have hy16 : |yVal| ≤ 1 / 6 := by
      dsimp [yVal, x]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
      calc |↑m * (2 : ℝ) ^ (-192 : ℤ)| / 64 ≤ 10 / 64 := div_le_div_of_nonneg_right hm (by norm_num)
        _ ≤ 1 / 6 := by norm_num
    have hpow : |yVal| ^ 36 ≤ (1 / 6 : ℝ) ^ 36 := pow_le_pow_left₀ (abs_nonneg _) hy16 36
    refine hrem.trans ?_
    calc
      |yVal| ^ 36 * ((↑(Nat.succ 36) : ℝ) / ((Nat.factorial 36 : ℝ) * ↑36))
          ≤ (1 / 6 : ℝ) ^ 36 * ((↑(Nat.succ 36) : ℝ) / ((Nat.factorial 36 : ℝ) * ↑36)) := by
            gcongr
      _ ≤ 2 * (2 : ℝ) ^ (-192 : ℤ) := by norm_num [Nat.factorial]
  have hs_mem : DI.mem (Real.exp yVal)
      ((diExpPoint.taylor ⟨m / 64, -((-m) / 64)⟩ 35 DI.one DI.one).add ⟨-2, 2⟩) := by
    have hdiff : DI.mem (Real.exp yVal - ∑ j ∈ Finset.range 36, yVal ^ j / (j.factorial : ℝ)) ⟨-2, 2⟩ := by
      simp only [DI.mem, Int.cast_neg, Int.cast_ofNat, neg_mul]
      exact abs_le.mp hrem_le
    rw [show Real.exp yVal = (∑ j ∈ Finset.range 36, yVal ^ j / (j.factorial : ℝ)) +
        (Real.exp yVal - ∑ j ∈ Finset.range 36, yVal ^ j / (j.factorial : ℝ)) by ring]
    exact DI.add_mem hs0 hdiff
  have h2exp (u : ℝ) : Real.exp u * Real.exp u = Real.exp (2 * u) := by
    rw [← Real.exp_add, two_mul]
  have hs1 := DI.mul_mem hs_mem hs_mem; rw [h2exp] at hs1
  have hs2 := DI.mul_mem hs1 hs1; rw [h2exp] at hs2
  have hs3 := DI.mul_mem hs2 hs2; rw [h2exp] at hs3
  have hs4 := DI.mul_mem hs3 hs3; rw [h2exp] at hs4
  have hs5 := DI.mul_mem hs4 hs4; rw [h2exp] at hs5
  have hs6 := DI.mul_mem hs5 hs5; rw [h2exp] at hs6
  have hexp_eq : 2 * (2 * (2 * (2 * (2 * (2 * yVal))))) = x := by
    dsimp [yVal]; ring
  rw [hexp_eq] at hs6
  exact hs6

private lemma DI.exp_mem {x : ℝ} {a : DI}
    (hlo : |(a.lo : ℝ) * (2 : ℝ) ^ (-192 : ℤ)| ≤ 10)
    (hhi : |(a.hi : ℝ) * (2 : ℝ) ^ (-192 : ℤ)| ≤ 10)
    (hx : DI.mem x a) : DI.mem (Real.exp x) a.exp := by
  have h1 := diExpPoint_mem hlo
  have h2 := diExpPoint_mem hhi
  exact ⟨h1.1.trans (Real.exp_le_exp.mpr hx.1), (Real.exp_le_exp.mpr hx.2).trans h2.2⟩

private def diBox (c r : ℚ) : DI :=
  (DI.ofRat c).add (DI.ofRat r).neg |>.hull ((DI.ofRat c).add (DI.ofRat r))

def diBox' (c r : ℚ) : DI :=
  ⟨(DI.ofRat (c - r)).lo, (DI.ofRat (c + r)).hi⟩

-- J (normalized Taylor jets of order N+1)
private def JAdd (a b : List DI) : List DI :=
  List.zipWith DI.add a b

private def JNeg (a : List DI) : List DI :=
  a.map DI.neg

private def JSub (a b : List DI) : List DI :=
  JAdd a (JNeg b)

private def JScale (c : DI) (a : List DI) : List DI :=
  a.map (c.mul ·)

private def JMul (a b : List DI) : List DI :=
  (List.range a.length).map fun n =>
    (List.range (n + 1)).foldl (fun acc k => acc.add ((a.getD k DI.zero).mul (b.getD (n - k) DI.zero))) DI.zero

private def JInv (a : List DI) : List DI :=
  let a0 := a.getD 0 DI.zero
  let a0inv := a0.inv
  let rec loop : ℕ → List DI → List DI
    | 0, acc => acc
    | m + 1, acc =>
      let n := acc.length
      let s := (List.range n).foldl (fun accS k' =>
        let k := k' + 1
        accS.add ((a.getD k DI.zero).mul (acc.getD (n - k) DI.zero))) DI.zero
      loop m (acc ++ [(s.neg).mul a0inv])
  if a.length = 0 then [] else loop (a.length - 1) [a0inv]

private def JExp (a : List DI) : List DI :=
  let e0 := (a.getD 0 DI.zero).exp
  let rec loop : ℕ → List DI → List DI
    | 0, acc => acc
    | m + 1, acc =>
      let n := acc.length
      let s := (List.range n).foldl (fun accS (k' : ℕ) =>
        let k : ℕ := k' + 1
        accS.add (((DI.ofRat (k : ℚ)).mul (a.getD k DI.zero)).mul (acc.getD (n - k) DI.zero))) DI.zero
      loop m (acc ++ [s.mul (DI.ofRat (1 / (n : ℚ)))])
  if a.length = 0 then [] else loop (a.length - 1) [e0]

private lemma JInv_loop_length (a : List DI) (a0inv : DI) :
    ∀ m acc, (JInv.loop a a0inv m acc).length = acc.length + m := by
  intro m
  induction m with
  | zero => intro acc; simp [JInv.loop]
  | succ m ih =>
    intro acc
    simp only [JInv.loop]
    rw [ih, List.length_append]
    simp
    omega

private lemma JInv_length (a : List DI) : (JInv a).length = a.length := by
  by_cases h : a.length = 0
  · simp [JInv, h]
  · cases hlen : a.length with
    | zero => contradiction
    | succ m => simp [JInv, hlen, JInv_loop_length, Nat.add_comm]

private lemma JExp_loop_length (a : List DI) :
    ∀ m acc, (JExp.loop a m acc).length = acc.length + m := by
  intro m
  induction m with
  | zero => intro acc; simp [JExp.loop]
  | succ m ih =>
    intro acc
    simp only [JExp.loop]
    rw [ih, List.length_append]
    simp
    omega

private lemma JExp_length (a : List DI) : (JExp a).length = a.length := by
  by_cases h : a.length = 0
  · simp [JExp, h]
  · cases hlen : a.length with
    | zero => contradiction
    | succ m => simp [JExp, hlen, JExp_loop_length, Nat.add_comm]

private def tailJRhs (s l p w : List DI) (nu power : DI) : List DI × List DI :=
  let b0inv := DI.ofRat (5 / 4)
  let beta0 := DI.ofRat (3 / 4)
  let sigma0 := DI.ofRat (1 / 4)
  let gamma0 := DI.ofRat (5 / 3)
  let one := DI.one :: List.replicate (s.length - 1) DI.zero
  let d := JAdd one (JScale b0inv (JMul s p))
  let F := JMul (JSub (JScale (DI.ofRat 1) p) (JScale b0inv (JMul s w))) (JInv d)
  let L := JSub (JScale (DI.ofRat (-1 / 4)) p) (JScale b0inv (JMul s w))
  let U := JAdd (JScale beta0 one) (JScale b0inv (JMul s F))
  let visc := JAdd (JSub (JScale (DI.ofRat (3 / 4)) L) (JScale (DI.ofRat 2) p))
    (JScale (DI.ofRat (15 / 8)) (JMul s w))
  let m := JExp l
  let mGamma := JExp (JScale gamma0 l)
  let H := JSub (JSub (JSub (JMul (JSub one (JMul m d)) w)
    (JScale sigma0 (JMul m (JMul p p))))
    (JScale power (JMul mGamma U)))
    (JScale nu visc)
  (F, H)

private def tailJPoly (epsilon logA B : DI) (N : ℕ) :
    (List DI × List DI × List DI) × (DI × DI × DI) :=
  let nu := (DI.ofRat 2).mul (epsilon.mul logA.neg.exp)
  let kappa := (DI.ofRat (16 / 25)).mul nu.inv
  let power := ((DI.ofRat (2 / 3)).mul logA).exp
  let rec loop : ℕ → List DI → List DI → List DI → List DI × List DI × List DI
    | 0, ell, psi, W => (ell, psi, W)
    | m + 1, ell, psi, W =>
      let n := W.length
      let s := ([DI.zero, DI.one] ++ List.replicate (n - 1) DI.zero).take (n + 1)
      let (F, H) := tailJRhs s ell psi (W ++ [DI.zero]) nu power
      let wn := if n = 0 then H.getD 0 DI.zero else
        (H.getD n DI.zero).sub (((DI.ofRat ((n - 1 : ℕ) : ℚ)).mul (W.getD (n - 1) DI.zero)).mul kappa.inv)
      loop m (ell ++ [(F.getD n DI.zero).mul (DI.ofRat (1 / ((n + 1 : ℕ) : ℚ)))])
        (psi ++ [wn.mul (DI.ofRat (1 / ((n + 1 : ℕ) : ℚ)))])
        (W ++ [wn])
  (loop (N + 1) [DI.zero] [B] [], (nu, power, kappa))

private def jDiff (c : List DI) : List DI :=
  (List.range (c.length - 1)).map fun k => (DI.ofRat ((k + 1 : ℕ) : ℚ)).mul (c.getD (k + 1) DI.zero)

private def jAt (c : List DI) (x : DI) (n : ℕ) : List DI :=
  let rec pows : ℕ → List DI → List DI
    | 0, acc => acc
    | m + 1, acc => pows m (acc ++ [(acc.getD (acc.length - 1) DI.zero).mul x])
  let t := pows c.length [DI.one]
  (List.range (n + 1)).map fun i =>
    (List.range (c.length - i)).foldl (fun acc k' =>
      let k := i + k'
      acc.add (((DI.ofRat ((Nat.choose k i : ℕ) : ℚ)).mul (c.getD k DI.zero)).mul (t.getD (k - i) DI.zero)))
      DI.zero

private def diPow (x : DI) : ℕ → DI
  | 0 => DI.one
  | n + 1 => (diPow x n).mul x

private lemma log_one_add_quadratic (x : ℝ) (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / (2 * (1 + x)) := by
  let g : ℝ → ℝ := fun t => t - t ^ 2 / (2 * (1 + t)) - Real.log (1 + t)
  have hg_cont : ContinuousOn g (Icc 0 x) := by
    dsimp [g]
    have harg : ContinuousOn (fun t : ℝ => 1 + t) (Icc 0 x) :=
      continuousOn_const.add continuousOn_id
    have hpos : ∀ t ∈ Icc (0 : ℝ) x, 0 < 1 + t := by
      intro t ht
      linarith [ht.1]
    have hfrac : ContinuousOn (fun t : ℝ => t ^ 2 / (2 * (1 + t))) (Icc 0 x) := by
      apply ContinuousOn.div (continuousOn_id.pow 2) (continuousOn_const.mul harg)
      intro t ht
      exact ne_of_gt (mul_pos (by norm_num) (hpos t ht))
    have hlog : ContinuousOn (fun t : ℝ => Real.log (1 + t)) (Icc 0 x) := by
      exact Real.continuousOn_log.comp (by fun_prop) (by
        intro t ht
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [hpos t ht])
    exact continuousOn_id.sub hfrac |>.sub hlog
  have hg_diff : DifferentiableOn ℝ g (interior (Icc 0 x)) := by
    intro t ht
    have ht0 : 0 ≤ t := (interior_subset ht).1
    dsimp [g]
    fun_prop (disch := positivity)
  have hg_deriv : ∀ t ∈ interior (Icc 0 x), 0 ≤ deriv g t := by
    intro t ht
    have ht0 : 0 ≤ t := (interior_subset ht).1
    have hlin : HasDerivAt (fun u : ℝ => 1 + u) 1 t :=
      (hasDerivAt_id t).const_add 1
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have hden : HasDerivAt (fun u : ℝ => 2 * (1 + u)) 2 t := by
      simpa using hlin.const_mul 2
    have hfrac : HasDerivAt (fun u : ℝ => u ^ 2 / (2 * (1 + u)))
        ((2 * t * (2 * (1 + t)) - t ^ 2 * 2) / (2 * (1 + t)) ^ 2) t :=
      hsq.div hden (by positivity)
    have hlog : HasDerivAt (fun u : ℝ => Real.log (1 + u)) ((1 + t)⁻¹) t := by
      simpa [div_eq_mul_inv] using hlin.log (by positivity)
    have hderiv := (hasDerivAt_id t).sub hfrac |>.sub hlog
    have hderivG : HasDerivAt g
        (1 - (2 * t * (2 * (1 + t)) - t ^ 2 * 2) / (2 * (1 + t)) ^ 2 - (1 + t)⁻¹) t := by
      have hfun : (id - (fun u : ℝ => u ^ 2 / (2 * (1 + u))) -
          (fun u : ℝ => Real.log (1 + u))) = g := by
        ext u
        simp [g]
      rw [hfun] at hderiv
      exact hderiv
    have heq : deriv g t = t ^ 2 / (2 * (1 + t) ^ 2) := by
      calc
        deriv g t = 1 -
            ((2 * t * (2 * (1 + t)) - t ^ 2 * 2) / (2 * (1 + t)) ^ 2) - (1 + t)⁻¹ := by
              exact hderivG.deriv
        _ = t ^ 2 / (2 * (1 + t) ^ 2) := by field_simp; ring
    rw [heq]
    positivity
  have hmono : MonotoneOn g (Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hg_cont hg_diff hg_deriv
  have h := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simpa [g] using h

private lemma neg_log_le_quadratic {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) :
    -Real.log d ≤ (1 - d) + (1 - d) ^ 2 / (2 * d) := by
  let x := (1 - d) / d
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hd1) hd0.le
  have hlog := log_one_add_quadratic x hx
  have h1x : 1 + x = d⁻¹ := by
    dsimp [x]
    field_simp
    ring
  rw [h1x, Real.log_inv] at hlog
  have heq : x - x ^ 2 / (2 * d⁻¹) =
      (1 - d) + (1 - d) ^ 2 / (2 * d) := by
    dsimp [x]
    field_simp
    ring
  rw [heq] at hlog
  exact hlog

private def checkTailBox : Bool :=
  let r : ℚ := 1 / 100000000
  let eps := diBox' (5387308100335 / 10000000000000) r
  let logA := diBox' (4134811022358 / 1000000000000) r
  let B := diBox' (-3403912974102 / 1000000000000) r
  let h := DI.ofRat (1 / 50)
  let N := 28
  let ((ell, psi, W), (nu, power, kappa)) := tailJPoly eps logA B N
  let span : DI := ⟨0, h.hi⟩
  let s := [span, DI.one] ++ List.replicate N DI.zero
  let l := jAt ell span (N + 1)
  let p := jAt psi span (N + 1)
  let w := jAt W span (N + 1)
  let (F, H) := tailJRhs s l p w nu power
  let r_mass := (JSub (jAt (jDiff ell) span (N + 1)) F).getLast!
  let r_mom := (JSub (JAdd (JScale kappa.inv (JMul s (JMul s (jAt (jDiff W) span (N + 1))))) w) H).getLast!
  let factor := diPow h (N + 1)
  let em := (factor.mul r_mass).absMax
  let ew := (factor.mul r_mom).absMax
  -- Tube of radius 1 around W_seed
  let wr := (w.getD 0 DI.zero).add ⟨-diScale, diScale⟩
  let pr := B.add (span.mul wr)
  let b0inv := DI.ofRat (5 / 4)
  let beta0 := DI.ofRat (3 / 4)
  let sigma0 := DI.ofRat (1 / 4)
  let gamma0 := DI.ofRat (5 / 3)
  let d := DI.one.add (span.mul (pr.mul b0inv))
  -- Bound lr: [(3-beta)*span*pr/d, (1-d)+(1-d)^2/(2d)]
  let lr_lo := (((DI.ofRat (9 / 4)).mul span).mul (pr.mul d.inv)).lo
  let x := DI.one.sub d
  let lr_hi := (x.add (((DI.ofRat (1 / 2)).mul (x.mul x)).mul d.inv)).hi
  let lr : DI := ⟨min lr_lo (l.getD 0 DI.zero).lo, max lr_hi (l.getD 0 DI.zero).hi⟩
  let m := lr.exp
  let e := ((gamma0.mul lr).exp).mul power
  let F0 := ((pr.sub (span.mul (wr.mul b0inv)))).mul d.inv
  let U0 := beta0.add (span.mul (F0.mul b0inv))
  let Fp := (DI.one.sub (span.mul (F0.mul b0inv))).mul d.inv
  let Fw := (span.mul (b0inv.mul d.inv)).neg
  let Jp := DI.ofRat (-35 / 16)
  let Jw := span.mul (DI.ofRat (15 / 16))
  let Hl := ((m.mul ((d.mul wr).add (sigma0.mul (pr.mul pr)))).add (gamma0.mul (e.mul U0))).neg
  let Hp := ((((m.mul (span.mul (wr.mul b0inv))).add ((DI.ofRat (1 / 2)).mul (m.mul pr))).add
    (e.mul (span.mul (Fp.mul b0inv)))).add (nu.mul Jp)).neg
  let Hw := ((DI.one.sub (m.mul d)).sub (e.mul (span.mul (Fw.mul b0inv)))).sub (nu.mul Jw)
  let LipL := (((DI.ofRat (9 / 4)).mul ((DI.ofRat 2).mul (d.mul d)).inv).add (b0inv.mul d.inv)).mul (h.mul h)
  let q := ((Hw.absMax : ℚ) / diScale) + ((Hp.absMax : ℚ) / diScale) * (1 / 50) +
    ((Hl.absMax : ℚ) / diScale) * ((LipL.hi : ℚ) / diScale)
  let emQ : ℚ := (em : ℚ) / diScale
  let ewQ : ℚ := (ew : ℚ) / diScale
  let deltaQ : ℚ := ewQ + ((Hl.absMax : ℚ) / diScale) * (1 / 50) * emQ
  decide (0 < d.lo ∧ (9069 / 10000 : ℚ) < (d.lo : ℚ) / diScale ∧
    q < (327 / 1000 : ℚ) ∧
    emQ ≤ (122 / 10 ^ 21 : ℚ) ∧
    ewQ ≤ (923 / 10 ^ 21 : ℚ) ∧
    q + deltaQ < 1)

set_option maxHeartbeats 0 in
private theorem tailBox_checked : checkTailBox = true := by decide +native

-- Direction (value, first derivative, half second derivative along a parameter ray)
structure Dir where
  x : DI
  d : DI
  e : DI
  deriving Repr, DecidableEq, Inhabited

def Dir.zero : Dir := ⟨DI.zero, DI.zero, DI.zero⟩
def Dir.const (q : ℚ) : Dir := ⟨DI.ofRat q, DI.zero, DI.zero⟩
private def Dir.ofDI (a : DI) : Dir := ⟨a, DI.zero, DI.zero⟩
def Dir.add (a b : Dir) : Dir := ⟨a.x.add b.x, a.d.add b.d, a.e.add b.e⟩
def Dir.neg (a : Dir) : Dir := ⟨a.x.neg, a.d.neg, a.e.neg⟩
def Dir.sub (a b : Dir) : Dir := a.add b.neg
def Dir.mul (a b : Dir) : Dir :=
  ⟨a.x.mul b.x, (a.x.mul b.d).add (a.d.mul b.x),
   ((a.x.mul b.e).add (a.d.mul b.d)).add (a.e.mul b.x)⟩
def Dir.inv (a : Dir) : Dir :=
  let y := a.x.inv
  let yd := (y.mul a.d).mul y |>.neg
  ⟨y, yd, (y.mul ((a.d.mul yd).add (a.e.mul y))).neg⟩
def Dir.exp (a : Dir) : Dir :=
  let y := a.x.exp
  ⟨y, y.mul a.d, y.mul (a.e.add ((a.d.mul a.d).mul (DI.ofRat (1 / 2))))⟩

def DAdd (a b : List Dir) : List Dir := List.zipWith Dir.add a b
def DNeg (a : List Dir) : List Dir := a.map Dir.neg
def DSub (a b : List Dir) : List Dir := DAdd a (DNeg b)
def DScale (c : Dir) (a : List Dir) : List Dir := a.map (c.mul ·)

def DMul (a b : List Dir) : List Dir :=
  (List.range a.length).map fun n =>
    (List.range (n + 1)).foldl (fun acc k => acc.add ((a.getD k Dir.zero).mul (b.getD (n - k) Dir.zero))) Dir.zero

def DInv (a : List Dir) : List Dir :=
  let a0 := a.getD 0 Dir.zero
  let a0inv := a0.inv
  let rec loop : ℕ → List Dir → List Dir
    | 0, acc => acc
    | m + 1, acc =>
      let n := acc.length
      let s := (List.range n).foldl (fun accS k' =>
        let k := k' + 1
        accS.add ((a.getD k Dir.zero).mul (acc.getD (n - k) Dir.zero))) Dir.zero
      loop m (acc ++ [(s.neg).mul a0inv])
  if a.length = 0 then [] else loop (a.length - 1) [a0inv]

def DExp (a : List Dir) : List Dir :=
  let e0 := (a.getD 0 Dir.zero).exp
  let rec loop : ℕ → List Dir → List Dir
    | 0, acc => acc
    | m + 1, acc =>
      let n := acc.length
      let s := (List.range n).foldl (fun accS (k' : ℕ) =>
        let k : ℕ := k' + 1
        accS.add (((Dir.const (k : ℚ)).mul (a.getD k Dir.zero)).mul (acc.getD (n - k) Dir.zero))) Dir.zero
      loop m (acc ++ [s.mul (Dir.const (1 / (n : ℚ)))])
  if a.length = 0 then [] else loop (a.length - 1) [e0]

def tailDRhs (s l p w : List Dir) (nu power : Dir) : List Dir × List Dir :=
  let b0inv := Dir.const (5 / 4)
  let beta0 := Dir.const (3 / 4)
  let sigma0 := Dir.const (1 / 4)
  let gamma0 := Dir.const (5 / 3)
  let one := Dir.const 1 :: List.replicate (s.length - 1) Dir.zero
  let d := DAdd one (DScale b0inv (DMul s p))
  let F := DMul (DSub p (DScale b0inv (DMul s w))) (DInv d)
  let L := DSub (DScale (Dir.const (-1 / 4)) p) (DScale b0inv (DMul s w))
  let U := DAdd (DScale beta0 one) (DScale b0inv (DMul s F))
  let visc := DAdd (DSub (DScale (Dir.const (3 / 4)) L) (DScale (Dir.const 2) p))
    (DScale (Dir.const (15 / 8)) (DMul s w))
  let m := DExp l
  let mGamma := DExp (DScale gamma0 l)
  let H := DSub (DSub (DSub (DMul (DSub one (DMul m d)) w)
    (DScale sigma0 (DMul m (DMul p p))))
    (DScale power (DMul mGamma U)))
    (DScale nu visc)
  (F, H)

def evalDirAtH (c : List Dir) : Dir :=
  (List.range c.length).foldl (fun a k =>
    a.add ((c.getD k Dir.zero).mul (Dir.const ((1 / 50 : ℚ) ^ k)))) Dir.zero

def tailDEndpoint (epsilon logA B : Dir) : Fin 3 → Dir :=
  let nu := (Dir.const 2).mul (epsilon.mul logA.neg.exp)
  let kappaInv := (Dir.const (25 / 16)).mul nu
  let power := ((Dir.const (2 / 3)).mul logA).exp
  let rec loop : ℕ → List Dir → List Dir → List Dir → List Dir × List Dir × List Dir
    | 0, ell, psi, W => (ell, psi, W)
    | m + 1, ell, psi, W =>
      let n := W.length
      let s := ([Dir.zero, Dir.const 1] ++ List.replicate (n - 1) Dir.zero).take (n + 1)
      let (F, H) := tailDRhs s ell psi (W ++ [Dir.zero]) nu power
      let wn := if n = 0 then H.getD 0 Dir.zero else
        (H.getD n Dir.zero).sub (((Dir.const ((n - 1 : ℕ) : ℚ)).mul (W.getD (n - 1) Dir.zero)).mul kappaInv)
      loop m (ell ++ [(F.getD n Dir.zero).mul (Dir.const (1 / ((n + 1 : ℕ) : ℚ)))])
        (psi ++ [wn.mul (Dir.const (1 / ((n + 1 : ℕ) : ℚ)))])
        (W ++ [wn])
  let (ell, psi, W) := loop 29 [Dir.zero] [B] []
  ![(evalDirAtH ell).add logA, evalDirAtH psi, (evalDirAtH W).mul (Dir.const (1 / 16))]

def tailJEndpoint (epsilon logA B : DI) : Fin 3 → DI :=
  let ((ell, psi, W), _) := tailJPoly epsilon logA B 28
  let h := DI.ofRat (1 / 50)
  let evalAtH (c : List DI) : DI := (jAt c h 0).getD 0 DI.zero
  ![(evalAtH ell).add logA, evalAtH psi, (evalAtH W).mul (DI.ofRat (1 / 16))]

def referenceTailParameter : Fin 3 → ℚ :=
  ![5387308100335 / 10000000000000, 4134811022358 / 1000000000000, -3403912974102 / 1000000000000]

private def checkTailAffine : Bool :=
  let r : ℚ := 1 / 100000000
  let p0Q := referenceTailParameter
  let eps := diBox' (p0Q 0) r
  let logA := diBox' (p0Q 1) r
  let B := diBox' (p0Q 2) r
  -- The error in the three coordinates of the reconstructed endpoint.
  let tailErr : Fin 3 → ℚ := ![41 / 10 ^ 22, 286 / 10 ^ 22, 9 / 10 ^ 20]
  -- Curvature along all unit rays in tailBox
  let unitDir : DI := ⟨-diScale, diScale⟩
  let curved := tailDEndpoint ⟨eps, unitDir, DI.zero⟩ ⟨logA, unitDir, DI.zero⟩ ⟨B, unitDir, DI.zero⟩
  -- Center value & symmetric secants at p0Q
  let y0 := tailJEndpoint (DI.ofRat (p0Q 0)) (DI.ofRat (p0Q 1)) (DI.ofRat (p0Q 2))
  let stepQ : ℚ := 1 / 10 ^ 18
  let p0DI (j : Fin 3) : DI := DI.ofRat (p0Q j)
  let secant (j : Fin 3) : Fin 3 → DI :=
    let left (k : Fin 3) := if k = j then DI.ofRat (p0Q k - stepQ) else p0DI k
    let right (k : Fin 3) := if k = j then DI.ofRat (p0Q k + stepQ) else p0DI k
    let yl := tailJEndpoint (left 0) (left 1) (left 2)
    let yr := tailJEndpoint (right 0) (right 1) (right 2)
    fun i => ((yr i).sub (yl i)).mul (DI.ofRat (1 / (2 * stepQ)))
  let s0 := secant 0
  let s1 := secant 1
  let s2 := secant 2
  let slopes (i j : Fin 3) : DI := match j with | 0 => s0 i | 1 => s1 i | 2 => s2 i
  match ArcKind.tail.tubeRows[0]? with
  | none => false
  | some row0 =>
    let r0 := row0.initial
    let c0 := (ArcKind.tail.reference 0).node
    let startMat := RadialImplosion.Numeric.tailTransport.start
    let err := RadialImplosion.Numeric.tailTransport.startError
    (List.finRange 3).all fun i =>
      let curvQ : ℚ := ((curved i).e.absMax : ℚ) / diScale
      let yErrQ : ℚ := max (abs (((y0 i).lo : ℚ) / diScale - c0 i)) (abs (((y0 i).hi : ℚ) / diScale - c0 i))
      let jErrSumQ : ℚ := (List.finRange 3).foldl (fun acc j =>
        let uncert := stepQ * curvQ
        let slo := ((slopes i j).lo : ℚ) / diScale - uncert
        let shi := ((slopes i j).hi : ℚ) / diScale + uncert
        acc + max (abs (slo - startMat i j)) (abs (shi - startMat i j))) 0
      let c0ErrQ : ℚ := tailErr i + yErrQ
      let remQ : ℚ := c0ErrQ + r * jErrSumQ + r ^ 2 * curvQ
      decide (remQ ≤ err i ∧ (r0 i).lo ≤ c0 i - (c0ErrQ + r) ∧ c0 i + (c0ErrQ + r) ≤ (r0 i).hi)

set_option maxHeartbeats 0 in
private theorem tailAffine_checked : checkTailAffine = true := by decide +native

/-! ### Analytic wiring of `tailBox_checked` and `tailAffine_checked` to `tail_exact_of_bounds` -/

lemma DI.exp_mem_of_absMax {x : ℝ} {a : DI}
    (hmax : a.absMax ≤ 10 * diScale) (hx : DI.mem x a) : DI.mem (Real.exp x) a.exp := by
  have hpow : (diScale : ℝ) * (2 : ℝ) ^ (-192 : ℤ) = 1 := by norm_num [diScale]
  have hlo : |(a.lo : ℝ) * (2 : ℝ) ^ (-192 : ℤ)| ≤ 10 := by
    have h1 : (abs a.lo : ℝ) ≤ (a.absMax : ℝ) := by exact_mod_cast le_max_left (abs a.lo) (abs a.hi)
    have h2 : (a.absMax : ℝ) ≤ 10 * (diScale : ℝ) := by exact_mod_cast hmax
    rw [abs_mul, abs_of_pos di_scale_pos]
    calc |(a.lo : ℝ)| * (2 : ℝ) ^ (-192 : ℤ)
        ≤ (a.absMax : ℝ) * (2 : ℝ) ^ (-192 : ℤ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left (abs a.lo) (abs a.hi)) di_scale_pos.le
      _ ≤ (10 * (diScale : ℝ)) * (2 : ℝ) ^ (-192 : ℤ) :=
          mul_le_mul_of_nonneg_right h2 di_scale_pos.le
      _ = 10 := by rw [mul_assoc, hpow, mul_one]
  have hhi : |(a.hi : ℝ) * (2 : ℝ) ^ (-192 : ℤ)| ≤ 10 := by
    have h2 : (a.absMax : ℝ) ≤ 10 * (diScale : ℝ) := by exact_mod_cast hmax
    rw [abs_mul, abs_of_pos di_scale_pos]
    calc |(a.hi : ℝ)| * (2 : ℝ) ^ (-192 : ℤ)
        ≤ (a.absMax : ℝ) * (2 : ℝ) ^ (-192 : ℤ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right (abs a.lo) (abs a.hi)) di_scale_pos.le
      _ ≤ (10 * (diScale : ℝ)) * (2 : ℝ) ^ (-192 : ℤ) :=
          mul_le_mul_of_nonneg_right h2 di_scale_pos.le
      _ = 10 := by rw [mul_assoc, hpow, mul_one]
  exact DI.exp_mem hlo hhi hx

lemma diBox'_mem {x : ℝ} {c r : ℚ} (hx : |x - (c : ℝ)| ≤ (r : ℝ)) :
    DI.mem x (diBox' c r) := by
  have h1 := DI.ofRat_mem (c - r)
  have h2 := DI.ofRat_mem (c + r)
  have habs := abs_le.mp hx
  simp only [DI.mem, diBox']
  push_cast at h1 h2
  exact ⟨h1.1.trans (by linarith), (by linarith : x ≤ (c : ℝ) + (r : ℝ)).trans h2.2⟩

private lemma diPow_mem {x : ℝ} {a : DI} (hx : DI.mem x a) :
    ∀ n : ℕ, DI.mem (x ^ n) (diPow a n)
  | 0 => by simpa [diPow, pow_zero] using DI.one_mem
  | n + 1 => by
    rw [pow_succ]
    exact DI.mul_mem (diPow_mem hx n) hx

private lemma di_mem_getD {xs : List ℝ} {ds : List DI}
    (h : xs.length = ds.length ∧ ∀ k < xs.length, DI.mem (xs.getD k 0) (ds.getD k DI.zero))
    (k : ℕ) : DI.mem (xs.getD k 0) (ds.getD k DI.zero) := by
  by_cases hk : k < xs.length
  · exact h.2 k hk
  · have hk' : ¬ k < ds.length := by omega
    simp [List.getD_eq_getElem?_getD, hk, hk', DI.zero_mem]

private def ListDIMem (xs : List ℝ) (ds : List DI) : Prop :=
  xs.length = ds.length ∧ ∀ k < xs.length, DI.mem (xs.getD k 0) (ds.getD k DI.zero)

private lemma listDIMem_add {xs ys : List ℝ} {dx dy : List DI}
    (hx : ListDIMem xs dx) (hy : ListDIMem ys dy) :
    ListDIMem (rpsAdd xs ys) (JAdd dx dy) := by
  rcases hx with ⟨hxlen, hx⟩
  rcases hy with ⟨hylen, hy⟩
  refine ⟨by simp [rpsAdd, JAdd, hxlen, hylen], fun k hk => ?_⟩
  have hk' : k < min xs.length ys.length := by simpa [rpsAdd] using hk
  have hk1 : k < xs.length := lt_of_lt_of_le hk' (min_le_left _ _)
  have hk2 : k < ys.length := lt_of_lt_of_le hk' (min_le_right _ _)
  have hdk1 : k < dx.length := by omega
  have hdk2 : k < dy.length := by omega
  simp only [rpsAdd, JAdd, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2,
    List.getElem?_eq_getElem hdk1, List.getElem?_eq_getElem hdk2,
    Option.getD_some]
  simpa [List.getD_eq_getElem?_getD, hk1, hk2, hdk1, hdk2] using
    DI.add_mem (hx k hk1) (hy k hk2)

private lemma listDIMem_neg {xs : List ℝ} {dx : List DI} (hx : ListDIMem xs dx) :
    ListDIMem (rpsNeg xs) (JNeg dx) := by
  rcases hx with ⟨hxlen, hx⟩
  refine ⟨by simp [rpsNeg, JNeg, hxlen], fun k hk => ?_⟩
  have hk1 : k < xs.length := by simpa [rpsNeg] using hk
  have hdk1 : k < dx.length := by omega
  simp only [rpsNeg, JNeg, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hdk1,
    Option.map_some, Option.getD_some]
  simpa [List.getD_eq_getElem?_getD, hk1, hdk1] using DI.neg_mem (hx k hk1)

private lemma listDIMem_sub {xs ys : List ℝ} {dx dy : List DI}
    (hx : ListDIMem xs dx) (hy : ListDIMem ys dy) :
    ListDIMem (rpsSub xs ys) (JSub dx dy) :=
  listDIMem_add hx (listDIMem_neg hy)

private lemma listDIMem_scale {c : ℝ} {dc : DI} (hc : DI.mem c dc)
    {xs : List ℝ} {dx : List DI} (hx : ListDIMem xs dx) :
    ListDIMem (rpsScale c xs) (JScale dc dx) := by
  rcases hx with ⟨hxlen, hx⟩
  refine ⟨by simp [rpsScale, JScale, hxlen], fun k hk => ?_⟩
  have hk1 : k < xs.length := by simpa [rpsScale] using hk
  have hdk1 : k < dx.length := by omega
  simp only [rpsScale, JScale, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hdk1,
    Option.map_some, Option.getD_some]
  simpa [List.getD_eq_getElem?_getD, hk1, hdk1] using DI.mul_mem hc (hx k hk1)

private lemma listDIMem_mul {xs ys : List ℝ} {dx dy : List DI}
    (hx : ListDIMem xs dx) (hy : ListDIMem ys dy) :
    ListDIMem (rpsMul xs ys) (JMul dx dy) := by
  have hx0 := hx
  rcases hx with ⟨hxlen, _⟩
  refine ⟨by simp [rpsMul, JMul, hxlen], fun n hn => ?_⟩
  have hn1 : n < xs.length := by simpa [rpsMul] using hn
  have hdn1 : n < dx.length := by omega
  simp only [rpsMul, JMul, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hn1, List.getElem?_range hdn1,
    Option.map_some, Option.getD_some]
  suffices h : ∀ m : ℕ,
      DI.mem (∑ k ∈ Finset.range m, xs.getD k 0 * ys.getD (n - k) 0)
        ((List.range m).foldl (fun acc k => acc.add ((dx.getD k DI.zero).mul (dy.getD (n - k) DI.zero))) DI.zero) by
    exact h (n + 1)
  intro m
  induction m with
  | zero => simpa using DI.zero_mem
  | succ m ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact DI.add_mem ih (DI.mul_mem (di_mem_getD hx0 m) (di_mem_getD hy (n - m)))

private lemma listDIMem_inv {xs : List ℝ} {dx : List DI} (hx : ListDIMem xs dx)
    (h0 : 0 < (dx.getD 0 DI.zero).lo) :
    ListDIMem (rpsInv xs) (JInv dx) := by
  have hx0 := hx
  rcases hx with ⟨hxlen, _⟩
  cases hlen : xs.length with
  | zero =>
    have hdlen : dx.length = 0 := by omega
    simp [rpsInv, JInv, ListDIMem, hlen, hdlen]
  | succ m =>
    have hdlen : dx.length = m + 1 := by omega
    have ha0 : DI.mem (xs.getD 0 0) (dx.getD 0 DI.zero) := di_mem_getD hx0 0
    have ha0inv : DI.mem (xs.getD 0 0)⁻¹ (dx.getD 0 DI.zero).inv := DI.inv_mem h0 ha0
    have hloop : ∀ k : ℕ, ∀ accR : List ℝ, ∀ accD : List DI,
        ListDIMem accR accD →
        ListDIMem (rpsInv.loop xs (xs.getD 0 0) k accR)
          (JInv.loop dx (dx.getD 0 DI.zero).inv k accD) := by
      intro k
      induction k with
      | zero => intro accR accD hacc; simpa [rpsInv.loop, JInv.loop] using hacc
      | succ k ih =>
        intro accR accD hacc
        simp only [rpsInv.loop, JInv.loop]
        apply ih
        have hacc0 := hacc
        rcases hacc with ⟨hdi, hacc_mem⟩
        refine ⟨by simp [hdi], fun i hi => ?_⟩
        by_cases hi' : i < accR.length
        · have hiD : i < accD.length := by omega
          simpa [List.getD_eq_getElem?_getD, hi', hiD, List.getElem?_append_left] using hacc_mem i hi'
        · have hi_eq : i = accR.length := by simp at hi; omega
          subst hi_eq
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          suffices hs : ∀ r : ℕ,
              DI.mem (∑ k' ∈ Finset.range r, xs.getD (k' + 1) 0 * accR.getD (accR.length - (k' + 1)) 0)
                ((List.range r).foldl (fun accS k' =>
                  accS.add ((dx.getD (k' + 1) DI.zero).mul (accD.getD (accD.length - (k' + 1)) DI.zero))) DI.zero) by
            have hsum_eq : ∑ k ∈ Finset.Ico 1 (accR.length + 1), xs.getD k 0 * accR.getD (accR.length - k) 0 =
                ∑ k' ∈ Finset.range accR.length, xs.getD (k' + 1) 0 * accR.getD (accR.length - (k' + 1)) 0 := by
              rw [Finset.sum_Ico_eq_sum_range]
              simp only [Nat.add_sub_cancel, add_comm 1]
            rw [hsum_eq, div_eq_mul_inv]
            have hrhs : ((accD ++
                  [(List.foldl (fun accS k' =>
                      accS.add ((dx.getD (k' + 1) DI.zero).mul (accD.getD (accD.length - (k' + 1)) DI.zero)))
                      DI.zero (List.range accD.length)).neg.mul (dx.getD 0 DI.zero).inv]).getD
                    accR.length DI.zero) =
                (List.foldl (fun accS k' =>
                    accS.add ((dx.getD (k' + 1) DI.zero).mul (accD.getD (accD.length - (k' + 1)) DI.zero)))
                    DI.zero (List.range accD.length)).neg.mul (dx.getD 0 DI.zero).inv := by
              rw [hdi, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hrhs]
            have hsum := hs accR.length
            conv at hsum => arg 2; rw [hdi]
            exact DI.mul_mem (DI.neg_mem hsum) ha0inv
          intro r
          induction r with
          | zero => simpa using DI.zero_mem
          | succ r ihr =>
            rw [Finset.sum_range_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            have hacc_r : DI.mem (accR.getD (accR.length - (r + 1)) 0) (accD.getD (accD.length - (r + 1)) DI.zero) := by
              have htmp := di_mem_getD hacc0 (accR.length - (r + 1))
              rwa [← hdi]
            exact DI.add_mem ihr (DI.mul_mem (di_mem_getD hx0 (r + 1)) hacc_r)
    simpa [rpsInv, JInv, hlen, hdlen] using
      hloop m [(xs.getD 0 0)⁻¹] [(dx.getD 0 DI.zero).inv] ⟨rfl, fun i hi => by
        have : i = 0 := by simp at hi; omega
        subst this; simpa using ha0inv⟩

private lemma listDIMem_exp {xs : List ℝ} {dx : List DI} (hx : ListDIMem xs dx)
    (h0 : (dx.getD 0 DI.zero).absMax ≤ 10 * diScale) :
    ListDIMem (rpsExp xs) (JExp dx) := by
  have hx0 := hx
  rcases hx with ⟨hxlen, _⟩
  cases hlen : xs.length with
  | zero =>
    have hdlen : dx.length = 0 := by omega
    simp [rpsExp, JExp, ListDIMem, hlen, hdlen]
  | succ m =>
    have hdlen : dx.length = m + 1 := by omega
    have he0 : DI.mem (Real.exp (xs.getD 0 0)) (dx.getD 0 DI.zero).exp :=
      DI.exp_mem_of_absMax h0 (di_mem_getD hx0 0)
    have hloop : ∀ k : ℕ, ∀ accR : List ℝ, ∀ accD : List DI,
        ListDIMem accR accD →
        ListDIMem (rpsExp.loop xs k accR) (JExp.loop dx k accD) := by
      intro k
      induction k with
      | zero => intro accR accD hacc; simpa [rpsExp.loop, JExp.loop] using hacc
      | succ k ih =>
        intro accR accD hacc
        simp only [rpsExp.loop, JExp.loop]
        apply ih
        have hacc0 := hacc
        rcases hacc with ⟨hdi, hacc_mem⟩
        refine ⟨by simp [hdi], fun i hi => ?_⟩
        by_cases hi' : i < accR.length
        · have hiD : i < accD.length := by omega
          simpa [List.getD_eq_getElem?_getD, hi', hiD, List.getElem?_append_left] using hacc_mem i hi'
        · have hi_eq : i = accR.length := by simp at hi; omega
          subst hi_eq
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          suffices hs : ∀ r : ℕ,
              DI.mem (∑ k' ∈ Finset.range r,
                  (((k' + 1 : ℕ) : ℝ) * xs.getD (k' + 1) 0) * accR.getD (accR.length - (k' + 1)) 0)
                ((List.range r).foldl (fun accS (k' : ℕ) =>
                  accS.add (((DI.ofRat ((k' + 1 : ℕ) : ℚ)).mul (dx.getD (k' + 1) DI.zero)).mul
                    (accD.getD (accD.length - (k' + 1)) DI.zero))) DI.zero) by
            have hsum_eq : ∑ k ∈ Finset.Ico 1 (accR.length + 1), (k : ℝ) * xs.getD k 0 * accR.getD (accR.length - k) 0 =
                ∑ k' ∈ Finset.range accR.length,
                  (((k' + 1 : ℕ) : ℝ) * xs.getD (k' + 1) 0) * accR.getD (accR.length - (k' + 1)) 0 := by
              rw [Finset.sum_Ico_eq_sum_range]
              simp only [Nat.add_sub_cancel, add_comm 1]
            have hdiv : DI.mem ((1 / (accR.length : ℚ) : ℚ) : ℝ) (DI.ofRat (1 / (accR.length : ℚ))) :=
              DI.ofRat_mem _
            have hmul := DI.mul_mem (hs accR.length) hdiv
            push_cast at hmul
            rw [hsum_eq, div_eq_mul_inv]
            simpa [hdi] using hmul
          intro r
          induction r with
          | zero => simpa using DI.zero_mem
          | succ r ihr =>
            rw [Finset.sum_range_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            have hacc_r : DI.mem (accR.getD (accR.length - (r + 1)) 0) (accD.getD (accD.length - (r + 1)) DI.zero) := by
              have htmp := di_mem_getD hacc0 (accR.length - (r + 1))
              rwa [← hdi]
            refine DI.add_mem ihr (DI.mul_mem (DI.mul_mem ?_ (di_mem_getD hx0 (r + 1))) hacc_r)
            simpa using DI.ofRat_mem ((r + 1 : ℕ) : ℚ)
    simpa [rpsExp, JExp, hlen, hdlen] using
      hloop m [Real.exp (xs.getD 0 0)] [(dx.getD 0 DI.zero).exp] ⟨rfl, fun i hi => by
        have : i = 0 := by simp at hi; omega
        subst this; simpa using he0⟩

private lemma listDIMem_deriv {xs : List ℝ} {dx : List DI} (hx : ListDIMem xs dx) :
    ListDIMem (rpsDeriv xs) (jDiff dx) := by
  have hx0 := hx
  rcases hx with ⟨hxlen, _⟩
  refine ⟨by simp [rpsDeriv, jDiff, hxlen], fun k hk => ?_⟩
  have hk1 : k < xs.length - 1 := by simpa [rpsDeriv] using hk
  have hdk1 : k < dx.length - 1 := by omega
  simp only [rpsDeriv, jDiff, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hk1, List.getElem?_range hdk1,
    Option.map_some, Option.getD_some]
  refine DI.mul_mem ?_ (di_mem_getD hx0 (k + 1))
  simpa using DI.ofRat_mem ((k + 1 : ℕ) : ℚ)

private def tailBoxEps : DI := diBox' (5387308100335 / 10000000000000) (1 / 100000000)
private def tailBoxLogA : DI := diBox' (4134811022358 / 1000000000000) (1 / 100000000)
private def tailBoxB : DI := diBox' (-3403912974102 / 1000000000000) (1 / 100000000)
private def tailSpan : DI := ⟨0, (DI.ofRat (1 / 50)).hi⟩

private lemma tailBox_mem_di {p : Parameter} (hp : p ∈ tailBox) :
    DI.mem (p 0) tailBoxEps ∧ DI.mem (p 1) tailBoxLogA ∧ DI.mem (p 2) tailBoxB := by
  have hnorm : ∀ j : Fin 3, |p j - referenceParameter j| ≤ (1 / 100000000 : ℚ) := fun j => by
    have h1 : |p j - referenceParameter j| ≤ matchingRadius := by
      rw [← Real.norm_eq_abs, ← Pi.sub_apply]
      exact (norm_le_pi_norm (p - referenceParameter) j).trans
        (by simpa [tailBox, mem_closedBall, dist_eq_norm] using hp)
    exact h1.trans_eq (by norm_num [matchingRadius])
  refine ⟨diBox'_mem ?_, diBox'_mem ?_, diBox'_mem ?_⟩
  · convert hnorm 0 using 2; norm_num [referenceParameter]
  · convert hnorm 1 using 2; norm_num [referenceParameter]
  · convert hnorm 2 using 2; norm_num [referenceParameter]

private lemma tailSpan_mem {s : ℝ} (hs : s ∈ Icc 0 tailH) : DI.mem s tailSpan := by
  have h1 : DI.mem (1 / 50 : ℝ) (DI.ofRat (1 / 50)) := by simpa using DI.ofRat_mem (1 / 50)
  exact ⟨by simpa [tailSpan] using hs.1, hs.2.trans (by simpa [tailH, tailSpan] using h1.2)⟩

private lemma listDIMem_append {xs ys : List ℝ} {dx dy : List DI}
    (hx : ListDIMem xs dx) (hy : ListDIMem ys dy) :
    ListDIMem (xs ++ ys) (dx ++ dy) := by
  rcases hx with ⟨hxlen, hx⟩
  rcases hy with ⟨hylen, hy⟩
  refine ⟨by simp [hxlen, hylen], fun k hk => ?_⟩
  by_cases hk1 : k < xs.length
  · have hdk1 : k < dx.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk1,
      List.getElem?_append_left hdk1]
    simpa [List.getD_eq_getElem?_getD] using hx k hk1
  · have hk2 : k - xs.length < ys.length := by simp at hk; omega
    have hdk2 : k - dx.length < dy.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt hk1),
      List.getElem?_append_right (by omega : dx.length ≤ k), hxlen]
    simpa [List.getD_eq_getElem?_getD, hxlen] using hy (k - xs.length) hk2

private lemma listDIMem_replicate_zero (n : ℕ) :
    ListDIMem (List.replicate n (0 : ℝ)) (List.replicate n DI.zero) := by
  refine ⟨by simp, fun k hk => ?_⟩
  simp only [List.length_replicate] at hk
  simp [List.getD_eq_getElem?_getD, hk, DI.zero_mem]

private lemma listDIMem_take {xs : List ℝ} {dx : List DI} (hx : ListDIMem xs dx) (n : ℕ) :
    ListDIMem (xs.take n) (dx.take n) := by
  rcases hx with ⟨hxlen, hx⟩
  refine ⟨by simp [hxlen], fun k hk => ?_⟩
  have hk' : k < n ∧ k < xs.length := by simpa [List.length_take] using hk
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk'.1]
  simpa [List.getD_eq_getElem?_getD] using hx k hk'.2

private lemma tailRhsStep_mem_tailJRhs
    {ε logA : ℝ} {dnu dpow : DI}
    (hnu : DI.mem (2 * ε * Real.exp (-logA)) dnu)
    (hpow : DI.mem (Real.exp (((5 / 3 : ℝ) - 1) * logA)) dpow)
    {s l p w : List ℝ} {ds dl dp dw : List DI}
    (hs : ListDIMem s ds) (hl : ListDIMem l dl) (hp : ListDIMem p dp) (hw : ListDIMem w dw)
    (_hs0 : s.getD 0 0 = 0) (hds0 : ds.getD 0 DI.zero = DI.zero)
    (_hl0 : l.getD 0 0 = 0) (hdl0 : dl.getD 0 DI.zero = DI.zero)
    (hs_pos : 0 < s.length) :
    ListDIMem (tailRhsStep ε logA s l p w).1 (tailJRhs ds dl dp dw dnu dpow).1 ∧
    ListDIMem (tailRhsStep ε logA s l p w).2 (tailJRhs ds dl dp dw dnu dpow).2 := by
  have hb0inv : DI.mem (1 / (4 / 5 : ℝ)) (DI.ofRat (5 / 4)) := by
    simpa using DI.ofRat_mem (5 / 4)
  have hbeta0 : DI.mem (3 / 4 : ℝ) (DI.ofRat (3 / 4)) := by
    simpa using DI.ofRat_mem (3 / 4)
  have hsigma0 : DI.mem (1 / 4 : ℝ) (DI.ofRat (1 / 4)) := by
    simpa using DI.ofRat_mem (1 / 4)
  have hone : ListDIMem (1 :: List.replicate (s.length - 1) (0 : ℝ))
      (DI.one :: List.replicate (ds.length - 1) DI.zero) := by
    refine ⟨by simp [hs.1], fun k hk => ?_⟩
    cases k with
    | zero => simpa using DI.one_mem
    | succ k =>
      have hk' : k < s.length - 1 := by simp at hk; omega
      have hdk' : k < ds.length - 1 := by rw [← hs.1]; omega
      simp [List.getD_eq_getElem?_getD, hk', hdk', DI.zero_mem]
  have hsp := listDIMem_mul hs hp
  have hsw := listDIMem_mul hs hw
  have hd := listDIMem_add hone (listDIMem_scale hb0inv hsp)
  have hd0_lo : 0 < (
      (JAdd (DI.one :: List.replicate (ds.length - 1) DI.zero)
        (JScale (DI.ofRat (5 / 4)) (JMul ds dp))).getD 0 DI.zero).lo := by
    have hds_pos : 0 < ds.length := by rw [← hs.1]; exact hs_pos
    have hds0' : ds[0] = DI.zero := by
      simpa [List.getD_eq_getElem?_getD, hds_pos] using hds0
    have hmul0 : (JMul ds dp)[0]? = some DI.zero := by
      simp [JMul, hds_pos, hds0', DI.mul, DI.zero]
      rfl
    simp [JAdd, JScale, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
      List.getElem?_map, hmul0, DI.add, DI.mul, DI.one, DI.zero, diScale]
  have hdinv := listDIMem_inv hd hd0_lo
  have hF_num := listDIMem_sub
    (listDIMem_scale (by convert DI.ofRat_mem 1 using 2; norm_num : DI.mem (2 - (1 / 4 : ℝ) - (3 / 4 : ℝ)) (DI.ofRat 1)) hp)
    (listDIMem_scale hb0inv hsw)
  have hF := listDIMem_mul hF_num hdinv
  have hL := listDIMem_sub
    (listDIMem_scale (by convert DI.ofRat_mem (-1 / 4) using 2; norm_num : DI.mem (-(1 / 4 : ℝ)) (DI.ofRat (-1 / 4))) hp)
    (listDIMem_scale hb0inv hsw)
  have hU := listDIMem_add (listDIMem_scale hbeta0 hone)
    (listDIMem_scale hb0inv (listDIMem_mul hs hF))
  have hvisc := listDIMem_add
    (listDIMem_sub
      (listDIMem_scale (by convert DI.ofRat_mem (3 / 4) using 2; norm_num : DI.mem (1 - (1 / 4 : ℝ)) (DI.ofRat (3 / 4))) hL)
      (listDIMem_scale (by simpa using DI.ofRat_mem 2 : DI.mem (2 : ℝ) (DI.ofRat 2)) hp))
    (listDIMem_scale (by convert DI.ofRat_mem (15 / 8) using 2; norm_num : DI.mem ((1 / 4 + 1 / (4 / 5 : ℝ)) / (4 / 5 : ℝ)) (DI.ofRat (15 / 8))) hsw)
  have hl0_max : (dl.getD 0 DI.zero).absMax ≤ 10 * diScale := by
    rw [hdl0]
    norm_num [DI.absMax, DI.zero, diScale]
  have hm := listDIMem_exp hl hl0_max
  have hgamma0 : DI.mem (5 / 3 : ℝ) (DI.ofRat (5 / 3)) := by
    simpa using DI.ofRat_mem (5 / 3)
  have hgl := listDIMem_scale hgamma0 hl
  have hgl0_max : ((JScale (DI.ofRat (5 / 3)) dl).getD 0 DI.zero).absMax ≤ 10 * diScale := by
    by_cases hlen : dl.length = 0
    · simp [JScale, List.getD_eq_getElem?_getD, hlen, DI.absMax, DI.zero, diScale]
    · have h0 : 0 < dl.length := Nat.pos_of_ne_zero hlen
      have hdl0' : dl[0] = DI.zero := by
        simpa [List.getD_eq_getElem?_getD, h0] using hdl0
      simp [JScale, List.getD_eq_getElem?_getD, h0, hdl0', DI.mul, DI.zero, DI.absMax, diScale]
  have hmG := listDIMem_exp hgl hgl0_max
  have hH := listDIMem_sub
    (listDIMem_sub
      (listDIMem_sub
        (listDIMem_mul (listDIMem_sub hone (listDIMem_mul hm hd)) hw)
        (listDIMem_scale hsigma0 (listDIMem_mul hm (listDIMem_mul hp hp))))
      (listDIMem_scale hpow (listDIMem_mul hmG hU)))
    (listDIMem_scale hnu hvisc)
  exact ⟨hF, hH⟩

private theorem tailBoxLogA_neg_absMax : tailBoxLogA.neg.absMax ≤ 10 * diScale := by decide +native
private theorem tailBoxLogA_pow_absMax : ((DI.ofRat (2 / 3)).mul tailBoxLogA).absMax ≤ 10 * diScale := by decide +native
private theorem tailBoxNu_lo : 0 < ((DI.ofRat 2).mul (tailBoxEps.mul tailBoxLogA.neg.exp)).lo := by decide +native
private theorem tailBoxKappa_lo :
    0 < ((DI.ofRat (16 / 25)).mul ((DI.ofRat 2).mul (tailBoxEps.mul tailBoxLogA.neg.exp)).inv).lo := by decide +native

private lemma tailPoly_loop_mem {ε logA κ : ℝ} {dB dnu dkap dpow : DI}
    (hB : DI.mem (B : ℝ) dB)
    (hnu : DI.mem (2 * ε * Real.exp (-logA)) dnu)
    (hpow : DI.mem (Real.exp (((5 / 3 : ℝ) - 1) * logA)) dpow)
    (hkap_inv : DI.mem κ⁻¹ dkap.inv)
    (N : ℕ) :
    ListDIMem (tailPoly.loop ε logA κ (N + 1) [0] [B] []).1
      (tailJPoly.loop dnu dkap dpow (N + 1) [DI.zero] [dB] []).1 ∧
    ListDIMem (tailPoly.loop ε logA κ (N + 1) [0] [B] []).2.1
      (tailJPoly.loop dnu dkap dpow (N + 1) [DI.zero] [dB] []).2.1 ∧
    ListDIMem (tailPoly.loop ε logA κ (N + 1) [0] [B] []).2.2
      (tailJPoly.loop dnu dkap dpow (N + 1) [DI.zero] [dB] []).2.2 := by
  have hloop : ∀ m : ℕ, ∀ ell psi W : List ℝ, ∀ jEll jPsi jW : List DI,
      ListDIMem ell jEll → ListDIMem psi jPsi → ListDIMem W jW →
      0 < ell.length → ell.getD 0 0 = 0 → jEll.getD 0 DI.zero = DI.zero →
      ListDIMem (tailPoly.loop ε logA κ m ell psi W).1
        (tailJPoly.loop dnu dkap dpow m jEll jPsi jW).1 ∧
      ListDIMem (tailPoly.loop ε logA κ m ell psi W).2.1
        (tailJPoly.loop dnu dkap dpow m jEll jPsi jW).2.1 ∧
      ListDIMem (tailPoly.loop ε logA κ m ell psi W).2.2
        (tailJPoly.loop dnu dkap dpow m jEll jPsi jW).2.2 := by
    intro m
    induction m with
    | zero =>
      intro ell psi W jEll jPsi jW hEll hPsi hW _ _ _
      exact ⟨hEll, hPsi, hW⟩
    | succ m ih =>
      intro ell psi W jEll jPsi jW hEll hPsi hW hell_pos hell0 hjEll0
      simp only [tailPoly.loop, tailJPoly.loop]
      have hn : W.length = jW.length := hW.1
      let sR : List ℝ := List.take (W.length + 1)
        (List.flatMap (fun a : ℕ => [(a : ℝ)]) (0 :: 1 :: List.replicate (W.length - 1) 0))
      let sD : List DI := List.take (jW.length + 1)
        ([DI.zero, DI.one] ++ List.replicate (jW.length - 1) DI.zero)
      have hs : ListDIMem sR sD := by
        refine ⟨by simp [sR, sD, hn], fun k hk => ?_⟩
        have hk' : k < W.length + 1 := by simp [sR] at hk; omega
        have hjk' : k < jW.length + 1 := by omega
        rcases k with _ | _ | k
        · simp [sR, sD, List.getD_eq_getElem?_getD, DI.zero_mem]
        · cases hWlen : W.length with
          | zero => simp [sR, hWlen] at hk
          | succ n =>
            have hjWlen : jW.length = n + 1 := by omega
            simp [sR, sD, hWlen, hjWlen, List.getD_eq_getElem?_getD, DI.one_mem]
        · have hk2 : k < W.length - 1 := by simp [sR] at hk; omega
          have hjk2 : k < jW.length - 1 := by omega
          have htakeR : (sR.getD (k + 2) 0) = 0 := by
            cases hWlen : W.length with
            | zero => simp [sR, hWlen] at hk
            | succ n =>
              dsimp [sR]
              rw [hWlen, List.flatMap_cons, List.flatMap_cons]
              have hk2' : k < n := by omega
              simp [List.flatMap_replicate, List.getD_eq_getElem?_getD, hk2']
          have htakeD : (sD.getD (k + 2) DI.zero) = DI.zero := by
            cases hjWlen : jW.length with
            | zero => omega
            | succ n =>
              dsimp [sD]
              rw [hjWlen]
              have hjk2' : k < n := by omega
              simp [List.getD_eq_getElem?_getD, hjk2']
          rw [htakeR, htakeD]
          exact DI.zero_mem
      have hs0 : sR.getD 0 0 = 0 := by
        simp [sR, List.getD_eq_getElem?_getD]
      have hds0 : sD.getD 0 DI.zero = DI.zero := by
        simp [sD, List.getD_eq_getElem?_getD]
      have hs_pos : 0 < sR.length := by
        simp [sR]
      have hw0 : ListDIMem (W ++ [0]) (jW ++ [DI.zero]) :=
        listDIMem_append hW ⟨rfl, fun k hk => by
          have : k = 0 := by simp at hk; omega
          subst this; simpa using DI.zero_mem⟩
      have hstep := tailRhsStep_mem_tailJRhs hnu hpow hs hEll hPsi hw0 hs0 hds0 hell0 hjEll0 hs_pos
      dsimp only [sR, sD] at hstep
      rcases hstep with ⟨hF, hH⟩
      have hflat_sR : List.take (W.length + 1) (List.flatMap (fun a : ℕ => [(a : ℝ)]) (0 :: 1 :: List.replicate (W.length - 1) 0)) =
          List.take (W.length + 1) ([0, 1] ++ List.replicate (W.length - 1) 0) := by
        simp [List.flatMap_cons, List.flatMap_replicate]
      rw [hflat_sR] at hF hH
      generalize (tailRhsStep ε logA (List.take (W.length + 1) ([0, 1] ++ List.replicate (W.length - 1) 0)) ell psi (W ++ [0])).1 = FR at hF ⊢
      generalize (tailRhsStep ε logA (List.take (W.length + 1) ([0, 1] ++ List.replicate (W.length - 1) 0)) ell psi (W ++ [0])).2 = HR at hH ⊢
      generalize (tailJRhs (List.take (jW.length + 1) ([DI.zero, DI.one] ++ List.replicate (jW.length - 1) DI.zero)) jEll jPsi (jW ++ [DI.zero]) dnu dpow).1 = FD at hF ⊢
      generalize (tailJRhs (List.take (jW.length + 1) ([DI.zero, DI.one] ++ List.replicate (jW.length - 1) DI.zero)) jEll jPsi (jW ++ [DI.zero]) dnu dpow).2 = HD at hH ⊢
      have hwn : DI.mem
          (if W.length = 0 then HR.getD 0 0 else HR.getD W.length 0 - ((W.length - 1 : ℕ) : ℝ) * W.getD (W.length - 1) 0 / κ)
          (if jW.length = 0 then HD.getD 0 DI.zero else (HD.getD jW.length DI.zero).sub
            (((DI.ofRat ((jW.length - 1 : ℕ) : ℚ)).mul (jW.getD (jW.length - 1) DI.zero)).mul dkap.inv)) := by
        by_cases h0 : W.length = 0
        · have hj0 : jW.length = 0 := by omega
          simp only [h0, hj0, ↓reduceIte]
          exact di_mem_getD hH 0
        · have hj0 : jW.length ≠ 0 := by omega
          simp only [h0, hj0, ↓reduceIte]
          rw [div_eq_mul_inv]
          refine DI.sub_mem (by rw [← hn]; exact di_mem_getD hH W.length) ?_
          refine DI.mul_mem (DI.mul_mem (by simpa [hn] using DI.ofRat_mem ((W.length - 1 : ℕ) : ℚ))
            (by rw [← hn]; exact di_mem_getD hW (W.length - 1))) hkap_inv
      have hdivN : DI.mem ((1 / ((W.length + 1 : ℕ) : ℚ) : ℚ) : ℝ) (DI.ofRat (1 / ((jW.length + 1 : ℕ) : ℚ))) := by
        rw [hn]; exact DI.ofRat_mem _
      have hEll' : ListDIMem
          (ell ++ [FR.getD W.length 0 / ((W.length + 1 : ℕ) : ℝ)])
          (jEll ++ [(FD.getD jW.length DI.zero).mul (DI.ofRat (1 / ((jW.length + 1 : ℕ) : ℚ)))]) := by
        refine listDIMem_append hEll ⟨rfl, fun k hk => ?_⟩
        have : k = 0 := by simp at hk; omega
        subst this
        have hF_k := di_mem_getD hF W.length
        rw [hn] at hF_k
        have hmul := DI.mul_mem hF_k hdivN
        push_cast at hmul
        simpa [div_eq_mul_inv, hn] using hmul
      have hPsi' : ListDIMem
          (psi ++ [(if W.length = 0 then HR.getD 0 0 else HR.getD W.length 0 - ((W.length - 1 : ℕ) : ℝ) * W.getD (W.length - 1) 0 / κ) / ((W.length + 1 : ℕ) : ℝ)])
          (jPsi ++ [(if jW.length = 0 then HD.getD 0 DI.zero else (HD.getD jW.length DI.zero).sub (((DI.ofRat ((jW.length - 1 : ℕ) : ℚ)).mul (jW.getD (jW.length - 1) DI.zero)).mul dkap.inv)).mul (DI.ofRat (1 / ((jW.length + 1 : ℕ) : ℚ)))]) := by
        refine listDIMem_append hPsi ⟨rfl, fun k hk => ?_⟩
        have : k = 0 := by simp at hk; omega
        subst this
        have hmul := DI.mul_mem hwn hdivN
        push_cast at hmul
        simpa [div_eq_mul_inv, hn] using hmul
      have hW' : ListDIMem
          (W ++ [if W.length = 0 then HR.getD 0 0 else HR.getD W.length 0 - ((W.length - 1 : ℕ) : ℝ) * W.getD (W.length - 1) 0 / κ])
          (jW ++ [if jW.length = 0 then HD.getD 0 DI.zero else (HD.getD jW.length DI.zero).sub (((DI.ofRat ((jW.length - 1 : ℕ) : ℚ)).mul (jW.getD (jW.length - 1) DI.zero)).mul dkap.inv)]) :=
        listDIMem_append hW ⟨rfl, fun k hk => by
          have : k = 0 := by simp at hk; omega
          subst this; simpa using hwn⟩
      have hell_pos' : 0 < (ell ++ [FR.getD W.length 0 / ((W.length + 1 : ℕ) : ℝ)]).length := by simp
      have hell0' : (ell ++ [FR.getD W.length 0 / ((W.length + 1 : ℕ) : ℝ)]).getD 0 0 = 0 := by
        simpa [List.getD_eq_getElem?_getD, hell_pos, List.getElem?_append_left] using hell0
      have hjEll_pos : 0 < jEll.length := by rw [← hEll.1]; exact hell_pos
      have hjEll0' : (jEll ++ [(FD.getD jW.length DI.zero).mul (DI.ofRat (1 / ((jW.length + 1 : ℕ) : ℚ)))]).getD 0 DI.zero = DI.zero := by
        simpa [List.getD_eq_getElem?_getD, hjEll_pos, List.getElem?_append_left] using hjEll0
      exact ih _ _ _ _ _ _ hEll' hPsi' hW' hell_pos' hell0' hjEll0'
  exact hloop (N + 1) [0] [B] [] [DI.zero] [dB] []
    ⟨rfl, fun k hk => by
      have : k = 0 := by simp at hk; omega
      subst this; simpa using DI.zero_mem⟩
    ⟨rfl, fun k hk => by
      have : k = 0 := by simp at hk; omega
      subst this; simpa using hB⟩
    ⟨rfl, fun k hk => by simp at hk⟩
    (by simp) (by simp) (by simp)

private lemma tailPoly_mem_tailJPoly_gen {p : Parameter} {dε dlogA dB : DI}
    (heps : DI.mem (p 0) dε) (hlogA : DI.mem (p 1) dlogA) (hB : DI.mem (p 2) dB)
    (hneg : dlogA.neg.absMax ≤ 10 * diScale)
    (hpow_max : ((DI.ofRat (2 / 3)).mul dlogA).absMax ≤ 10 * diScale)
    (hnu_lo : 0 < ((DI.ofRat 2).mul (dε.mul dlogA.neg.exp)).lo)
    (hkap_lo : 0 < ((DI.ofRat (16 / 25)).mul ((DI.ofRat 2).mul (dε.mul dlogA.neg.exp)).inv).lo)
    (N : ℕ) :
    ListDIMem (tailPoly p N).1 (tailJPoly dε dlogA dB N).1.1 ∧
    ListDIMem (tailPoly p N).2.1 (tailJPoly dε dlogA dB N).1.2.1 ∧
    ListDIMem (tailPoly p N).2.2 (tailJPoly dε dlogA dB N).1.2.2 ∧
    DI.mem (2 * p 0 * Real.exp (-p 1)) (tailJPoly dε dlogA dB N).2.1 ∧
    DI.mem (Real.exp (((5 / 3 : ℝ) - 1) * p 1)) (tailJPoly dε dlogA dB N).2.2.1 ∧
    DI.mem ((4 / 5 : ℝ) * (4 / 5 : ℝ) / (2 * p 0 * Real.exp (-p 1))) (tailJPoly dε dlogA dB N).2.2.2 := by
  have hnu : DI.mem (2 * p 0 * Real.exp (-p 1))
      ((DI.ofRat 2).mul (dε.mul dlogA.neg.exp)) := by
    rw [mul_assoc]
    exact DI.mul_mem (by simpa using DI.ofRat_mem 2)
      (DI.mul_mem heps (DI.exp_mem_of_absMax hneg (DI.neg_mem hlogA)))
  have hpow : DI.mem (Real.exp (((5 / 3 : ℝ) - 1) * p 1))
      (((DI.ofRat (2 / 3)).mul dlogA).exp) := by
    have h23 : DI.mem ((5 / 3 : ℝ) - 1) (DI.ofRat (2 / 3)) := by
      convert DI.ofRat_mem (2 / 3) using 2; norm_num
    exact DI.exp_mem_of_absMax hpow_max (DI.mul_mem h23 hlogA)
  have hkap : DI.mem ((4 / 5 : ℝ) * (4 / 5 : ℝ) / (2 * p 0 * Real.exp (-p 1)))
      ((DI.ofRat (16 / 25)).mul ((DI.ofRat 2).mul (dε.mul dlogA.neg.exp)).inv) := by
    have h1625 : DI.mem ((4 / 5 : ℝ) * (4 / 5 : ℝ)) (DI.ofRat (16 / 25)) := by
      convert DI.ofRat_mem (16 / 25) using 2; norm_num
    rw [div_eq_mul_inv]
    exact DI.mul_mem h1625 (DI.inv_mem hnu_lo hnu)
  have hkap_inv : DI.mem (((4 / 5 : ℝ) * (4 / 5 : ℝ) / (2 * p 0 * Real.exp (-p 1)))⁻¹)
      ((DI.ofRat (16 / 25)).mul ((DI.ofRat 2).mul (dε.mul dlogA.neg.exp)).inv).inv :=
    DI.inv_mem hkap_lo hkap
  have hres := tailPoly_loop_mem (B := p 2) hB hnu hpow hkap_inv N
  refine ⟨?_, ?_, ?_, hnu, hpow, hkap⟩
  · exact hres.1
  · exact hres.2.1
  · exact hres.2.2

private lemma tailPoly_mem_tailJPoly {p : Parameter} (hp : p ∈ tailBox) (N : ℕ) :
    ListDIMem (tailPoly p N).1 (tailJPoly tailBoxEps tailBoxLogA tailBoxB N).1.1 ∧
    ListDIMem (tailPoly p N).2.1 (tailJPoly tailBoxEps tailBoxLogA tailBoxB N).1.2.1 ∧
    ListDIMem (tailPoly p N).2.2 (tailJPoly tailBoxEps tailBoxLogA tailBoxB N).1.2.2 ∧
    DI.mem (2 * p 0 * Real.exp (-p 1)) (tailJPoly tailBoxEps tailBoxLogA tailBoxB N).2.1 ∧
    DI.mem (Real.exp (((5 / 3 : ℝ) - 1) * p 1)) (tailJPoly tailBoxEps tailBoxLogA tailBoxB N).2.2.1 ∧
    DI.mem ((4 / 5 : ℝ) * (4 / 5 : ℝ) / (2 * p 0 * Real.exp (-p 1))) (tailJPoly tailBoxEps tailBoxLogA tailBoxB N).2.2.2 := by
  obtain ⟨heps, hlogA, hB⟩ := tailBox_mem_di hp
  exact tailPoly_mem_tailJPoly_gen heps hlogA hB
    tailBoxLogA_neg_absMax tailBoxLogA_pow_absMax tailBoxNu_lo tailBoxKappa_lo N

/-! ### `IsTaylorJet` soundness for `J*` and `jAt` -/

private def IsTaylorJet (f : ℝ → ℝ) (s0 : ℝ) (ds : List DI) : Prop :=
  ∀ k < ds.length, DI.mem (iteratedDeriv k f s0 / (k.factorial : ℝ)) (ds.getD k DI.zero)

private lemma isTaylorJet_const_one (s0 : ℝ) (n : ℕ) :
    IsTaylorJet (fun _ : ℝ => 1) s0 (DI.one :: List.replicate n DI.zero) := by
  intro k hk
  cases k with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.factorial_zero]
    simpa [List.getD_eq_getElem?_getD] using DI.one_mem
  | succ k =>
    have hk' : k < n := by simp [List.length_cons, List.length_replicate] at hk; omega
    have hentry : (DI.one :: List.replicate n DI.zero).getD (k + 1) DI.zero = DI.zero := by
      simp [List.getD_eq_getElem?_getD, hk']
    rw [iteratedDeriv_const, hentry]
    simp
    exact DI.zero_mem

private lemma isTaylorJet_id (s0 : ℝ) {ds0 : DI} (hs0 : DI.mem s0 ds0) (n : ℕ) :
    IsTaylorJet id s0 (ds0 :: DI.one :: List.replicate n DI.zero) := by
  intro k hk
  cases k with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.factorial_zero]
    simpa [List.getD_eq_getElem?_getD] using hs0
  | succ k =>
    cases k with
    | zero =>
      simp only [iteratedDeriv_succ', deriv_id, iteratedDeriv_zero, Nat.factorial_succ,
        Nat.factorial_zero]
      simp [List.getD_eq_getElem?_getD]
      exact DI.one_mem
    | succ k =>
      have hk' : k < n := by
        simp [List.length_cons, List.length_replicate] at hk
        omega
      have hentry : (ds0 :: DI.one :: List.replicate n DI.zero).getD (k + 2) DI.zero = DI.zero := by
        simp [List.getD_eq_getElem?_getD, hk']
      have hderiv_id : deriv id = (fun _ : ℝ => 1) := by
        funext x
        simp
      rw [iteratedDeriv_succ', hderiv_id, iteratedDeriv_const, hentry]
      simp
      exact DI.zero_mem

private lemma isTaylorJet_getD {f : ℝ → ℝ} {s0 : ℝ} {ds : List DI}
    (hf : IsTaylorJet f s0 ds) (k : ℕ) (hk : k < ds.length) :
    DI.mem (iteratedDeriv k f s0 / (k.factorial : ℝ)) (ds.getD k DI.zero) :=
  hf k hk

private lemma isTaylorJet_add {f g : ℝ → ℝ} {s0 : ℝ} {df dg : List DI}
    (hfC : ContDiff ℝ ⊤ f) (hgC : ContDiff ℝ ⊤ g)
    (hf : IsTaylorJet f s0 df) (hg : IsTaylorJet g s0 dg) :
    IsTaylorJet (f + g) s0 (JAdd df dg) := by
  intro k hk
  have hk' : k < min df.length dg.length := by simpa [JAdd] using hk
  have hk1 : k < df.length := lt_of_lt_of_le hk' (min_le_left _ _)
  have hk2 : k < dg.length := lt_of_lt_of_le hk' (min_le_right _ _)
  simp only [JAdd, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2, Option.getD_some]
  rw [iteratedDeriv_add (hfC.contDiffAt.of_le (le_top)) (hgC.contDiffAt.of_le (le_top)), add_div]
  exact DI.add_mem
    (by simpa [List.getD_eq_getElem?_getD, hk1] using hf k hk1)
    (by simpa [List.getD_eq_getElem?_getD, hk2] using hg k hk2)

private lemma isTaylorJet_neg {f : ℝ → ℝ} {s0 : ℝ} {df : List DI}
    (hf : IsTaylorJet f s0 df) :
    IsTaylorJet (-f) s0 (JNeg df) := by
  intro k hk
  have hk1 : k < df.length := by simpa [JNeg] using hk
  simp only [JNeg, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hk1, Option.map_some, Option.getD_some]
  rw [iteratedDeriv_neg, neg_div]
  exact DI.neg_mem (by simpa [List.getD_eq_getElem?_getD, hk1] using hf k hk1)

private lemma isTaylorJet_sub {f g : ℝ → ℝ} {s0 : ℝ} {df dg : List DI}
    (hfC : ContDiff ℝ ⊤ f) (hgC : ContDiff ℝ ⊤ g)
    (hf : IsTaylorJet f s0 df) (hg : IsTaylorJet g s0 dg) :
    IsTaylorJet (f - g) s0 (JSub df dg) := by
  rw [sub_eq_add_neg]
  exact isTaylorJet_add hfC hgC.neg hf (isTaylorJet_neg hg)

private lemma isTaylorJet_scale {c : ℝ} {dc : DI} (hc : DI.mem c dc)
    {f : ℝ → ℝ} {s0 : ℝ} {df : List DI} (hf : IsTaylorJet f s0 df) :
    IsTaylorJet (fun x => c * f x) s0 (JScale dc df) := by
  intro k hk
  have hk1 : k < df.length := by simpa [JScale] using hk
  simp only [JScale, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hk1, Option.map_some, Option.getD_some]
  rw [iteratedDeriv_const_mul_field, mul_div_assoc]
  exact DI.mul_mem hc (by simpa [List.getD_eq_getElem?_getD, hk1] using hf k hk1)

private lemma isTaylorJet_mul {f g : ℝ → ℝ} {s0 : ℝ} {df dg : List DI}
    (hlen : df.length = dg.length)
    (hfC : ContDiff ℝ ⊤ f) (hgC : ContDiff ℝ ⊤ g)
    (hf : IsTaylorJet f s0 df) (hg : IsTaylorJet g s0 dg) :
    IsTaylorJet (f * g) s0 (JMul df dg) := by
  intro n hn
  have hn1 : n < df.length := by simpa [JMul] using hn
  simp only [JMul, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hn1, Option.map_some, Option.getD_some]
  have hmul := iteratedDeriv_mul (hfC.contDiffAt.of_le (le_top)) (hgC.contDiffAt.of_le (le_top)) (x := s0) (n := n)
  rw [hmul, Finset.sum_div]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((n.choose k : ℝ) * iteratedDeriv k f s0 * iteratedDeriv (n - k) g s0) / (n.factorial : ℝ) =
        (iteratedDeriv k f s0 / (k.factorial : ℝ)) * (iteratedDeriv (n - k) g s0 / ((n - k).factorial : ℝ)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk_le : k ≤ n := by omega
    have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
    have h1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2 : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have h3 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [h1, h2, h3]
    rw [← hch]
    ring
  rw [Finset.sum_congr rfl hterm]
  suffices h : ∀ m ≤ n + 1,
      DI.mem (∑ k ∈ Finset.range m,
          (iteratedDeriv k f s0 / (k.factorial : ℝ)) * (iteratedDeriv (n - k) g s0 / ((n - k).factorial : ℝ)))
        ((List.range m).foldl (fun acc k => acc.add ((df.getD k DI.zero).mul (dg.getD (n - k) DI.zero))) DI.zero) by
    exact h (n + 1) le_rfl
  intro m hm
  induction m with
  | zero => simpa using DI.zero_mem
  | succ m ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hm1 : m < df.length := by omega
    have hm2 : n - m < dg.length := by omega
    exact DI.add_mem (ih (by omega)) (DI.mul_mem (hf m hm1) (hg (n - m) hm2))

private lemma isTaylorJet_mul_local {f g : ℝ → ℝ} {s0 : ℝ} {df dg : List DI}
    (hlen : df.length = dg.length)
    (hfC : ContDiffAt ℝ df.length f s0) (hgC : ContDiffAt ℝ dg.length g s0)
    (hf : IsTaylorJet f s0 df) (hg : IsTaylorJet g s0 dg) :
    IsTaylorJet (f * g) s0 (JMul df dg) := by
  intro n hn
  have hn1 : n < df.length := by simpa [JMul] using hn
  simp only [JMul, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hn1, Option.map_some, Option.getD_some]
  have hmul := iteratedDeriv_mul
    (hfC.of_le (by exact_mod_cast Nat.le_of_lt hn1))
    (hgC.of_le (by rw [← hlen]; exact_mod_cast Nat.le_of_lt hn1))
    (x := s0) (n := n)
  rw [hmul, Finset.sum_div]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((n.choose k : ℝ) * iteratedDeriv k f s0 * iteratedDeriv (n - k) g s0) /
        (n.factorial : ℝ) =
        (iteratedDeriv k f s0 / (k.factorial : ℝ)) *
          (iteratedDeriv (n - k) g s0 / ((n - k).factorial : ℝ)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk_le : k ≤ n := by omega
    have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
        (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
    have h1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2 : ((n - k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have h3 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [h1, h2, h3]
    rw [← hch]
    ring
  rw [Finset.sum_congr rfl hterm]
  suffices h : ∀ m ≤ n + 1,
      DI.mem (∑ k ∈ Finset.range m,
          (iteratedDeriv k f s0 / (k.factorial : ℝ)) *
            (iteratedDeriv (n - k) g s0 / ((n - k).factorial : ℝ)))
        ((List.range m).foldl (fun acc k =>
          acc.add ((df.getD k DI.zero).mul (dg.getD (n - k) DI.zero))) DI.zero) by
    exact h (n + 1) le_rfl
  intro m hm
  induction m with
  | zero => simpa using DI.zero_mem
  | succ m ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    have hm1 : m < df.length := by omega
    have hm2 : n - m < dg.length := by rw [← hlen]; omega
    exact DI.add_mem (ih (by omega)) (DI.mul_mem (hf m hm1) (hg (n - m) hm2))

private lemma isTaylorJet_inv {f g : ℝ → ℝ} {s0 : ℝ} {df : List DI}
    (hfC : ContDiff ℝ ⊤ f) (hgC : ContDiffAt ℝ df.length g s0)
    (hfg : ∀ᶠ x in nhds s0, f x * g x = 1)
    (hf : IsTaylorJet f s0 df)
    (h0 : 0 < (df.getD 0 DI.zero).lo) :
    IsTaylorJet g s0 (JInv df) := by
  cases hlen : df.length with
  | zero =>
    intro k hk
    simp [JInv, hlen] at hk
  | succ m =>
    have hf0 : DI.mem (f s0) (df.getD 0 DI.zero) := by simpa using hf 0 (by omega)
    have hfg0 : f s0 * g s0 = 1 := hfg.self_of_nhds
    have hf0_ne : f s0 ≠ 0 := left_ne_zero_of_mul_eq_one hfg0
    have hg0_eq : g s0 = (f s0)⁻¹ := eq_inv_of_mul_eq_one_right hfg0
    have hg0 : DI.mem (g s0) (df.getD 0 DI.zero).inv := by
      rw [hg0_eq]
      exact DI.inv_mem h0 hf0
    have hloop : ∀ k : ℕ, ∀ acc : List DI,
        acc.length + k = m + 1 →
        0 < acc.length →
        IsTaylorJet g s0 acc →
        IsTaylorJet g s0 (JInv.loop df (df.getD 0 DI.zero).inv k acc) := by
      intro k
      induction k with
      | zero => intro acc _ _ hacc; simpa [JInv.loop] using hacc
      | succ k ih =>
        intro acc hsum hpos hacc
        simp only [JInv.loop]
        apply ih _ (by simp; omega) (by simp)
        intro i hi
        by_cases hi' : i < acc.length
        · simpa [List.getD_eq_getElem?_getD, hi', List.getElem?_append_left] using hacc i hi'
        · have hi_eq : i = acc.length := by simp at hi; omega
          subst hi_eq
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          have hn_pos : 0 < acc.length := hpos
          have hn_le : acc.length ≤ df.length := by omega
          have hderiv0 : iteratedDeriv acc.length (f * g) s0 = 0 := by
            have hcongr : (f * g) =ᶠ[nhds s0] fun _ => (1 : ℝ) := hfg
            rw [hcongr.iteratedDeriv_eq]
            rw [iteratedDeriv_const]
            simp [hn_pos.ne']
          have hmul := iteratedDeriv_mul (hfC.contDiffAt.of_le (le_top))
            (hgC.of_le (by exact_mod_cast hn_le)) (x := s0) (n := acc.length)
          rw [hderiv0] at hmul
          have hsplit : ∑ k ∈ Finset.range (acc.length + 1),
              (acc.length.choose k : ℝ) * iteratedDeriv k f s0 * iteratedDeriv (acc.length - k) g s0 =
              f s0 * iteratedDeriv acc.length g s0 +
              ∑ k' ∈ Finset.range acc.length,
                (acc.length.choose (k' + 1) : ℝ) * iteratedDeriv (k' + 1) f s0 *
                  iteratedDeriv (acc.length - (k' + 1)) g s0 := by
            rw [Finset.sum_range_succ']
            simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero]
            ring
          rw [hsplit] at hmul
          have hrec : iteratedDeriv acc.length g s0 / (acc.length.factorial : ℝ) =
              -(∑ k' ∈ Finset.range acc.length,
                  (iteratedDeriv (k' + 1) f s0 / ((k' + 1).factorial : ℝ)) *
                    (iteratedDeriv (acc.length - (k' + 1)) g s0 / ((acc.length - (k' + 1)).factorial : ℝ))) *
                (f s0)⁻¹ := by
            have hsum_eq : ∑ k' ∈ Finset.range acc.length,
                  (iteratedDeriv (k' + 1) f s0 / ((k' + 1).factorial : ℝ)) *
                    (iteratedDeriv (acc.length - (k' + 1)) g s0 / ((acc.length - (k' + 1)).factorial : ℝ)) =
                (∑ k' ∈ Finset.range acc.length,
                  (acc.length.choose (k' + 1) : ℝ) * iteratedDeriv (k' + 1) f s0 *
                    iteratedDeriv (acc.length - (k' + 1)) g s0) / (acc.length.factorial : ℝ) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun k' hk' => ?_
              rw [Finset.mem_range] at hk'
              have hk_le : k' + 1 ≤ acc.length := by omega
              have hch : (acc.length.choose (k' + 1) : ℝ) * ((k' + 1).factorial : ℝ) *
                  ((acc.length - (k' + 1)).factorial : ℝ) = (acc.length.factorial : ℝ) := by
                exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
              have h1 : ((k' + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              have h2 : ((acc.length - (k' + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              have h3 : (acc.length.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              field_simp [h1, h2, h3]
              rw [← hch]
              ring
            rw [hsum_eq]
            have h3 : (acc.length.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hmul' : f s0 * iteratedDeriv acc.length g s0 =
                -(∑ k' ∈ Finset.range acc.length,
                  (acc.length.choose (k' + 1) : ℝ) * iteratedDeriv (k' + 1) f s0 *
                    iteratedDeriv (acc.length - (k' + 1)) g s0) := by linarith
            field_simp [hf0_ne, h3]
            linarith [hmul']
          rw [hrec]
          suffices hs : ∀ r ≤ acc.length,
              DI.mem (∑ k' ∈ Finset.range r,
                  (iteratedDeriv (k' + 1) f s0 / ((k' + 1).factorial : ℝ)) *
                    (iteratedDeriv (acc.length - (k' + 1)) g s0 / ((acc.length - (k' + 1)).factorial : ℝ)))
                ((List.range r).foldl (fun accS k' =>
                  accS.add ((df.getD (k' + 1) DI.zero).mul (acc.getD (acc.length - (k' + 1)) DI.zero))) DI.zero) by
            exact DI.mul_mem (DI.neg_mem (hs acc.length le_rfl)) (DI.inv_mem h0 hf0)
          intro r hr
          induction r with
          | zero => simpa using DI.zero_mem
          | succ r ihr =>
            rw [Finset.sum_range_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            have hr1 : r + 1 < df.length := by omega
            have hr2 : acc.length - (r + 1) < acc.length := by omega
            exact DI.add_mem (ihr (by omega)) (DI.mul_mem (hf (r + 1) hr1) (hacc (acc.length - (r + 1)) hr2))
    simpa [JInv, hlen] using hloop m [(df.getD 0 DI.zero).inv] (by simp; omega) (by simp) fun i hi => by
      have : i = 0 := by simp at hi; omega
      subst this; simpa using hg0

private lemma isTaylorJet_exp {f : ℝ → ℝ} {s0 : ℝ} {df : List DI}
    (hfC : ContDiff ℝ ⊤ f)
    (hf : IsTaylorJet f s0 df)
    (h0 : (df.getD 0 DI.zero).absMax ≤ 10 * diScale) :
    IsTaylorJet (fun x => Real.exp (f x)) s0 (JExp df) := by
  cases hlen : df.length with
  | zero =>
    intro k hk
    simp [JExp, hlen] at hk
  | succ m =>
    have hf0 : DI.mem (f s0) (df.getD 0 DI.zero) := by simpa using hf 0 (by omega)
    have he0 : DI.mem (Real.exp (f s0)) (df.getD 0 DI.zero).exp := DI.exp_mem_of_absMax h0 hf0
    have hloop : ∀ k : ℕ, ∀ acc : List DI,
        acc.length + k = m + 1 →
        0 < acc.length →
        IsTaylorJet (fun x => Real.exp (f x)) s0 acc →
        IsTaylorJet (fun x => Real.exp (f x)) s0 (JExp.loop df k acc) := by
      intro k
      induction k with
      | zero => intro acc _ _ hacc; simpa [JExp.loop] using hacc
      | succ k ih =>
        intro acc hsum hpos hacc
        simp only [JExp.loop]
        apply ih _ (by simp; omega) (by simp)
        intro i hi
        by_cases hi' : i < acc.length
        · simpa [List.getD_eq_getElem?_getD, hi', List.getElem?_append_left] using hacc i hi'
        · have hi_eq : i = acc.length := by simp at hi; omega
          subst hi_eq
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          have hn_pos : 0 < acc.length := hpos
          have hderiv_exp : deriv (fun x => Real.exp (f x)) = deriv f * (fun x => Real.exp (f x)) := by
            ext x
            rw [Pi.mul_apply, mul_comm]
            exact ((hfC.differentiable (by simp)).differentiableAt.hasDerivAt.exp).deriv
          have hn_eq : acc.length = (acc.length - 1) + 1 := by omega
          have hiter : iteratedDeriv acc.length (fun x => Real.exp (f x)) s0 =
              iteratedDeriv (acc.length - 1) (deriv f * (fun x => Real.exp (f x))) s0 := by
            conv_lhs => rw [hn_eq, iteratedDeriv_succ', hderiv_exp]
          have hmul := iteratedDeriv_mul
            (hfC.contDiffAt.derivWithin (by simp))
            ((Real.contDiff_exp.comp hfC).contDiffAt.of_le (le_top))
            (x := s0) (n := acc.length - 1)
          have hrec : iteratedDeriv acc.length (fun x => Real.exp (f x)) s0 / (acc.length.factorial : ℝ) =
              (∑ k' ∈ Finset.range acc.length,
                  (((k' + 1 : ℕ) : ℝ) * (iteratedDeriv (k' + 1) f s0 / ((k' + 1).factorial : ℝ))) *
                    (iteratedDeriv (acc.length - (k' + 1)) (fun x => Real.exp (f x)) s0 /
                      ((acc.length - (k' + 1)).factorial : ℝ))) *
                ((1 / (acc.length : ℚ) : ℚ) : ℝ) := by
            rw [hiter]
            have hmul' : iteratedDeriv (acc.length - 1)
                (deriv f * (fun x => Real.exp (f x))) s0 =
                ∑ i ∈ Finset.range (acc.length - 1 + 1),
                  ((acc.length - 1).choose i : ℝ) * iteratedDeriv i (deriv f) s0 *
                    iteratedDeriv (acc.length - 1 - i) (fun x => Real.exp (f x)) s0 := by
              simpa [Function.comp_def] using hmul
            rw [hmul']
            have hn_cast : (acc.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
            have hfact_n : (acc.length.factorial : ℝ) = (acc.length : ℝ) * ((acc.length - 1).factorial : ℝ) := by
              conv_lhs => rw [hn_eq, Nat.factorial_succ]
              push_cast
              exact congrArg (fun z : ℝ => z * ((acc.length - 1).factorial : ℝ))
                (by exact_mod_cast hn_eq.symm)
            have hsum_eq : ∑ k' ∈ Finset.range acc.length,
                  (((k' + 1 : ℕ) : ℝ) * (iteratedDeriv (k' + 1) f s0 / ((k' + 1).factorial : ℝ))) *
                    (iteratedDeriv (acc.length - (k' + 1)) (fun x => Real.exp (f x)) s0 /
                      ((acc.length - (k' + 1)).factorial : ℝ)) =
                (∑ k' ∈ Finset.range ((acc.length - 1) + 1),
                  ((acc.length - 1).choose k' : ℝ) * iteratedDeriv k' (deriv f) s0 *
                    iteratedDeriv (acc.length - 1 - k') (fun x => Real.exp (f x)) s0) /
                  ((acc.length - 1).factorial : ℝ) := by
              rw [← hn_eq, Finset.sum_div]
              refine Finset.sum_congr rfl fun k' hk' => ?_
              rw [Finset.mem_range] at hk'
              have hk_le : k' ≤ acc.length - 1 := by omega
              have hch : ((acc.length - 1).choose k' : ℝ) * (k'.factorial : ℝ) *
                  ((acc.length - 1 - k').factorial : ℝ) = ((acc.length - 1).factorial : ℝ) := by
                exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
              have h1 : (k'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              have h2 : ((acc.length - 1 - k').factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              have h3 : ((acc.length - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              have h4 : ((k' + 1).factorial : ℝ) = ((k' + 1 : ℕ) : ℝ) * (k'.factorial : ℝ) := by
                rw [Nat.factorial_succ]; push_cast; ring
              have hder : iteratedDeriv k' (deriv f) s0 = iteratedDeriv (k' + 1) f s0 := by
                rw [← iteratedDeriv_succ']
              have hsub : acc.length - (k' + 1) = acc.length - 1 - k' := by omega
              rw [hder, hsub, h4]
              field_simp [h1, h2, h3, show ((k' + 1 : ℕ) : ℝ) ≠ 0 by positivity]
              rw [← hch]
              ring
            rw [hsum_eq, hfact_n]
            push_cast
            field_simp [hn_cast, show ((acc.length - 1).factorial : ℝ) ≠ 0 by positivity]
          rw [hrec]
          suffices hs : ∀ r ≤ acc.length,
              DI.mem (∑ k' ∈ Finset.range r,
                  (((k' + 1 : ℕ) : ℝ) * (iteratedDeriv (k' + 1) f s0 / ((k' + 1).factorial : ℝ))) *
                    (iteratedDeriv (acc.length - (k' + 1)) (fun x => Real.exp (f x)) s0 /
                      ((acc.length - (k' + 1)).factorial : ℝ)))
                ((List.range r).foldl (fun accS (k' : ℕ) =>
                  accS.add (((DI.ofRat ((k' + 1 : ℕ) : ℚ)).mul (df.getD (k' + 1) DI.zero)).mul
                    (acc.getD (acc.length - (k' + 1)) DI.zero))) DI.zero) by
            exact DI.mul_mem (hs acc.length le_rfl) (DI.ofRat_mem _)
          intro r hr
          induction r with
          | zero => simpa using DI.zero_mem
          | succ r ihr =>
            rw [Finset.sum_range_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            have hr1 : r + 1 < df.length := by omega
            have hr2 : acc.length - (r + 1) < acc.length := by omega
            exact DI.add_mem (ihr (by omega))
              (DI.mul_mem (DI.mul_mem (by simpa using DI.ofRat_mem ((r + 1 : ℕ) : ℚ)) (hf (r + 1) hr1))
                (hacc (acc.length - (r + 1)) hr2))
    simpa [JExp, hlen] using hloop m [(df.getD 0 DI.zero).exp] (by simp; omega) (by simp) fun i hi => by
      have : i = 0 := by simp at hi; omega
      subst this; simpa using he0

private lemma contDiff_rpsEval (xs : List ℝ) : ContDiff ℝ ⊤ (rpsEval xs) := by
  unfold rpsEval
  exact ContDiff.sum fun k _ => (contDiff_const.mul (contDiff_id.pow k))

private lemma iteratedDeriv_pow_eq (k i : ℕ) (x : ℝ) :
    iteratedDeriv i (fun t : ℝ => t ^ k) x =
      if i ≤ k then (Nat.descFactorial k i : ℝ) * x ^ (k - i) else 0 := by
  rw [iteratedDeriv_pow]
  split_ifs with h
  · rfl
  · have hz : Nat.descFactorial k i = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp [hz]

private lemma iteratedDeriv_rpsEval_shifted_binomial (xs : List ℝ) (i : ℕ) (s0 : ℝ) :
    iteratedDeriv i (rpsEval xs) s0 / (i.factorial : ℝ) =
      ∑ k ∈ Finset.range xs.length,
        (Nat.choose k i : ℝ) * xs.getD k 0 * s0 ^ (k - i) := by
  unfold rpsEval
  rw [iteratedDeriv_fun_sum (I := Finset.range xs.length)]
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    have hfact : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfact]
    push_cast
    ring
  · intro k hk
    exact (contDiff_const.mul (contDiff_id.pow k)).contDiffAt

private lemma jAt_pows_sound {s0 : ℝ} {ds0 : DI} (hs0 : DI.mem s0 ds0) :
    ∀ m : ℕ, ∀ acc : List DI,
      0 < acc.length →
      (∀ j < acc.length, DI.mem (s0 ^ j) (acc.getD j DI.zero)) →
      ∀ j < (jAt.pows ds0 m acc).length,
        DI.mem (s0 ^ j) ((jAt.pows ds0 m acc).getD j DI.zero) := by
  intro m
  induction m with
  | zero => intro acc _ hacc j hj; simpa [jAt.pows] using hacc j hj
  | succ m ih =>
    intro acc hpos hacc j hj
    simp only [jAt.pows] at hj ⊢
    apply ih _ (by simp) _ j hj
    intro i hi
    by_cases hi' : i < acc.length
    · simpa [List.getD_eq_getElem?_getD, hi', List.getElem?_append_left] using hacc i hi'
    · have hi_eq : i = acc.length := by simp at hi; omega
      subst hi_eq
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hpow_eq : s0 ^ acc.length = s0 ^ (acc.length - 1) * s0 := by
        conv_lhs => rw [show acc.length = (acc.length - 1) + 1 by omega, pow_succ]
      rw [hpow_eq]
      exact DI.mul_mem (hacc (acc.length - 1) (by omega)) hs0

private lemma jAt_pows_length (x : DI) (acc : List DI) (m : ℕ) :
    (jAt.pows x m acc).length = acc.length + m := by
  induction m generalizing acc with
  | zero => simp [jAt.pows]
  | succ m ih =>
    simp only [jAt.pows]
    rw [ih, List.length_append]
    simp
    omega

private lemma jAt_shifted_fold_mem {xs : List ℝ} {dx : List DI}
    (hx : ListDIMem xs dx) {s0 : ℝ} {ds0 : DI}
    (hs0 : DI.mem s0 ds0) (i : ℕ) (hi : i ≤ dx.length) :
    DI.mem
      (∑ k ∈ Finset.range xs.length,
        (Nat.choose k i : ℝ) * xs.getD k 0 * s0 ^ (k - i))
      ((List.range (dx.length - i)).foldl (fun accS k' =>
        accS.add (((DI.ofRat ((Nat.choose (i + k') i : ℕ) : ℚ)).mul
          (dx.getD (i + k') DI.zero)).mul
          ((jAt.pows ds0 dx.length [DI.one]).getD k' DI.zero))) DI.zero) := by
  let t := jAt.pows ds0 dx.length [DI.one]
  have hpow : ∀ j < t.length, DI.mem (s0 ^ j) (t.getD j DI.zero) := by
    intro j hj
    have hone : ∀ k < [DI.one].length, DI.mem (s0 ^ k) ([DI.one].getD k DI.zero) := by
      intro k hk
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simpa using DI.one_mem
    exact jAt_pows_sound hs0 dx.length [DI.one] (by simp) hone j hj
  have hsum :
      (∑ k ∈ Finset.range xs.length,
        (Nat.choose k i : ℝ) * xs.getD k 0 * s0 ^ (k - i)) =
      ∑ k' ∈ Finset.range (dx.length - i),
        (Nat.choose (i + k') i : ℝ) * xs.getD (i + k') 0 * s0 ^ k' := by
    rw [hx.1]
    let f := fun k : ℕ =>
      (Nat.choose k i : ℝ) * xs.getD k 0 * s0 ^ (k - i)
    have hlow : (∑ k ∈ Finset.range i, f k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk' : k < i := Finset.mem_range.mp hk
      simp [f, Nat.choose_eq_zero_of_lt hk']
    rw [← Finset.sum_range_add_sum_Ico f (by omega), hlow, zero_add,
      Finset.sum_Ico_eq_sum_range]
    simp [f]
  rw [hsum]
  suffices hfold : ∀ r ≤ dx.length - i,
      DI.mem
        (∑ k' ∈ Finset.range r,
          (Nat.choose (i + k') i : ℝ) * xs.getD (i + k') 0 * s0 ^ k')
        ((List.range r).foldl (fun accS k' =>
          accS.add (((DI.ofRat ((Nat.choose (i + k') i : ℕ) : ℚ)).mul
            (dx.getD (i + k') DI.zero)).mul (t.getD k' DI.zero))) DI.zero) by
    simpa [t] using hfold (dx.length - i) le_rfl
  intro r hr
  induction r with
  | zero => simpa using DI.zero_mem
  | succ r ihr =>
    rw [Finset.sum_range_succ, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    have hrx : i + r < xs.length := by rw [hx.1]; omega
    have hrd : i + r < dx.length := by omega
    have hrt : r < t.length := by
      rw [jAt_pows_length]
      simp
      omega
    have hcoeff : DI.mem (Nat.choose (i + r) i : ℝ)
        (DI.ofRat ((Nat.choose (i + r) i : ℕ) : ℚ)) := by
      convert DI.ofRat_mem ((Nat.choose (i + r) i : ℕ) : ℚ) using 2
      norm_num
    have hterm : DI.mem
        ((Nat.choose (i + r) i : ℝ) * xs.getD (i + r) 0 * s0 ^ r)
        (((DI.ofRat ((Nat.choose (i + r) i : ℕ) : ℚ)).mul
          (dx.getD (i + r) DI.zero)).mul (t.getD r DI.zero)) := by
      exact DI.mul_mem (DI.mul_mem hcoeff (hx.2 (i + r) hrx)) (hpow r hrt)
    exact DI.add_mem (ihr (by omega)) hterm

private lemma jAt_getD_eq_fold (c : List DI) (x : DI) (n i : ℕ) (hi : i ≤ n) :
    (jAt c x n).getD i DI.zero =
      (List.range (c.length - i)).foldl (fun accS k' =>
        accS.add (((DI.ofRat ((Nat.choose (i + k') i : ℕ) : ℚ)).mul
          (c.getD (i + k') DI.zero)).mul
          ((jAt.pows x c.length [DI.one]).getD k' DI.zero))) DI.zero := by
  simp [jAt, List.getD_eq_getElem?_getD, hi]

private lemma jAt_rpsEval_deriv_mem {xs : List ℝ} {dx : List DI}
    (hx : ListDIMem xs dx) {s0 : ℝ} {ds0 : DI}
    (hs0 : DI.mem s0 ds0) (n i : ℕ)
    (hi : i ≤ n) (hdegree : i ≤ dx.length) :
    DI.mem (iteratedDeriv i (rpsEval xs) s0 / (i.factorial : ℝ))
      ((jAt dx ds0 n).getD i DI.zero) := by
  rw [iteratedDeriv_rpsEval_shifted_binomial]
  rw [jAt_getD_eq_fold dx ds0 n i hi]
  exact jAt_shifted_fold_mem hx hs0 i hdegree

private lemma isTaylorJet_rpsEval_jAt {xs : List ℝ} {dx : List DI}
    (hx : ListDIMem xs dx) {s0 : ℝ} {ds0 : DI}
    (hs0 : DI.mem s0 ds0) (n : ℕ) :
    IsTaylorJet (rpsEval xs) s0 (jAt dx ds0 n) := by
  intro i hi
  have hin : i ≤ n := by simp [jAt] at hi; omega
  by_cases hdegree : i ≤ dx.length
  · exact jAt_rpsEval_deriv_mem hx hs0 n i hin hdegree
  · have hsum :
        (∑ k ∈ Finset.range xs.length,
          (Nat.choose k i : ℝ) * xs.getD k 0 * s0 ^ (k - i)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hkx : k < xs.length := Finset.mem_range.mp hk
      have hkdx : k < dx.length := by rw [← hx.1]; omega
      have hchoose : Nat.choose k i = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hchoose]
    have hderiv : iteratedDeriv i (rpsEval xs) s0 / (i.factorial : ℝ) = 0 := by
      rw [iteratedDeriv_rpsEval_shifted_binomial, hsum]
    have hentry : (jAt dx ds0 n).getD i DI.zero = DI.zero := by
      rw [jAt_getD_eq_fold dx ds0 n i hin]
      simp [Nat.sub_eq_zero_of_le (Nat.le_of_lt (by omega : dx.length < i))]
    rw [hderiv, hentry]
    exact DI.zero_mem

private lemma isTaylorJet_deriv_rpsEval {xs : List ℝ} {dx : List DI}
    (hx : ListDIMem xs dx) {s0 : ℝ} {ds0 : DI}
    (hs0 : DI.mem s0 ds0) (n : ℕ) :
    IsTaylorJet (deriv (rpsEval xs)) s0 (jAt (jDiff dx) ds0 n) := by
  have hderiv : deriv (rpsEval xs) = rpsEval (rpsDeriv xs) := by
    funext x
    exact (rpsEval_hasDerivAt xs x).deriv
  rw [hderiv]
  exact isTaylorJet_rpsEval_jAt (listDIMem_deriv hx) hs0 n

private lemma isTaylorJet_tailF {S P W : ℝ → ℝ} {s0 : ℝ}
    {dS dP dW : List DI}
    (hSP : dS.length = dP.length) (hSW : dS.length = dW.length)
    (hSpos : 0 < dS.length)
    (hSC : ContDiff ℝ ⊤ S) (hPC : ContDiff ℝ ⊤ P) (hWC : ContDiff ℝ ⊤ W)
    (hS : IsTaylorJet S s0 dS) (hP : IsTaylorJet P s0 dP) (hW : IsTaylorJet W s0 dW)
    (hone : IsTaylorJet (fun _ : ℝ => 1) s0
      (DI.one :: List.replicate (dS.length - 1) DI.zero))
    (hd0 : 0 < ((JAdd (DI.one :: List.replicate (dS.length - 1) DI.zero)
      (JScale (DI.ofRat (5 / 4)) (JMul dS dP))).getD 0 DI.zero).lo) :
    IsTaylorJet (fun x => tailF 0 (S x) (P x) (W x)) s0
      (JMul
        (JSub dP (JScale (DI.ofRat (5 / 4)) (JMul dS dW)))
        (JInv (JAdd (DI.one :: List.replicate (dS.length - 1) DI.zero)
          (JScale (DI.ofRat (5 / 4)) (JMul dS dP))))) := by
  let oneJ := DI.one :: List.replicate (dS.length - 1) DI.zero
  let bInv := DI.ofRat (5 / 4)
  let dJ := JAdd oneJ (JScale bInv (JMul dS dP))
  let den : ℝ → ℝ := fun x => 1 + (5 / 4 : ℝ) * (S x * P x)
  let denInv : ℝ → ℝ := fun x => (den x)⁻¹
  let num : ℝ → ℝ := fun x => P x - (5 / 4 : ℝ) * (S x * W x)
  have hbInv : DI.mem (5 / 4 : ℝ) bInv := by simpa [bInv] using DI.ofRat_mem (5 / 4)
  have hSPjet := isTaylorJet_mul hSP hSC hPC hS hP
  have hdScale := isTaylorJet_scale hbInv hSPjet
  have hdScaleC : ContDiff ℝ ⊤ (fun x => (5 / 4 : ℝ) * (S * P) x) :=
    contDiff_const.mul (hSC.mul hPC)
  have hdenC : ContDiff ℝ ⊤ den := by
    dsimp [den]
    fun_prop
  have hdenJet : IsTaylorJet den s0 dJ := by
    exact isTaylorJet_add contDiff_const hdScaleC hone hdScale
  have honeLen : oneJ.length = dS.length := by
    simp only [oneJ, List.length_cons, List.length_replicate]
    omega
  have hdenlen : dJ.length = dS.length := by
    simp [dJ, JAdd, JScale, JMul, honeLen]
  have hden0 : DI.mem (den s0) (dJ.getD 0 DI.zero) := by
    have hidx : 0 < dJ.length := by rw [hdenlen]; exact hSpos
    simpa [IsTaylorJet, iteratedDeriv_zero, Nat.factorial_zero, div_one] using hdenJet 0 hidx
  have hscale_pos : 0 < (2 : ℝ) ^ (-192 : ℤ) := di_scale_pos
  have hden_pos : 0 < den s0 := by
    have hlo : 0 < (dJ.getD 0 DI.zero).lo := by
      simpa [dJ, oneJ, bInv] using hd0
    have hmul : 0 < (dJ.getD 0 DI.zero).lo * (2 : ℝ) ^ (-192 : ℤ) :=
      mul_pos (by exact_mod_cast hlo) hscale_pos
    dsimp [DI.mem] at hden0
    linarith
  have hden_ne : den s0 ≠ 0 := hden_pos.ne'
  have hdenInvC : ContDiffAt ℝ dJ.length denInv s0 := by
    exact (hdenC.contDiffAt.inv hden_ne).of_le (by simp)
  have hdenInvEq : ∀ᶠ x in nhds s0, den x * denInv x = 1 := by
    filter_upwards [hdenC.continuous.continuousAt.eventually_ne hden_ne] with x hx
    exact mul_inv_cancel₀ hx
  have hinv := isTaylorJet_inv hdenC hdenInvC hdenInvEq hdenJet (by
    simpa [dJ, oneJ, bInv] using hd0)
  have hSWjet := isTaylorJet_mul hSW hSC hWC hS hW
  have hnumScale := isTaylorJet_scale hbInv hSWjet
  have hnumScaleC : ContDiff ℝ ⊤ (fun x => (5 / 4 : ℝ) * (S * W) x) :=
    contDiff_const.mul (hSC.mul hWC)
  have hnumC : ContDiff ℝ ⊤ num := by
    dsimp [num]
    fun_prop
  have hnumJet : IsTaylorJet num s0
      (JSub dP (JScale bInv (JMul dS dW))) := by
    exact isTaylorJet_sub hPC hnumScaleC hP hnumScale
  have hnumLen : (JSub dP (JScale bInv (JMul dS dW))).length = (JInv dJ).length := by
    simp [JInv_length, hdenlen, JSub, JAdd, JNeg, JScale, JMul, hSP]
  have hdenInvCLen : ContDiffAt ℝ (JInv dJ).length denInv s0 := by
    rwa [JInv_length]
  have hmulJet := isTaylorJet_mul_local hnumLen
    (hnumC.contDiffAt.of_le (by simp)) hdenInvCLen hnumJet hinv
  have heq : (fun x => tailF 0 (S x) (P x) (W x)) = num * denInv := by
    funext x
    simp [tailF, den, num, denInv, b_zero, beta_zero, sigma_zero, div_eq_mul_inv]
    ring
  simpa [heq, dJ, oneJ, bInv] using hmulJet

/-! ### The order-29 derivatives of the two tail defects -/

def DI.toInterval (d : DI) : IntervalRat :=
  let a := (d.lo : ℚ) / (diScale : ℚ)
  let b := (d.hi : ℚ) / (diScale : ℚ)
  ⟨min a b, max a b, (min_le_left _ _).trans (le_max_left _ _)⟩

lemma DI.mem_toInterval {d : DI} {x : ℝ} (hx : DI.mem x d) : x ∈ d.toInterval := by
  have hscale (n : ℤ) :
      (((n : ℚ) / (diScale : ℚ) : ℚ) : ℝ) = (n : ℝ) * (2 : ℝ) ^ (-192 : ℤ) := by
    norm_num [diScale, div_eq_mul_inv]
  rw [IntervalRat.mem_def]
  refine ⟨(Rat.cast_le.mpr (min_le_left _ _)).trans ?_,
    ?_⟩
  · simpa only [hscale] using hx.1
  · exact (by simpa only [hscale] using hx.2 : x ≤ (((d.hi : ℚ) / (diScale : ℚ) : ℚ) : ℝ)).trans
      (Rat.cast_le.mpr (le_max_right _ _))

private def intervalJet (ds : List DI) : TaylorJet :=
  Array.ofFn fun i : Fin 30 => (ds.getD i DI.zero).toInterval

private lemma read_intervalJet (ds : List DI) {j : ℕ} (hj : j ≤ 29) :
    readJet (intervalJet ds) j = (ds.getD j DI.zero).toInterval := by
  simp [readJet, intervalJet, show j < 30 by omega]

private lemma isTaylorJet_const_value {c : ℝ} {a : DI} (ha : DI.mem c a) (s : ℝ) (n : ℕ) :
    IsTaylorJet (fun _ => c) s (a :: List.replicate n DI.zero) := by
  intro j hj
  cases j with
  | zero => simpa [iteratedDeriv_zero, List.getD_eq_getElem?_getD] using ha
  | succ j =>
    have hlt : j < n := by simp at hj; omega
    have hentry : (a :: List.replicate n DI.zero).getD (j + 1) DI.zero = DI.zero := by
      simp [List.getD_eq_getElem?_getD, hlt]
    rw [iteratedDeriv_const, hentry]
    simpa using DI.zero_mem

private lemma intervalJet_sound {f : ℝ → ℝ} {s : ℝ} {ds : List DI}
    (hJ : IsTaylorJet f s ds) (hLen : ds.length = 30) (hf : ContDiff ℝ ⊤ f)
    (hs : s ∈ Icc 0 tailH) {j : ℕ} (hj : j ≤ 29) :
    timeCoefficient (Icc 0 tailH) s f j ∈ readJet (intervalJet ds) j := by
  rw [read_intervalJet _ hj, timeCoefficient,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc tailH_pos)
      (hf.contDiffAt.of_le (by simp)) hs]
  exact DI.mem_toInterval (hJ j (by omega))

private lemma contDiff_deriv_rpsEval (c : List ℝ) : ContDiff ℝ ⊤ (deriv (rpsEval c)) := by
  rw [show deriv (rpsEval c) = rpsEval (rpsDeriv c) from
    funext fun s => (rpsEval_hasDerivAt c s).deriv]
  exact contDiff_rpsEval _

private noncomputable def tailPolynomialEnv (p : Parameter) (s : ℝ) : ℕ → ℝ
  | 0 => s
  | 1 => rpsEval (tailPoly p 28).1 s
  | 2 => rpsEval (tailPoly p 28).2.1 s
  | 3 => rpsEval (tailPoly p 28).2.2 s
  | 4 => deriv (rpsEval (tailPoly p 28).1) s
  | 5 => deriv (rpsEval (tailPoly p 28).2.2) s
  | 6 => 2 * p 0 * Real.exp (-p 1)
  | 7 => Real.exp (((5 / 3 : ℝ) - 1) * p 1)
  | _ + 8 => 0

private theorem tailPolynomialEnv_smooth (p : Parameter) (j : ℕ) :
    ContDiff ℝ ⊤ (fun s => tailPolynomialEnv p s j) := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j
  · exact contDiff_id
  · exact contDiff_rpsEval _
  · exact contDiff_rpsEval _
  · exact contDiff_rpsEval _
  · exact contDiff_deriv_rpsEval _
  · exact contDiff_deriv_rpsEval _
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

private def tailPolynomialInput : ℕ → TaylorJet :=
  let ((ℓ, ψ, w), (ν, power, _)) := tailJPoly tailBoxEps tailBoxLogA tailBoxB 28
  fun j => intervalJet <| match j with
  | 0 => tailSpan :: DI.one :: List.replicate 28 DI.zero
  | 1 => jAt ℓ tailSpan 29
  | 2 => jAt ψ tailSpan 29
  | 3 => jAt w tailSpan 29
  | 4 => jAt (jDiff ℓ) tailSpan 29
  | 5 => jAt (jDiff w) tailSpan 29
  | 6 => ν :: List.replicate 29 DI.zero
  | 7 => power :: List.replicate 29 DI.zero
  | _ + 8 => List.replicate 30 DI.zero

private theorem tailPolynomialInput_sound {p : Parameter} (hp : p ∈ tailBox)
    {s : ℝ} (hs : s ∈ Icc 0 tailH) (v j : ℕ) (hj : j ≤ 29) :
    timeCoefficient (Icc 0 tailH) s (fun u => tailPolynomialEnv p u v) j ∈
      readJet (tailPolynomialInput v) j := by
  obtain ⟨hℓ, hψ, hw, hν, hpow, _⟩ := tailPoly_mem_tailJPoly hp 28
  have ht := tailSpan_mem hs
  have hLen (c : List DI) : (jAt c tailSpan 29).length = 30 := by simp [jAt]
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | v
  · exact intervalJet_sound (isTaylorJet_id s ht 28) (by simp) contDiff_id hs hj
  · exact intervalJet_sound (isTaylorJet_rpsEval_jAt hℓ ht 29) (hLen _) (contDiff_rpsEval _) hs hj
  · exact intervalJet_sound (isTaylorJet_rpsEval_jAt hψ ht 29) (hLen _) (contDiff_rpsEval _) hs hj
  · exact intervalJet_sound (isTaylorJet_rpsEval_jAt hw ht 29) (hLen _) (contDiff_rpsEval _) hs hj
  · exact intervalJet_sound (isTaylorJet_deriv_rpsEval hℓ ht 29) (hLen _) (contDiff_deriv_rpsEval _) hs hj
  · exact intervalJet_sound (isTaylorJet_deriv_rpsEval hw ht 29) (hLen _) (contDiff_deriv_rpsEval _) hs hj
  · exact intervalJet_sound (isTaylorJet_const_value hν s 29) (by simp) contDiff_const hs hj
  · exact intervalJet_sound (isTaylorJet_const_value hpow s 29) (by simp) contDiff_const hs hj
  · have hJ : IsTaylorJet (fun _ => 0) s (List.replicate 30 DI.zero) := by
      simpa using isTaylorJet_const_value DI.zero_mem s 29
    exact intervalJet_sound hJ (by simp) contDiff_const hs hj

local instance : Add Expr := ⟨Expr.add⟩
local instance : Sub Expr := ⟨fun x y => .add x (.neg y)⟩
local instance : Mul Expr := ⟨Expr.mul⟩
local instance : Div Expr := ⟨fun x y => .mul x (.inv y)⟩

private def tailResidualExpr (i : Fin 2) : Expr :=
  let C := Expr.const
  let s := Expr.var 0
  let ℓ := Expr.var 1
  let ψ := Expr.var 2
  let w := Expr.var 3
  let ν := Expr.var 6
  let power := Expr.var 7
  let d := C 1 + s * ψ / C (4 / 5)
  let F := (ψ - s * w / C (4 / 5)) / d
  let L := C (-1 / 4) * ψ - s * w / C (4 / 5)
  let U := C (3 / 4) + s * F / C (4 / 5)
  let J := C (3 / 4) * L - C 2 * ψ + C (15 / 8) * (s * w)
  let H := (C 1 - Expr.exp ℓ * d) * w - Expr.exp ℓ * C (1 / 4) * (ψ * ψ) -
    Expr.exp (C (5 / 3) * ℓ) * power * U - ν * J
  ![Expr.var 4 - F, C (25 / 16) * ν * (s * s) * Expr.var 5 + w - H] i

noncomputable def tailPolynomialResidual (p : Parameter) (i : Fin 2) (s : ℝ) : ℝ :=
  Expr.eval (tailPolynomialEnv p s) (tailResidualExpr i)

private theorem eval_residual_add (ρ : ℕ → ℝ) (e f : Expr) :
    Expr.eval ρ (e + f) = Expr.eval ρ e + Expr.eval ρ f := rfl

private theorem eval_residual_sub (ρ : ℕ → ℝ) (e f : Expr) :
    Expr.eval ρ (e - f) = Expr.eval ρ e - Expr.eval ρ f :=
  (sub_eq_add_neg _ _).symm

private theorem eval_residual_mul (ρ : ℕ → ℝ) (e f : Expr) :
    Expr.eval ρ (e * f) = Expr.eval ρ e * Expr.eval ρ f := rfl

private theorem eval_residual_div (ρ : ℕ → ℝ) (e f : Expr) :
    Expr.eval ρ (e / f) = Expr.eval ρ e / Expr.eval ρ f :=
  (div_eq_mul_inv _ _).symm

theorem tailPolynomialResidual_mass (p : Parameter) (s : ℝ) :
    tailPolynomialResidual p 0 s = deriv (rpsEval (tailPoly p 28).1) s -
      tailF 0 s (rpsEval (tailPoly p 28).2.1 s) (rpsEval (tailPoly p 28).2.2 s) := by
  norm_num [tailPolynomialResidual, tailResidualExpr, tailPolynomialEnv, eval_residual_sub,
    eval_residual_add, eval_residual_mul, eval_residual_div, Expr.eval_const, Expr.eval_var,
    tailF, b_zero, beta_zero, sigma_zero]

theorem tailPolynomialResidual_momentum [ProfileNormalization] (p : Parameter)
    (he : epsilon = p 0) (s : ℝ) :
    tailPolynomialResidual p 1 s = s ^ 2 * deriv (rpsEval (tailPoly p 28).2.2) s /
        tailStiffness 0 (p 1) + rpsEval (tailPoly p 28).2.2 s -
      tailRelativeForce 0 (p 1) s (rpsEval (tailPoly p 28).1 s)
        (rpsEval (tailPoly p 28).2.1 s) (rpsEval (tailPoly p 28).2.2 s) := by
  norm_num [tailPolynomialResidual, tailResidualExpr, tailPolynomialEnv, eval_residual_sub,
    eval_residual_add, eval_residual_mul, eval_residual_div, Expr.eval_const, Expr.eval_var,
    Expr.eval_exp, tailRelativeForce, tailStiffness, tailViscousScale, he, tailF, b_zero,
    beta_zero, sigma_zero, gamma, pow_two, inv_div, div_eq_mul_inv]
  ring

def tailDefectBudget : Fin 2 → ℚ := ![122 / 10 ^ 21, 923 / 10 ^ 21]

private def tailCheckedBudget (i : Fin 2) : ℚ := tailDefectBudget i - 1 / 10 ^ 27

private theorem tailCheckedBudget_lt (i : Fin 2) :
    (tailCheckedBudget i : ℝ) < (tailDefectBudget i : ℝ) := by
  have h : tailCheckedBudget i < tailDefectBudget i := by
    unfold tailCheckedBudget
    linarith
  exact_mod_cast h

private def checkTailDerivative : Bool :=
  (List.finRange 2).all fun i =>
    (expressionJet tailPolynomialInput 29 (tailResidualExpr i)).any fun J =>
      decide ((readJet J 29).maxAbs * (1 / 50 : ℚ) ^ 29 ≤ tailCheckedBudget i)

set_option maxHeartbeats 0 in
private theorem tailDerivative_checked : checkTailDerivative = true := by
  decide +native

/-- The scaled order-29 derivative bounds for the polynomial defects.
This uses the exact normalized derivatives of the reconstructed polynomials. -/
private theorem tailPolynomialResidual_deriv_checked {p : Parameter} (hp : p ∈ tailBox)
    (i : Fin 2) {s : ℝ} (hs : s ∈ Icc 0 tailH) :
    ContDiffAt ℝ ∞ (tailPolynomialResidual p i) s ∧
      |iteratedDeriv 29 (tailPolynomialResidual p i) s / (Nat.factorial 29 : ℝ)| *
        tailH ^ (29 : ℕ) ≤ (tailCheckedBudget i : ℝ) := by
  have h := List.all_eq_true.mp tailDerivative_checked i (List.mem_finRange i)
  change (expressionJet tailPolynomialInput 29 (tailResidualExpr i)).any _ = true at h
  cases hJ : expressionJet tailPolynomialInput 29 (tailResidualExpr i) with
  | none => simp [hJ] at h
  | some J =>
    simp only [hJ, Option.any_some, decide_eq_true_eq] at h
    have hhead : RadialImplosion.Numeric.expressionJetHead
        (fun v => readJet (tailPolynomialInput v) 0) (tailResidualExpr i) = some (readJet J 0) := by
      simpa [hJ] using (expressionJet_head_eq tailPolynomialInput 29 (tailResidualExpr i)).symm
    have hs₀ (x : ℝ) (hx : x ∈ Icc 0 tailH) (j : ℕ) :
        tailPolynomialEnv p x j ∈ readJet (tailPolynomialInput j) 0 := by
      simpa only [timeCoefficient_zero] using tailPolynomialInput_sound hp hx j 0 (by decide)
    have hsafe := (jetHead_sound hs₀ (tailResidualExpr i) hhead).1
    have hc : ContDiffAt ℝ ∞ (tailPolynomialResidual p i) s :=
      expression_contDiffAt hs (fun j => (tailPolynomialEnv_smooth p j).contDiffAt.of_le le_top)
        (tailResidualExpr i) hsafe
    have hm := (expressionJet_sound (uniqueDiffOn_Icc tailH_pos) hs
      (fun j => ((tailPolynomialEnv_smooth p j).of_le le_top).contDiffOn)
      (tailPolynomialInput_sound hp hs) (tailResidualExpr i) hsafe hJ).2 29 le_rfl
    change timeCoefficient (Icc 0 tailH) s (tailPolynomialResidual p i) 29 ∈ readJet J 29 at hm
    rw [timeCoefficient, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc tailH_pos)
      (hc.of_le (by simp)) hs] at hm
    have hbudget : (((readJet J 29).maxAbs * (1 / 50 : ℚ) ^ 29 : ℚ) : ℝ) ≤
        (tailCheckedBudget i : ℝ) := Rat.cast_le.mpr h
    push_cast at hbudget
    have he := mul_le_mul_of_nonneg_right (IntervalRat.abs_le_maxAbs hm)
      (pow_nonneg tailH_pos.le 29)
    exact ⟨hc, he.trans (by simpa [tailH] using hbudget)⟩

theorem tailPolynomialResidual_deriv_bound {p : Parameter} (hp : p ∈ tailBox)
    (i : Fin 2) {s : ℝ} (hs : s ∈ Icc 0 tailH) :
    ContDiffAt ℝ ∞ (tailPolynomialResidual p i) s ∧
      |iteratedDeriv 29 (tailPolynomialResidual p i) s / (Nat.factorial 29 : ℝ)| *
        tailH ^ (29 : ℕ) ≤ (tailDefectBudget i : ℝ) := by
  obtain ⟨hc, hb⟩ := tailPolynomialResidual_deriv_checked hp i hs
  exact ⟨hc, hb.trans (tailCheckedBudget_lt i).le⟩

theorem tailPolynomialResidual_lt_of_zero_jet {p : Parameter} (hp : p ∈ tailBox)
    (i : Fin 2) (hzero : ∀ j ≤ 28, iteratedDeriv j (tailPolynomialResidual p i) 0 = 0)
    {s : ℝ} (hs : s ∈ Icc 0 tailH) :
    |tailPolynomialResidual p i s| < (tailDefectBudget i : ℝ) := by
  have hpos : 0 < tailH ^ (29 : ℕ) := pow_pos tailH_pos _
  have hb (x : ℝ) (hx : x ∈ Icc 0 tailH) := tailPolynomialResidual_deriv_checked hp i hx
  have h0 := hb 0 ⟨le_rfl, tailH_pos.le⟩
  have hbound := residual_le_of_vanishing_jet (n := 28) (h := tailH)
    (M := (tailCheckedBudget i : ℝ) / tailH ^ (29 : ℕ))
    (fun x hx => ((hb x hx).1.of_le (by simp)).contDiffWithinAt)
    (h0.1.of_le (by simp)) hzero
    (fun x hx => (le_div_iff₀ hpos).mpr (hb x (Ioo_subset_Icc_self hx)).2) hs
  calc
    _ ≤ (tailCheckedBudget i : ℝ) / tailH ^ (29 : ℕ) * s ^ (29 : ℕ) := hbound
    _ ≤ (tailCheckedBudget i : ℝ) / tailH ^ (29 : ℕ) * tailH ^ (29 : ℕ) := by
      apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 _)
      exact div_nonneg (by fin_cases i <;> norm_num [tailCheckedBudget, tailDefectBudget]) hpos.le
    _ = (tailCheckedBudget i : ℝ) := div_mul_cancel₀ _ hpos.ne'
    _ < _ := tailCheckedBudget_lt i

theorem tailPolynomialResidual_le_of_zero_jet {p : Parameter} (hp : p ∈ tailBox)
    (i : Fin 2) (hzero : ∀ j ≤ 28, iteratedDeriv j (tailPolynomialResidual p i) 0 = 0)
    {s : ℝ} (hs : s ∈ Icc 0 tailH) :
    |tailPolynomialResidual p i s| ≤ (tailDefectBudget i : ℝ) :=
  (tailPolynomialResidual_lt_of_zero_jet hp i hzero hs).le

private def checkTailPolynomialValue (v : ℕ) (lo hi : ℚ) : Bool :=
  let enclosure := readJet (tailPolynomialInput v) 0
  decide (lo ≤ enclosure.lo ∧ enclosure.hi ≤ hi)

private theorem tailPolynomialValue_of_check {v : ℕ} {lo hi : ℚ}
    (h : checkTailPolynomialValue v lo hi = true) {p : Parameter} (hp : p ∈ tailBox)
    {s : ℝ} (hs : s ∈ Icc 0 tailH) : tailPolynomialEnv p s v ∈ Icc (lo : ℝ) (hi : ℝ) := by
  have hv := tailPolynomialInput_sound hp hs v 0 (by decide)
  rw [timeCoefficient_zero, IntervalRat.mem_def] at hv
  unfold checkTailPolynomialValue at h
  exact ⟨(Rat.cast_le.mpr (of_decide_eq_true h).1).trans hv.1,
    hv.2.trans (Rat.cast_le.mpr (of_decide_eq_true h).2)⟩

set_option maxHeartbeats 0 in
private theorem tailPolynomial_tube_checked :
    checkTailPolynomialValue 1 (-0.083) 0.001 = true ∧
      checkTailPolynomialValue 3 (-14.929) (-14.733) = true := by
  decide +native

/-- Uniform seed enclosures used to enclose the mass reconstruction and
to bound derivatives of the tail force on a rectangular box. -/
theorem tailPolynomial_tube {p : Parameter} (hp : p ∈ tailBox)
    {s : ℝ} (hs : s ∈ Icc 0 tailH) :
    rpsEval (tailPoly p 28).1 s ∈ Icc (-0.083 : ℝ) 0.001 ∧
      rpsEval (tailPoly p 28).2.2 s ∈ Icc (-14.929 : ℝ) (-14.733) := by
  constructor
  · have h := tailPolynomialValue_of_check tailPolynomial_tube_checked.1 hp hs
    change rpsEval (tailPoly p 28).1 s ∈ Icc _ _ at h
    norm_num at h ⊢
    exact h
  · have h := tailPolynomialValue_of_check tailPolynomial_tube_checked.2 hp hs
    change rpsEval (tailPoly p 28).2.2 s ∈ Icc _ _ at h
    norm_num at h ⊢
    exact h

/-- The polynomial approximation in the coordinates of the first tail node. -/
noncomputable def polynomialTailStart (p : Parameter) : RadialImplosion.State :=
  ![p 1 + rpsEval (tailPoly p 28).1 tailH, rpsEval (tailPoly p 28).2.1 tailH,
    rpsEval (tailPoly p 28).2.2 tailH / 16]

def tailReferenceEnclosure (j : Fin 3) : IntervalRat :=
  (tailJEndpoint (DI.ofRat (referenceTailParameter 0)) (DI.ofRat (referenceTailParameter 1))
    (DI.ofRat (referenceTailParameter 2)) j).toInterval

theorem referenceTailParameter_eq (j : Fin 3) :
    (referenceTailParameter j : ℝ) = referenceParameter j := by
  fin_cases j <;> norm_num [referenceTailParameter, referenceParameter]

set_option maxHeartbeats 0 in
private theorem tailReferenceConstants_checked :
    let e := DI.ofRat (referenceTailParameter 0)
    let l := DI.ofRat (referenceTailParameter 1)
    let ν := (DI.ofRat 2).mul (e.mul l.neg.exp)
    l.neg.absMax ≤ 10 * diScale ∧ ((DI.ofRat (2 / 3)).mul l).absMax ≤ 10 * diScale ∧
      0 < ν.lo ∧ 0 < ((DI.ofRat (16 / 25)).mul ν.inv).lo := by
  decide +native

attribute [local irreducible] tailPoly tailJPoly

/-- The checked nominal enclosure contains the true polynomial value at
the centre of the matching cube. -/
theorem polynomialTailStart_reference_mem (j : Fin 3) :
    polynomialTailStart referenceParameter j ∈ tailReferenceEnclosure j := by
  let e := DI.ofRat (referenceTailParameter 0)
  let l := DI.ofRat (referenceTailParameter 1)
  let B := DI.ofRat (referenceTailParameter 2)
  have hp (i : Fin 3) : DI.mem (referenceParameter i) (DI.ofRat (referenceTailParameter i)) := by
    rw [← referenceTailParameter_eq]
    exact DI.ofRat_mem _
  obtain ⟨hl, hp', hw, _⟩ := tailPoly_mem_tailJPoly_gen (hp 0) (hp 1) (hp 2)
    tailReferenceConstants_checked.1 tailReferenceConstants_checked.2.1
    tailReferenceConstants_checked.2.2.1 tailReferenceConstants_checked.2.2.2 28
  have hH : DI.mem tailH (DI.ofRat (1 / 50)) := by
    norm_num [tailH] at ⊢
    have h := DI.ofRat_mem (1 / 50)
    norm_num at h
    exact h
  have heval {xs : List ℝ} {dx : List DI} (h : ListDIMem xs dx) :
      DI.mem (rpsEval xs tailH) ((jAt dx (DI.ofRat (1 / 50)) 0).getD 0 DI.zero) := by
    simpa only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] using
      jAt_rpsEval_deriv_mem h hH 0 0 le_rfl (Nat.zero_le _)
  have hdiv : DI.mem ((1 : ℝ) / 16) (DI.ofRat (1 / 16)) := by
    norm_num at ⊢
    have h := DI.ofRat_mem (1 / 16)
    norm_num at h
    exact h
  apply DI.mem_toInterval
  fin_cases j
  · change DI.mem (referenceParameter 1 + rpsEval (tailPoly referenceParameter 28).1 tailH)
      ((jAt (tailJPoly e l B 28).1.1 (DI.ofRat (1 / 50)) 0).getD 0 DI.zero |>.add l)
    rw [add_comm]
    exact DI.add_mem (heval hl) (hp 1)
  · change DI.mem (rpsEval (tailPoly referenceParameter 28).2.1 tailH)
      ((jAt (tailJPoly e l B 28).1.2.1 (DI.ofRat (1 / 50)) 0).getD 0 DI.zero)
    exact heval hp'
  · change DI.mem (rpsEval (tailPoly referenceParameter 28).2.2 tailH / 16)
      ((jAt (tailJPoly e l B 28).1.2.2 (DI.ofRat (1 / 50)) 0).getD 0 DI.zero |>.mul (DI.ofRat (1 / 16)))
    rw [div_eq_mul_inv]
    exact DI.mul_mem (heval hw) (by rwa [one_div] at hdiv)

end

end TailStartVerification

end ConstantViscosity
