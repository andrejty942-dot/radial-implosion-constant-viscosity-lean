import ConstantViscosity.CenterStart
import ConstantViscosity.Matching
import ConstantViscosity.Tubes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Complex Filter Finset Metric PowerSeries Set
open scoped ContDiff Topology

namespace ConstantViscosity

section

private def diScale : ℤ := (2 : ℤ) ^ 80

private structure DI where
  lo : ℤ
  hi : ℤ
  deriving Repr, DecidableEq

private def DI.mem (x : ℝ) (a : DI) : Prop :=
  (a.lo : ℝ) * (2 : ℝ) ^ (-80 : ℤ) ≤ x ∧ x ≤ (a.hi : ℝ) * (2 : ℝ) ^ (-80 : ℤ)

private lemma di_scale_pos : (0 : ℝ) < (2 : ℝ) ^ (-80 : ℤ) := by positivity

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

private def DI.zero : DI := ⟨0, 0⟩
private def DI.one : DI := ⟨diScale, diScale⟩

private lemma DI.zero_mem : DI.mem 0 DI.zero := by
  simp [DI.mem, DI.zero]

private lemma DI.one_mem : DI.mem 1 DI.one := by
  simp only [DI.mem, DI.one, diScale]
  constructor <;> norm_num

private def DI.ofRat (q : ℚ) : DI :=
  let num := q.num * diScale
  let den := (q.den : ℤ)
  ⟨num / den, -((-num) / den)⟩

private lemma DI.ofRat_mem (q : ℚ) : DI.mem (q : ℝ) (DI.ofRat q) := by
  have hden : (0 : ℤ) < (q.den : ℤ) := Int.natCast_pos.mpr q.den_pos
  have hdenR : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast hden
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  have hfl := ediv_floor_le (q.num * diScale) (q.den : ℤ) hden
  have hce := le_ediv_ceil (q.num * diScale) (q.den : ℤ) hden
  have hpow : (diScale : ℝ) * (2 : ℝ) ^ (-80 : ℤ) = 1 := by
    norm_num [diScale]
  simp only [DI.mem, DI.ofRat]
  constructor
  · rw [hq, le_div_iff₀ hdenR]
    calc
      ((q.num * diScale / ↑q.den : ℤ) : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * ↑q.den
          = ((q.num * diScale / ↑q.den : ℤ) : ℝ) * ↑q.den * (2 : ℝ) ^ (-80 : ℤ) := by ring
      _ ≤ ((q.num * diScale : ℤ) : ℝ) * (2 : ℝ) ^ (-80 : ℤ) :=
          mul_le_mul_of_nonneg_right hfl di_scale_pos.le
      _ = (q.num : ℝ) * ((diScale : ℝ) * (2 : ℝ) ^ (-80 : ℤ)) := by push_cast; ring
      _ = (q.num : ℝ) := by rw [hpow, mul_one]
  · rw [hq, div_le_iff₀ hdenR]
    calc
      (q.num : ℝ) = (q.num : ℝ) * ((diScale : ℝ) * (2 : ℝ) ^ (-80 : ℤ)) := by rw [hpow, mul_one]
      _ = ((q.num * diScale : ℤ) : ℝ) * (2 : ℝ) ^ (-80 : ℤ) := by push_cast; ring
      _ ≤ ((-(-(q.num * diScale) / ↑q.den) : ℤ) : ℝ) * ↑q.den * (2 : ℝ) ^ (-80 : ℤ) :=
          mul_le_mul_of_nonneg_right hce di_scale_pos.le
      _ = ((-(-(q.num * diScale) / ↑q.den) : ℤ) : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * ↑q.den := by ring

private def DI.add (a b : DI) : DI := ⟨a.lo + b.lo, a.hi + b.hi⟩
private def DI.sub (a b : DI) : DI := ⟨a.lo - b.hi, a.hi - b.lo⟩
private def DI.neg (a : DI) : DI := ⟨-a.hi, -a.lo⟩

private lemma DI.add_mem {x y : ℝ} {a b : DI} (hx : DI.mem x a) (hy : DI.mem y b) :
    DI.mem (x + y) (a.add b) := by
  simp only [DI.mem, DI.add, Int.cast_add, add_mul]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

private lemma DI.sub_mem {x y : ℝ} {a b : DI} (hx : DI.mem x a) (hy : DI.mem y b) :
    DI.mem (x - y) (a.sub b) := by
  simp only [DI.mem, DI.sub, Int.cast_sub, sub_mul]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

private lemma DI.neg_mem {x : ℝ} {a : DI} (hx : DI.mem x a) :
    DI.mem (-x) a.neg := by
  simp only [DI.mem, DI.neg, Int.cast_neg, neg_mul]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

private def DI.mul (a b : DI) : DI :=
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

private lemma DI.mul_mem {x y : ℝ} {a b : DI} (hx : DI.mem x a) (hy : DI.mem y b) :
    DI.mem (x * y) (a.mul b) := by
  have hsc : (0 : ℤ) < diScale := by norm_num [diScale]
  have hpow : (diScale : ℝ) * (2 : ℝ) ^ (-80 : ℤ) = 1 := by norm_num [diScale]
  have hpow2 : (2 : ℝ) ^ (-80 : ℤ) * (2 : ℝ) ^ (-80 : ℤ) = (2 : ℝ) ^ (-160 : ℤ) := by norm_num
  have hscale : (diScale : ℝ) * (2 : ℝ) ^ (-160 : ℤ) = (2 : ℝ) ^ (-80 : ℤ) := by norm_num [diScale]
  let u := x * (2 : ℝ) ^ (80 : ℤ)
  let v := y * (2 : ℝ) ^ (80 : ℤ)
  have hu : (a.lo : ℝ) ≤ u ∧ u ≤ (a.hi : ℝ) := by
    have h1 := hx.1; have h2 := hx.2
    have hp : (2 : ℝ) ^ (-80 : ℤ) * (2 : ℝ) ^ (80 : ℤ) = 1 := by norm_num
    constructor
    · calc (a.lo : ℝ) = (a.lo : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (2 : ℝ) ^ (80 : ℤ) := by rw [mul_assoc, hp, mul_one]
        _ ≤ u := mul_le_mul_of_nonneg_right h1 (by positivity)
    · calc u ≤ (a.hi : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (2 : ℝ) ^ (80 : ℤ) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (a.hi : ℝ) := by rw [mul_assoc, hp, mul_one]
  have hv : (b.lo : ℝ) ≤ v ∧ v ≤ (b.hi : ℝ) := by
    have h1 := hy.1; have h2 := hy.2
    have hp : (2 : ℝ) ^ (-80 : ℤ) * (2 : ℝ) ^ (80 : ℤ) = 1 := by norm_num
    constructor
    · calc (b.lo : ℝ) = (b.lo : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (2 : ℝ) ^ (80 : ℤ) := by rw [mul_assoc, hp, mul_one]
        _ ≤ v := mul_le_mul_of_nonneg_right h1 (by positivity)
    · calc v ≤ (b.hi : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (2 : ℝ) ^ (80 : ℤ) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (b.hi : ℝ) := by rw [mul_assoc, hp, mul_one]
  have hb := real_interval_mul_bounds hu hv
  have hxy : x * y = (u * v) * (2 : ℝ) ^ (-160 : ℤ) := by
    dsimp [u, v]
    have hp : (2 : ℝ) ^ (80 : ℤ) * (2 : ℝ) ^ (80 : ℤ) * (2 : ℝ) ^ (-160 : ℤ) = 1 := by norm_num
    calc x * y = (x * y) * ((2 : ℝ) ^ (80 : ℤ) * (2 : ℝ) ^ (80 : ℤ) * (2 : ℝ) ^ (-160 : ℤ)) := by rw [hp, mul_one]
      _ = (x * (2 : ℝ) ^ (80 : ℤ) * (y * (2 : ℝ) ^ (80 : ℤ))) * (2 : ℝ) ^ (-160 : ℤ) := by ring
  let plo := min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))
  let phi := max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))
  have hfl := ediv_floor_le plo diScale hsc
  have hce := le_ediv_ceil phi diScale hsc
  have hplo : (plo : ℝ) ≤ u * v := by
    simpa only [plo, Int.cast_min, Int.cast_mul] using hb.1
  have hphi : u * v ≤ (phi : ℝ) := by
    simpa only [phi, Int.cast_max, Int.cast_mul] using hb.2
  simp only [DI.mem, DI.mul]
  constructor
  · calc
      ((plo / diScale : ℤ) : ℝ) * (2 : ℝ) ^ (-80 : ℤ)
          = (((plo / diScale : ℤ) : ℝ) * (diScale : ℝ)) * (2 : ℝ) ^ (-160 : ℤ) := by
              rw [mul_assoc, hscale]
      _ ≤ (plo : ℝ) * (2 : ℝ) ^ (-160 : ℤ) := mul_le_mul_of_nonneg_right hfl (by positivity)
      _ ≤ (u * v) * (2 : ℝ) ^ (-160 : ℤ) := mul_le_mul_of_nonneg_right hplo (by positivity)
      _ = x * y := hxy.symm
  · calc
      x * y = (u * v) * (2 : ℝ) ^ (-160 : ℤ) := hxy
      _ ≤ (phi : ℝ) * (2 : ℝ) ^ (-160 : ℤ) := mul_le_mul_of_nonneg_right hphi (by positivity)
      _ ≤ ((-((-phi) / diScale) : ℤ) : ℝ) * (diScale : ℝ) * (2 : ℝ) ^ (-160 : ℤ) :=
          mul_le_mul_of_nonneg_right hce (by positivity)
      _ = ((-((-phi) / diScale) : ℤ) : ℝ) * (2 : ℝ) ^ (-80 : ℤ) := by rw [mul_assoc, hscale]

private def DI.inv (a : DI) : DI :=
  let num := diScale * diScale
  ⟨num / a.hi, -((-num) / a.lo)⟩

private lemma DI.inv_mem {x : ℝ} {a : DI} (ha : 0 < a.lo) (hx : DI.mem x a) :
    DI.mem x⁻¹ a.inv := by
  have hlo : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast ha
  have hhi : (0 : ℤ) < a.hi := by
    have : (a.lo : ℝ) * (2 : ℝ) ^ (-80 : ℤ) ≤ (a.hi : ℝ) * (2 : ℝ) ^ (-80 : ℤ) := hx.1.trans hx.2
    have hlt : (a.lo : ℝ) ≤ (a.hi : ℝ) := le_of_mul_le_mul_right this di_scale_pos
    exact_mod_cast hlo.trans_le hlt
  have hhiR : (0 : ℝ) < (a.hi : ℝ) := by exact_mod_cast hhi
  have hxpos : 0 < x := lt_of_lt_of_le (mul_pos hlo di_scale_pos) hx.1
  have hfl := ediv_floor_le (diScale * diScale) a.hi hhi
  have hce := le_ediv_ceil (diScale * diScale) a.lo ha
  have hpow : (diScale : ℝ) * (2 : ℝ) ^ (-80 : ℤ) = 1 := by norm_num [diScale]
  simp only [DI.mem, DI.inv]
  constructor
  · have h1 : ((diScale * diScale / a.hi : ℤ) : ℝ) * (2 : ℝ) ^ (-80 : ℤ) ≤ (a.hi : ℝ)⁻¹ * (2 : ℝ) ^ (80 : ℤ) := by
      rw [mul_comm ((a.hi : ℝ)⁻¹), ← div_eq_mul_inv, le_div_iff₀ hhiR]
      calc
        ((diScale * diScale / a.hi : ℤ) : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (a.hi : ℝ)
            = ((diScale * diScale / a.hi : ℤ) : ℝ) * (a.hi : ℝ) * (2 : ℝ) ^ (-80 : ℤ) := by ring
        _ ≤ ((diScale * diScale : ℤ) : ℝ) * (2 : ℝ) ^ (-80 : ℤ) :=
            mul_le_mul_of_nonneg_right hfl di_scale_pos.le
        _ = (diScale : ℝ) * ((diScale : ℝ) * (2 : ℝ) ^ (-80 : ℤ)) := by push_cast; ring
        _ = (2 : ℝ) ^ (80 : ℤ) := by rw [hpow, mul_one]; norm_num [diScale]
    have h2 : (a.hi : ℝ)⁻¹ * (2 : ℝ) ^ (80 : ℤ) ≤ x⁻¹ := by
      rw [show (a.hi : ℝ)⁻¹ * (2 : ℝ) ^ (80 : ℤ) = ((a.hi : ℝ) * (2 : ℝ) ^ (-80 : ℤ))⁻¹ by
        rw [mul_inv, zpow_neg, inv_inv, mul_comm]]
      exact inv_anti₀ hxpos hx.2
    exact h1.trans h2
  · have h1 : x⁻¹ ≤ (a.lo : ℝ)⁻¹ * (2 : ℝ) ^ (80 : ℤ) := by
      rw [show (a.lo : ℝ)⁻¹ * (2 : ℝ) ^ (80 : ℤ) = ((a.lo : ℝ) * (2 : ℝ) ^ (-80 : ℤ))⁻¹ by
        rw [mul_inv, zpow_neg, inv_inv, mul_comm]]
      exact (inv_le_inv₀ hxpos (mul_pos hlo di_scale_pos)).mpr hx.1
    have h2 : (a.lo : ℝ)⁻¹ * (2 : ℝ) ^ (80 : ℤ) ≤ ((-(-(diScale * diScale) / a.lo) : ℤ) : ℝ) * (2 : ℝ) ^ (-80 : ℤ) := by
      rw [mul_comm ((a.lo : ℝ)⁻¹), ← div_eq_mul_inv, div_le_iff₀ hlo]
      calc
        (2 : ℝ) ^ (80 : ℤ) = (diScale : ℝ) * ((diScale : ℝ) * (2 : ℝ) ^ (-80 : ℤ)) := by
            rw [hpow, mul_one]; norm_num [diScale]
        _ = ((diScale * diScale : ℤ) : ℝ) * (2 : ℝ) ^ (-80 : ℤ) := by push_cast; ring
        _ ≤ ((-(-(diScale * diScale) / a.lo) : ℤ) : ℝ) * (a.lo : ℝ) * (2 : ℝ) ^ (-80 : ℤ) :=
            mul_le_mul_of_nonneg_right hce di_scale_pos.le
        _ = ((-(-(diScale * diScale) / a.lo) : ℤ) : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (a.lo : ℝ) := by ring
    exact h1.trans h2

private def DI.absMax (a : DI) : ℤ := max (abs a.lo) (abs a.hi)

private lemma DI.abs_le_absMax {x : ℝ} {a : DI} (hx : DI.mem x a) :
    |x| ≤ (a.absMax : ℝ) * (2 : ℝ) ^ (-80 : ℤ) := by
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
  · have hmul : (-(a.absMax : ℝ)) * (2 : ℝ) ^ (-80 : ℤ) ≤ (a.lo : ℝ) * (2 : ℝ) ^ (-80 : ℤ) :=
      mul_le_mul_of_nonneg_right h1 di_scale_pos.le
    rw [neg_mul] at hmul
    exact hmul.trans hx.1
  · exact hx.2.trans (mul_le_mul_of_nonneg_right h2 di_scale_pos.le)

private def DI.symm (a : DI) : DI := ⟨-a.absMax, a.absMax⟩

private lemma DI.symm_mem_of_abs {x : ℝ} {a : DI} (hx : |x| ≤ (a.absMax : ℝ) * (2 : ℝ) ^ (-80 : ℤ)) :
    DI.mem x a.symm := by
  rw [abs_le] at hx
  simpa only [DI.mem, DI.symm, Int.cast_neg, neg_mul] using hx

private def eps0Q : ℚ := 5387308100335 / 10000000000000
private def deltaQ : ℚ := 1 / 100000000
private def epsInterval : Set ℝ := Icc ((eps0Q : ℝ) - (deltaQ : ℝ)) ((eps0Q : ℝ) + (deltaQ : ℝ))
private def centerOpen : Set ℝ := Ioo (1 / 2 : ℝ) (3 / 5 : ℝ)

private lemma epsInterval_subset_centerOpen : epsInterval ⊆ centerOpen := by
  intro ε hε
  simp only [epsInterval, Set.mem_Icc, eps0Q, deltaQ] at hε
  simp only [centerOpen, Set.mem_Ioo]
  constructor <;> norm_num at hε ⊢ <;> linarith

private lemma eps0_mem_epsInterval : (eps0Q : ℝ) ∈ epsInterval := by
  simp only [epsInterval, Set.mem_Icc, deltaQ]
  constructor <;> norm_num

private structure Jet2 where
  val : DI
  dval : DI
  ddv : DI
  deriving Repr, DecidableEq

private def Jet2.holds (f : ℝ → ℝ) (J : Jet2) : Prop :=
  ContDiffOn ℝ 2 f centerOpen ∧
  DI.mem (f (eps0Q : ℝ)) J.val ∧
  DI.mem (deriv f (eps0Q : ℝ)) J.dval ∧
  ∀ ε ∈ epsInterval, DI.mem (deriv (deriv f) ε) J.ddv

private def Jet2.drange (J : Jet2) : DI :=
  J.dval.add ((DI.ofRat deltaQ).mul J.ddv.symm)

private def Jet2.range (J : Jet2) : DI :=
  J.val.add ((DI.ofRat deltaQ).mul J.drange.symm)

private lemma mvt_diff_le_on {g : ℝ → ℝ} (hg : DifferentiableOn ℝ g epsInterval)
    {M : ℝ} (hM : ∀ x ∈ epsInterval, |deriv g x| ≤ M)
    {ε : ℝ} (hε : ε ∈ epsInterval) :
    |g ε - g (eps0Q : ℝ)| ≤ (deltaQ : ℝ) * M := by
  have hε_sub : |ε - (eps0Q : ℝ)| ≤ (deltaQ : ℝ) := by
    simp only [epsInterval, Set.mem_Icc] at hε
    rw [abs_le]
    exact ⟨by linarith [hε.1], by linarith [hε.2]⟩
  rcases eq_or_ne ε (eps0Q : ℝ) with rfl | hne
  · simp only [sub_self, abs_zero]
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ eps0_mem_epsInterval)
    exact mul_nonneg (by norm_num [deltaQ]) hM0
  · have h_mvt : ∃ c ∈ Ioo (min (eps0Q : ℝ) ε) (max (eps0Q : ℝ) ε),
        deriv g c = (g ε - g (eps0Q : ℝ)) / (ε - (eps0Q : ℝ)) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hc : ContinuousOn g (Icc ε (eps0Q : ℝ)) :=
          hg.continuousOn.mono (Icc_subset_Icc hε.1 eps0_mem_epsInterval.2)
        have hd : DifferentiableOn ℝ g (Ioo ε (eps0Q : ℝ)) :=
          hg.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hε.1 eps0_mem_epsInterval.2))
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope g hlt hc hd
        refine ⟨c, ?_, ?_⟩
        · simpa only [min_eq_right hlt.le, max_eq_left hlt.le] using hc_mem
        · rw [hc_eq]
          have : g (eps0Q : ℝ) - g ε = -(g ε - g (eps0Q : ℝ)) := by ring
          have : (eps0Q : ℝ) - ε = -(ε - (eps0Q : ℝ)) := by ring
          rw [‹g (eps0Q : ℝ) - g ε = _›, ‹(eps0Q : ℝ) - ε = _›, neg_div_neg_eq]
      · have hc : ContinuousOn g (Icc (eps0Q : ℝ) ε) :=
          hg.continuousOn.mono (Icc_subset_Icc eps0_mem_epsInterval.1 hε.2)
        have hd : DifferentiableOn ℝ g (Ioo (eps0Q : ℝ) ε) :=
          hg.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc eps0_mem_epsInterval.1 hε.2))
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope g hgt hc hd
        refine ⟨c, ?_, hc_eq⟩
        simpa only [min_eq_left hgt.le, max_eq_right hgt.le] using hc_mem
    obtain ⟨c, hc_mem, hc_eq⟩ := h_mvt
    have hc_int : c ∈ epsInterval := by
      have hmin : (eps0Q : ℝ) - (deltaQ : ℝ) ≤ min (eps0Q : ℝ) ε := le_min eps0_mem_epsInterval.1 hε.1
      have hmax : max (eps0Q : ℝ) ε ≤ (eps0Q : ℝ) + (deltaQ : ℝ) := max_le eps0_mem_epsInterval.2 hε.2
      exact ⟨hmin.trans hc_mem.1.le, hc_mem.2.le.trans hmax⟩
    have hmul : g ε - g (eps0Q : ℝ) = deriv g c * (ε - (eps0Q : ℝ)) := by
      rw [hc_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
    rw [hmul, abs_mul, mul_comm (deltaQ : ℝ) M]
    exact mul_le_mul (hM c hc_int) hε_sub (abs_nonneg _) ((abs_nonneg _).trans (hM c hc_int))

private lemma mvt_diff_le {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g centerOpen)
    {M : ℝ} (hM : ∀ x ∈ epsInterval, |deriv g x| ≤ M)
    {ε : ℝ} (hε : ε ∈ epsInterval) :
    |g ε - g (eps0Q : ℝ)| ≤ (deltaQ : ℝ) * M :=
  mvt_diff_le_on ((hg.differentiableOn (by norm_num)).mono epsInterval_subset_centerOpen) hM hε

private lemma Jet2.drange_mem {f : ℝ → ℝ} {J : Jet2} (hJ : J.holds f)
    {ε : ℝ} (hε : ε ∈ epsInterval) : DI.mem (deriv f ε) J.drange := by
  have hf1 : ContDiffOn ℝ 1 (deriv f) centerOpen :=
    hJ.1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hm := mvt_diff_le hf1 (fun x hx => DI.abs_le_absMax (hJ.2.2.2 x hx)) hε
  have hdiff : DI.mem (deriv f ε - deriv f (eps0Q : ℝ)) ((DI.ofRat deltaQ).mul J.ddv.symm) := by
    have h1 : DI.mem ((deltaQ : ℝ) * ((deriv f ε - deriv f (eps0Q : ℝ)) / (deltaQ : ℝ)))
        ((DI.ofRat deltaQ).mul J.ddv.symm) := by
      refine DI.mul_mem (DI.ofRat_mem deltaQ) (DI.symm_mem_of_abs ?_)
      have hdp : (0 : ℝ) < (deltaQ : ℝ) := by norm_num [deltaQ]
      rw [abs_div, abs_of_pos hdp, div_le_iff₀ hdp, mul_comm]
      exact hm
    have hdp : (deltaQ : ℝ) ≠ 0 := by norm_num [deltaQ]
    simpa only [mul_div_cancel₀ _ hdp] using h1
  change DI.mem (deriv f ε) J.drange
  rw [show deriv f ε = deriv f (eps0Q : ℝ) + (deriv f ε - deriv f (eps0Q : ℝ)) by ring]
  exact DI.add_mem hJ.2.2.1 hdiff

private lemma Jet2.range_mem {f : ℝ → ℝ} {J : Jet2} (hJ : J.holds f)
    {ε : ℝ} (hε : ε ∈ epsInterval) : DI.mem (f ε) J.range := by
  have hf1 : ContDiffOn ℝ 1 f centerOpen := hJ.1.of_le (by norm_num)
  have hm := mvt_diff_le hf1 (fun x hx => DI.abs_le_absMax (J.drange_mem hJ hx)) hε
  have hdiff : DI.mem (f ε - f (eps0Q : ℝ)) ((DI.ofRat deltaQ).mul J.drange.symm) := by
    have h1 : DI.mem ((deltaQ : ℝ) * ((f ε - f (eps0Q : ℝ)) / (deltaQ : ℝ)))
        ((DI.ofRat deltaQ).mul J.drange.symm) := by
      refine DI.mul_mem (DI.ofRat_mem deltaQ) (DI.symm_mem_of_abs ?_)
      have hdp : (0 : ℝ) < (deltaQ : ℝ) := by norm_num [deltaQ]
      rw [abs_div, abs_of_pos hdp, div_le_iff₀ hdp, mul_comm]
      exact hm
    have hdp : (deltaQ : ℝ) ≠ 0 := by norm_num [deltaQ]
    simpa only [mul_div_cancel₀ _ hdp] using h1
  change DI.mem (f ε) J.range
  rw [show f ε = f (eps0Q : ℝ) + (f ε - f (eps0Q : ℝ)) by ring]
  exact DI.add_mem hJ.2.1 hdiff

private lemma Jet2.taylor_bound_half {f : ℝ → ℝ} {J : Jet2} (hJ : J.holds f)
    {ε : ℝ} (hε : ε ∈ epsInterval) :
    |f ε - f (eps0Q : ℝ) - deriv f (eps0Q : ℝ) * (ε - (eps0Q : ℝ))| ≤
      (1 / 2 : ℝ) * (deltaQ : ℝ) ^ 2 * ((J.ddv.absMax : ℝ) * (2 : ℝ) ^ (-80 : ℤ)) := by
  let M := (J.ddv.absMax : ℝ) * (2 : ℝ) ^ (-80 : ℤ)
  have hM0 : 0 ≤ M := mul_nonneg
    (by exact_mod_cast le_trans (abs_nonneg J.ddv.lo) (le_max_left _ _)) di_scale_pos.le
  let g (t : ℝ) := f t - f (eps0Q : ℝ) - deriv f (eps0Q : ℝ) * (t - (eps0Q : ℝ))
  have hg1 : ContDiffOn ℝ 1 g centerOpen :=
    ((hJ.1.of_le (by norm_num)).sub contDiffOn_const).sub
      (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const))
  have hf1 : ContDiffOn ℝ 1 (deriv f) centerOpen :=
    hJ.1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hdg (x : ℝ) (hx : x ∈ centerOpen) : deriv g x = deriv f x - deriv f (eps0Q : ℝ) := by
    have hf_d : DifferentiableAt ℝ f x :=
      (hJ.1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx)
    have h1 : HasDerivAt (fun t => f t - f (eps0Q : ℝ)) (deriv f x) x := hf_d.hasDerivAt.sub_const _
    have h2 : HasDerivAt (fun t => deriv f (eps0Q : ℝ) * (t - (eps0Q : ℝ))) (deriv f (eps0Q : ℝ)) x := by
      simpa using (hasDerivAt_const x (deriv f (eps0Q : ℝ))).fun_mul ((hasDerivAt_id x).sub_const _)
    exact (h1.sub h2).deriv
  have hdg_le (t : ℝ) (ht : t ∈ epsInterval) : |deriv g t| ≤ |t - (eps0Q : ℝ)| * M := by
    rw [hdg t (epsInterval_subset_centerOpen ht)]
    have hsub : epsInterval ⊆ centerOpen := epsInterval_subset_centerOpen
    rcases eq_or_ne t (eps0Q : ℝ) with rfl | hne
    · simp
    · have h_mvt : ∃ c ∈ epsInterval, deriv (deriv f) c = (deriv f t - deriv f (eps0Q : ℝ)) / (t - (eps0Q : ℝ)) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (deriv f) hlt
            (hf1.continuousOn.mono (Icc_subset_Icc ht.1 eps0_mem_epsInterval.2 |>.trans hsub))
            ((hf1.differentiableOn (by norm_num)).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc ht.1 eps0_mem_epsInterval.2 |>.trans hsub)))
          refine ⟨c, ⟨ht.1.trans hc_mem.1.le, hc_mem.2.le.trans eps0_mem_epsInterval.2⟩, ?_⟩
          rw [hc_eq]
          have hnum : deriv f (eps0Q : ℝ) - deriv f t = -(deriv f t - deriv f (eps0Q : ℝ)) := by ring
          have hden : (eps0Q : ℝ) - t = -(t - (eps0Q : ℝ)) := by ring
          rw [hnum, hden, neg_div_neg_eq]
        · obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (deriv f) hgt
            (hf1.continuousOn.mono (Icc_subset_Icc eps0_mem_epsInterval.1 ht.2 |>.trans hsub))
            ((hf1.differentiableOn (by norm_num)).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc eps0_mem_epsInterval.1 ht.2 |>.trans hsub)))
          exact ⟨c, ⟨eps0_mem_epsInterval.1.trans hc_mem.1.le, hc_mem.2.le.trans ht.2⟩, hc_eq⟩
      obtain ⟨c, hc_mem, hc_eq⟩ := h_mvt
      have hmul : deriv f t - deriv f (eps0Q : ℝ) = deriv (deriv f) c * (t - (eps0Q : ℝ)) := by
        rw [hc_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
      rw [hmul, abs_mul, mul_comm |t - (eps0Q : ℝ)| M]
      exact mul_le_mul_of_nonneg_right (DI.abs_le_absMax (hJ.2.2.2 c hc_mem)) (abs_nonneg _)
  have hε_sub : |ε - (eps0Q : ℝ)| ≤ (deltaQ : ℝ) := by
    simp only [epsInterval, Set.mem_Icc] at hε
    rw [abs_le]
    exact ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hsq_le : (ε - (eps0Q : ℝ)) ^ 2 ≤ (deltaQ : ℝ) ^ 2 := by
    nlinarith [abs_nonneg (ε - (eps0Q : ℝ)), sq_abs (ε - (eps0Q : ℝ))]
  have hg0 : g (eps0Q : ℝ) = 0 := by simp [g]
  rcases le_total (eps0Q : ℝ) ε with hle | hle
  · have hcc : Icc (eps0Q : ℝ) ε ⊆ epsInterval := Icc_subset_Icc eps0_mem_epsInterval.1 hε.2
    have hdgc : ContinuousOn (deriv g) (Icc (eps0Q : ℝ) ε) :=
      ((hf1.continuousOn.sub continuousOn_const).mono (hcc.trans epsInterval_subset_centerOpen)).congr
        (fun t ht => hdg t (epsInterval_subset_centerOpen (hcc ht)))
    have hftc : (∫ t in (eps0Q : ℝ)..ε, deriv g t) = g ε - g (eps0Q : ℝ) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t ht
        have ht' : t ∈ centerOpen := epsInterval_subset_centerOpen (hcc (by simpa only [Set.uIcc_of_le hle] using ht))
        exact ((hg1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds ht')).hasDerivAt
      · exact hdgc.intervalIntegrable_of_Icc hle
    change |g ε| ≤ _
    rw [← sub_zero (g ε), ← hg0, ← hftc]
    calc
      |∫ t in (eps0Q : ℝ)..ε, deriv g t|
          ≤ ∫ t in (eps0Q : ℝ)..ε, |deriv g t| := intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ ∫ t in (eps0Q : ℝ)..ε, (t - (eps0Q : ℝ)) * M := by
          apply intervalIntegral.integral_mono_on hle
          · exact hdgc.abs.intervalIntegrable_of_Icc hle
          · exact ((continuousOn_id.sub continuousOn_const).mul continuousOn_const).intervalIntegrable_of_Icc hle
          · intro t ht
            simpa only [abs_of_nonneg (sub_nonneg.mpr ht.1)] using hdg_le t (hcc ht)
      _ = (1 / 2 : ℝ) * (ε - (eps0Q : ℝ)) ^ 2 * M := by
          have hint : (∫ t in (eps0Q : ℝ)..ε, (t - (eps0Q : ℝ)) * M) =
              ((1 / 2 : ℝ) * (ε - (eps0Q : ℝ)) ^ 2 * M) - ((1 / 2 : ℝ) * ((eps0Q : ℝ) - (eps0Q : ℝ)) ^ 2 * M) := by
            apply intervalIntegral.integral_eq_sub_of_hasDerivAt
            · intro t _
              have hd : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * (x - (eps0Q : ℝ)) ^ 2 * M) ((t - (eps0Q : ℝ)) * M) t := by
                have h1 := ((hasDerivAt_id t).sub_const (eps0Q : ℝ)).pow 2
                convert (h1.const_mul (1 / 2 : ℝ)).mul_const M using 1 <;>
                  first | (ext x; dsimp) | (dsimp; ring)
              exact hd
            · exact ((continuousOn_id.sub continuousOn_const).mul continuousOn_const).intervalIntegrable_of_Icc hle
          simpa using hint
      _ ≤ (1 / 2 : ℝ) * (deltaQ : ℝ) ^ 2 * M := by gcongr
  · have hcc : Icc ε (eps0Q : ℝ) ⊆ epsInterval := Icc_subset_Icc hε.1 eps0_mem_epsInterval.2
    have hdgc : ContinuousOn (deriv g) (Icc ε (eps0Q : ℝ)) :=
      ((hf1.continuousOn.sub continuousOn_const).mono (hcc.trans epsInterval_subset_centerOpen)).congr
        (fun t ht => hdg t (epsInterval_subset_centerOpen (hcc ht)))
    have hftc : (∫ t in ε..(eps0Q : ℝ), deriv g t) = g (eps0Q : ℝ) - g ε := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t ht
        have ht' : t ∈ centerOpen := epsInterval_subset_centerOpen (hcc (by simpa only [Set.uIcc_of_le hle] using ht))
        exact ((hg1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds ht')).hasDerivAt
      · exact hdgc.intervalIntegrable_of_Icc hle
    change |g ε| ≤ _
    rw [show |g ε| = |g (eps0Q : ℝ) - g ε| by rw [hg0, zero_sub, abs_neg], ← hftc]
    calc
      |∫ t in ε..(eps0Q : ℝ), deriv g t|
          ≤ ∫ t in ε..(eps0Q : ℝ), |deriv g t| := intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ ∫ t in ε..(eps0Q : ℝ), ((eps0Q : ℝ) - t) * M := by
          apply intervalIntegral.integral_mono_on hle
          · exact hdgc.abs.intervalIntegrable_of_Icc hle
          · exact ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable_of_Icc hle
          · intro t ht
            have hab : |t - (eps0Q : ℝ)| = (eps0Q : ℝ) - t := by
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
            simpa only [hab] using hdg_le t (hcc ht)
      _ = (1 / 2 : ℝ) * (ε - (eps0Q : ℝ)) ^ 2 * M := by
          let F (x : ℝ) : ℝ := -(1 / 2 : ℝ) * ((eps0Q : ℝ) - x) ^ 2 * M
          have hint : (∫ t in ε..(eps0Q : ℝ), ((eps0Q : ℝ) - t) * M) = F (eps0Q : ℝ) - F ε := by
            apply intervalIntegral.integral_eq_sub_of_hasDerivAt
            · intro t _
              have h1 := ((hasDerivAt_const t (eps0Q : ℝ)).sub (hasDerivAt_id t)).pow 2
              convert (h1.const_mul (-(1 / 2 : ℝ))).mul_const M using 1 <;>
                first | (ext x; dsimp [F]) | (dsimp; ring)
            · exact ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable_of_Icc hle
          rw [hint]
          dsimp [F]
          ring
      _ ≤ (1 / 2 : ℝ) * (deltaQ : ℝ) ^ 2 * M := by gcongr

private def Jet2.zero : Jet2 := ⟨DI.zero, DI.zero, DI.zero⟩
private def Jet2.const (q : ℚ) : Jet2 := ⟨DI.ofRat q, DI.zero, DI.zero⟩
private def Jet2.idEps : Jet2 := ⟨DI.ofRat eps0Q, DI.one, DI.zero⟩

private lemma Jet2.zero_holds : Jet2.zero.holds (fun _ => 0) := by
  refine ⟨contDiffOn_const, DI.zero_mem, ?_, ?_⟩
  · simp [deriv_const]; exact DI.zero_mem
  · intro ε _; simp [deriv_const]; exact DI.zero_mem

private lemma Jet2.const_holds (q : ℚ) : (Jet2.const q).holds (fun _ => (q : ℝ)) := by
  refine ⟨contDiffOn_const, DI.ofRat_mem q, ?_, ?_⟩
  · simp [deriv_const]; exact DI.zero_mem
  · intro ε _; simp [deriv_const]; exact DI.zero_mem

private lemma Jet2.idEps_holds : Jet2.idEps.holds (fun ε => ε) := by
  refine ⟨contDiffOn_id, DI.ofRat_mem eps0Q, ?_, ?_⟩
  · simp [deriv_id'']; exact DI.one_mem
  · intro ε _; simp [deriv_id'', deriv_const]; exact DI.zero_mem

private def Jet2.add (a b : Jet2) : Jet2 := ⟨a.val.add b.val, a.dval.add b.dval, a.ddv.add b.ddv⟩
private def Jet2.sub (a b : Jet2) : Jet2 := ⟨a.val.sub b.val, a.dval.sub b.dval, a.ddv.sub b.ddv⟩
private def Jet2.neg (a : Jet2) : Jet2 := ⟨a.val.neg, a.dval.neg, a.ddv.neg⟩

private lemma deriv_add_on {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f centerOpen) (hg : ContDiffOn ℝ 2 g centerOpen)
    {ε : ℝ} (hε : ε ∈ centerOpen) :
    deriv (fun x => f x + g x) ε = deriv f ε + deriv g ε := by
  have hfd : DifferentiableAt ℝ f ε := (hf.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hε)
  have hgd : DifferentiableAt ℝ g ε := (hg.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hε)
  exact deriv_add hfd hgd

private lemma deriv_sub_on {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f centerOpen) (hg : ContDiffOn ℝ 2 g centerOpen)
    {ε : ℝ} (hε : ε ∈ centerOpen) :
    deriv (fun x => f x - g x) ε = deriv f ε - deriv g ε := by
  have hfd : DifferentiableAt ℝ f ε := (hf.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hε)
  have hgd : DifferentiableAt ℝ g ε := (hg.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hε)
  exact deriv_sub hfd hgd

private lemma Jet2.add_holds {f g : ℝ → ℝ} {a b : Jet2} (ha : a.holds f) (hb : b.holds g) :
    (a.add b).holds (fun x => f x + g x) := by
  refine ⟨ha.1.add hb.1, DI.add_mem ha.2.1 hb.2.1, ?_, ?_⟩
  · rw [deriv_add_on ha.1 hb.1 (epsInterval_subset_centerOpen eps0_mem_epsInterval)]
    exact DI.add_mem ha.2.2.1 hb.2.2.1
  · intro ε hε
    have hεo := epsInterval_subset_centerOpen hε
    have heq : EqOn (deriv (fun x => f x + g x)) (fun x => deriv f x + deriv g x) centerOpen :=
      fun x hx => deriv_add_on ha.1 hb.1 hx
    rw [heq.deriv isOpen_Ioo hεo]
    have hf1 : ContDiffOn ℝ 1 (deriv f) centerOpen := ha.1.deriv_of_isOpen isOpen_Ioo (by norm_num)
    have hg1 : ContDiffOn ℝ 1 (deriv g) centerOpen := hb.1.deriv_of_isOpen isOpen_Ioo (by norm_num)
    rw [deriv_fun_add ((hf1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hεo))
      ((hg1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hεo))]
    exact DI.add_mem (ha.2.2.2 ε hε) (hb.2.2.2 ε hε)

private lemma Jet2.sub_holds {f g : ℝ → ℝ} {a b : Jet2} (ha : a.holds f) (hb : b.holds g) :
    (a.sub b).holds (fun x => f x - g x) := by
  refine ⟨ha.1.sub hb.1, DI.sub_mem ha.2.1 hb.2.1, ?_, ?_⟩
  · rw [deriv_sub_on ha.1 hb.1 (epsInterval_subset_centerOpen eps0_mem_epsInterval)]
    exact DI.sub_mem ha.2.2.1 hb.2.2.1
  · intro ε hε
    have hεo := epsInterval_subset_centerOpen hε
    have heq : EqOn (deriv (fun x => f x - g x)) (fun x => deriv f x - deriv g x) centerOpen :=
      fun x hx => deriv_sub_on ha.1 hb.1 hx
    rw [heq.deriv isOpen_Ioo hεo]
    have hf1 : ContDiffOn ℝ 1 (deriv f) centerOpen := ha.1.deriv_of_isOpen isOpen_Ioo (by norm_num)
    have hg1 : ContDiffOn ℝ 1 (deriv g) centerOpen := hb.1.deriv_of_isOpen isOpen_Ioo (by norm_num)
    rw [deriv_fun_sub ((hf1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hεo))
      ((hg1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hεo))]
    exact DI.sub_mem (ha.2.2.2 ε hε) (hb.2.2.2 ε hε)

private lemma Jet2.neg_holds {f : ℝ → ℝ} {a : Jet2} (ha : a.holds f) :
    a.neg.holds (fun x => -f x) := by
  refine ⟨ha.1.neg, DI.neg_mem ha.2.1, ?_, ?_⟩
  · rw [show (fun x => -f x) = -f from rfl, deriv.neg]
    exact DI.neg_mem ha.2.2.1
  · intro ε hε
    have heq : (deriv (fun y => -f y)) = (fun x => -deriv f x) := by
      funext x; rw [show (fun y => -f y) = -f from rfl, deriv.neg]
    rw [heq, show (fun x => -deriv f x) = -deriv f from rfl, deriv.neg]
    exact DI.neg_mem (ha.2.2.2 ε hε)

private def Jet2.mul (a b : Jet2) : Jet2 :=
  let ar := a.range
  let br := b.range
  let adr := a.drange
  let bdr := b.drange
  ⟨a.val.mul b.val,
   (a.dval.mul b.val).add (a.val.mul b.dval),
   ((a.ddv.mul br).add ((DI.ofRat 2).mul (adr.mul bdr))).add (ar.mul b.ddv)⟩

private lemma Jet2.mul_holds {f g : ℝ → ℝ} {a b : Jet2} (ha : a.holds f) (hb : b.holds g) :
    (a.mul b).holds (fun x => f x * g x) := by
  have hmul_deriv {x : ℝ} (hx : x ∈ centerOpen) :
      deriv (fun y => f y * g y) x = deriv f x * g x + f x * deriv g x :=
    deriv_mul ((ha.1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx))
      ((hb.1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx))
  refine ⟨ha.1.mul hb.1, DI.mul_mem ha.2.1 hb.2.1, ?_, ?_⟩
  · rw [hmul_deriv (epsInterval_subset_centerOpen eps0_mem_epsInterval)]
    exact DI.add_mem (DI.mul_mem ha.2.2.1 hb.2.1) (DI.mul_mem ha.2.1 hb.2.2.1)
  · intro ε hε
    have hεo := epsInterval_subset_centerOpen hε
    have heq : EqOn (deriv (fun y => f y * g y)) (fun x => deriv f x * g x + f x * deriv g x) centerOpen :=
      fun x hx => hmul_deriv hx
    rw [heq.deriv isOpen_Ioo hεo]
    have hf1 : ContDiffOn ℝ 1 (deriv f) centerOpen := ha.1.deriv_of_isOpen isOpen_Ioo (by norm_num)
    have hg1 : ContDiffOn ℝ 1 (deriv g) centerOpen := hb.1.deriv_of_isOpen isOpen_Ioo (by norm_num)
    have hfd : DifferentiableAt ℝ f ε := (ha.1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hεo)
    have hgd : DifferentiableAt ℝ g ε := (hb.1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hεo)
    have hf1d : DifferentiableAt ℝ (deriv f) ε := (hf1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hεo)
    have hg1d : DifferentiableAt ℝ (deriv g) ε := (hg1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hεo)
    have hd_sum : deriv (fun x => deriv f x * g x + f x * deriv g x) ε =
        deriv (deriv f) ε * g ε + deriv f ε * deriv g ε + (deriv f ε * deriv g ε + f ε * deriv (deriv g) ε) :=
      ((hf1d.hasDerivAt.mul hgd.hasDerivAt).add (hfd.hasDerivAt.mul hg1d.hasDerivAt)).deriv
    rw [hd_sum]
    have h2 : deriv (deriv f) ε * g ε + deriv f ε * deriv g ε + (deriv f ε * deriv g ε + f ε * deriv (deriv g) ε) =
        deriv (deriv f) ε * g ε + 2 * (deriv f ε * deriv g ε) + f ε * deriv (deriv g) ε := by ring
    rw [h2]
    exact DI.add_mem (DI.add_mem (DI.mul_mem (ha.2.2.2 ε hε) (Jet2.range_mem hb hε))
      (DI.mul_mem (DI.ofRat_mem 2) (DI.mul_mem (Jet2.drange_mem ha hε) (Jet2.drange_mem hb hε))))
      (DI.mul_mem (Jet2.range_mem ha hε) (hb.2.2.2 ε hε))

private def Jet2.inv (a : Jet2) : Jet2 :=
  let ar := a.range
  let adr := a.drange
  let inv0 := a.val.inv
  let invR := ar.inv
  let inv2R := invR.mul invR
  let inv3R := inv2R.mul invR
  ⟨inv0,
   (a.dval.mul (inv0.mul inv0)).neg,
   (((DI.ofRat 2).mul (adr.mul adr)).mul inv3R).sub ((a.ddv).mul inv2R)⟩

private lemma Jet2.inv_holds {f : ℝ → ℝ} {a : Jet2} (ha : a.holds f)
    (hval_pos : 0 < a.val.lo) (hr_pos : 0 < a.range.lo)
    (hne : ∀ x ∈ centerOpen, f x ≠ 0) :
    a.inv.holds (fun x => (f x)⁻¹) := by
  have h1 : ContDiffOn ℝ 2 (fun x => (f x)⁻¹) centerOpen :=
    ha.1.inv hne
  have hderiv {x : ℝ} (hx : x ∈ centerOpen) :
      deriv (fun y => (f y)⁻¹) x = -(deriv f x * ((f x)⁻¹ * (f x)⁻¹)) := by
    have hfd : DifferentiableAt ℝ f x := (ha.1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx)
    exact ((hfd.hasDerivAt).inv (hne x hx)).deriv.trans (by rw [sq]; ring)
  refine ⟨h1, DI.inv_mem hval_pos ha.2.1, ?_, ?_⟩
  · rw [hderiv (epsInterval_subset_centerOpen eps0_mem_epsInterval)]
    exact DI.neg_mem (DI.mul_mem ha.2.2.1 (DI.mul_mem (DI.inv_mem hval_pos ha.2.1) (DI.inv_mem hval_pos ha.2.1)))
  · intro ε hε
    have hεo := epsInterval_subset_centerOpen hε
    have heq : EqOn (deriv (fun y => (f y)⁻¹)) (fun x => -(deriv f x * ((f x)⁻¹ * (f x)⁻¹))) centerOpen :=
      fun x hx => hderiv hx
    rw [heq.deriv isOpen_Ioo hεo]
    have hf1 : ContDiffOn ℝ 1 (deriv f) centerOpen := ha.1.deriv_of_isOpen isOpen_Ioo (by norm_num)
    have hinv1 : ContDiffOn ℝ 1 (fun x => (f x)⁻¹) centerOpen := (ha.1.of_le (by norm_num)).inv hne
    have hf1d : DifferentiableAt ℝ (deriv f) ε := (hf1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hεo)
    have hinvd : DifferentiableAt ℝ (fun x => (f x)⁻¹) ε := (hinv1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hεo)
    have hinv_d : HasDerivAt (fun x => (f x)⁻¹) (-(deriv f ε * ((f ε)⁻¹ * (f ε)⁻¹))) ε := by
      convert hinvd.hasDerivAt using 1
      exact (hderiv hεo).symm
    have hd_neg : deriv (fun x => -(deriv f x * ((f x)⁻¹ * (f x)⁻¹))) ε =
        -(deriv (deriv f) ε * ((f ε)⁻¹ * (f ε)⁻¹) +
          deriv f ε * (-(deriv f ε * ((f ε)⁻¹ * (f ε)⁻¹)) * (f ε)⁻¹ +
            (f ε)⁻¹ * -(deriv f ε * ((f ε)⁻¹ * (f ε)⁻¹)))) :=
      ((hf1d.hasDerivAt.mul (hinv_d.mul hinv_d)).neg).deriv
    rw [hd_neg]
    have hcalc : -(deriv (deriv f) ε * ((f ε)⁻¹ * (f ε)⁻¹) +
        deriv f ε * (-(deriv f ε * ((f ε)⁻¹ * (f ε)⁻¹)) * (f ε)⁻¹ +
          (f ε)⁻¹ * -(deriv f ε * ((f ε)⁻¹ * (f ε)⁻¹)))) =
        2 * (deriv f ε * deriv f ε) * ((f ε)⁻¹ * (f ε)⁻¹ * (f ε)⁻¹) -
          deriv (deriv f) ε * ((f ε)⁻¹ * (f ε)⁻¹) := by ring
    rw [hcalc]
    have hinvR := DI.inv_mem hr_pos (Jet2.range_mem ha hε)
    exact DI.sub_mem
      (DI.mul_mem (DI.mul_mem (DI.ofRat_mem 2) (DI.mul_mem (Jet2.drange_mem ha hε) (Jet2.drange_mem ha hε)))
        (DI.mul_mem (DI.mul_mem hinvR hinvR) hinvR))
      (DI.mul_mem (ha.2.2.2 ε hε) (DI.mul_mem hinvR hinvR))

private def jetEta : Jet2 := ((Jet2.const 2).mul Jet2.idEps).inv
private def jetDecay : Jet2 := jetEta.mul (Jet2.const (5 / 3))

private lemma jetEta_holds : jetEta.holds (fun ε => (2 * ε)⁻¹) := by
  refine Jet2.inv_holds (Jet2.mul_holds (Jet2.const_holds 2) Jet2.idEps_holds)
    (by decide +native) (by decide +native) ?_
  intro x hx
  have : (1 / 2 : ℝ) < x := hx.1
  positivity

private lemma jetDecay_holds : jetDecay.holds (fun ε => (2 * ε)⁻¹ * (5 / 3 : ℚ)) :=
  Jet2.mul_holds jetEta_holds (Jet2.const_holds (5 / 3))

private def polyDegree : ℕ := 21

private def jetSum : List Jet2 → Jet2
  | [] => Jet2.zero
  | x :: xs => x.add (jetSum xs)

private def jetVel (S : List Jet2) : List Jet2 :=
  (List.range polyDegree).map fun (k : ℕ) =>
    if k = 0 then Jet2.zero else (Jet2.const (1 / (2 * (k : ℚ) + 3))).mul (S.getD k Jet2.zero)

private def jetMul (A B : List Jet2) : List Jet2 :=
  (List.range polyDegree).map fun (k : ℕ) =>
    jetSum ((List.range (k + 1)).map fun (j : ℕ) => (A.getD j Jet2.zero).mul (B.getD (k - j) Jet2.zero))

private def jetAdd (A B : List Jet2) : List Jet2 :=
  (List.range polyDegree).map fun (k : ℕ) => (A.getD k Jet2.zero).add (B.getD k Jet2.zero)

private def jetSub (A B : List Jet2) : List Jet2 :=
  (List.range polyDegree).map fun (k : ℕ) => (A.getD k Jet2.zero).sub (B.getD k Jet2.zero)

private def jetScale (c : Jet2) (A : List Jet2) : List Jet2 :=
  A.map (fun a => c.mul a)

private def jetShiftX (A : List Jet2) : List Jet2 :=
  Jet2.zero :: A.take (polyDegree - 1)

private def jetConstPS (c : Jet2) : List Jet2 :=
  c :: List.replicate (polyDegree - 1) Jet2.zero

private def jetInvStep (W : List Jet2) (acc : List Jet2) (k : ℕ) : List Jet2 :=
  match k with
  | 0 => [Jet2.const (5 / 3)]
  | k' + 1 =>
    let prev := jetInvStep W acc k'
    let s := jetSum ((List.range (k' + 1)).map fun (j : ℕ) =>
      (W.getD (k' + 1 - j) Jet2.zero).mul (prev.getD j Jet2.zero))
    prev ++ [(Jet2.const (-5 / 3)).mul s]

private def jetInv (W : List Jet2) : List Jet2 :=
  jetInvStep W [] (polyDegree - 1)

private def jetLog (S Winv : List Jet2) : List Jet2 :=
  let prod := jetMul S Winv
  (List.range polyDegree).map fun (k : ℕ) =>
    if k = 0 then Jet2.zero else ((Jet2.const (-1 / (2 * (k : ℚ)))).mul (prod.getD k Jet2.zero))

private def jetExp (a : ℚ) (L : List Jet2) : List Jet2 :=
  let rec loop : ℕ → ℚ → List Jet2 → List Jet2 → List Jet2
    | 0, _, _, acc => acc
    | m + 1, fac, powL, acc =>
      let idx := polyDegree - 1 - m
      let nextAcc := jetAdd acc (jetScale (Jet2.const (a ^ idx / fac)) powL)
      let nextPow := jetMul powL L
      loop m (fac * ((idx + 1 : ℕ) : ℚ)) nextPow nextAcc
  loop polyDegree 1 (jetConstPS (Jet2.const 1)) (List.replicate polyDegree Jet2.zero)

private def jetJ (S W : List Jet2) : List Jet2 :=
  jetSub (jetAdd (jetSub (jetAdd (jetConstPS (Jet2.const (-4 / 25)))
    (jetScale (Jet2.const (3 / 5)) S)) (jetScale (Jet2.const (6 / 5)) W)) (jetMul W S))
    (jetScale (Jet2.const 2) (jetMul W W))

private def jetE (exp53 Winv : List Jet2) : List Jet2 :=
  jetSub (jetConstPS jetDecay) (jetScale jetEta (jetMul exp53 Winv))

private def jetRHS (S exp1 J E : List Jet2) : List Jet2 :=
  jetAdd (jetShiftX (jetScale jetEta (jetMul exp1 J))) (jetMul E S)

private def jetStepOf (rhs : List Jet2) : List Jet2 :=
  (List.range polyDegree).map fun (k : ℕ) =>
    if k = 0 then Jet2.zero else
      let denom := (jetDecay.add (Jet2.const (2 * (k : ℚ)))).inv
      denom.mul (rhs.getD k Jet2.zero)

private def jetStep (S : List Jet2) : List Jet2 :=
  let W := jetVel S
  let Winv := jetInv W
  let L := jetLog S Winv
  let exp1 := jetExp 1 L
  let exp53 := jetExp (5 / 3) L
  let J := jetJ S W
  let E := jetE exp53 Winv
  let rhs := jetRHS S exp1 J E
  jetStepOf rhs

private def iterJet : ℕ → List Jet2
  | 0 => List.replicate polyDegree Jet2.zero
  | n + 1 => jetStep (iterJet n)

private def jetEvalZ25 (A : List Jet2) : Jet2 :=
  jetSum ((List.range polyDegree).map fun (k : ℕ) =>
    (Jet2.const ((1 / 25 : ℚ) ^ k)).mul (A.getD k Jet2.zero))

private def centerStartPolyJet : Fin 3 → Jet2 :=
  let S := iterJet 20
  let W := jetVel S
  let L := jetLog S (jetInv W)
  let eW := jetEvalZ25 W
  let eS := jetEvalZ25 S
  let eL := jetEvalZ25 L
  ![(Jet2.const 16).mul ((Jet2.const (-1 / 5)).add eW),
    ((Jet2.const (-1 / 5)).add eS).sub ((Jet2.const 2).mul eW),
    (Jet2.const 4).mul eL]

private def centerReferenceStartRow : Option (Array ℚ) :=
  ((centerReferenceData.trimAscii.toString.splitOn "\n").head?).bind
    RadialImplosion.Numeric.parseDyadicRow

/-- The first nominal shooting node exported with the transport certificate. -/
def centerReferenceStart (j : Fin 3) : ℚ :=
  (centerReferenceStartRow.bind fun row => row[j.val]?).getD 0

private def DI.radiusAbout (a : DI) (q : ℚ) : ℚ :=
  ((a.sub (DI.ofRat q)).absMax : ℚ) / (diScale : ℚ)

private lemma di_scaled (n : ℤ) :
    (((n : ℚ) / (diScale : ℚ) : ℚ) : ℝ) = (n : ℝ) * (2 : ℝ) ^ (-80 : ℤ) := by
  norm_num [diScale, div_eq_mul_inv]

private lemma DI.abs_sub_le_radiusAbout {x : ℝ} {a : DI} (hx : DI.mem x a) (q : ℚ) :
    |x - (q : ℝ)| ≤ (a.radiusAbout q : ℝ) := by
  rw [DI.radiusAbout, di_scaled]
  exact DI.abs_le_absMax (DI.sub_mem hx (DI.ofRat_mem q))

private def centerChartScaleQ : Fin 3 → ℚ := ![16, 1, 4]
private def centerChartTailQ : Fin 3 → ℚ := fun j => ![0.008, 0.056, 0.034] j * (2 / 25) ^ 21

private def centerStartBudget (j : Fin 3) : ℚ :=
  let J := centerStartPolyJet j
  let d := RadialImplosion.Numeric.centerTransport.start j 0
  centerChartScaleQ j * (centerChartTailQ j + deltaQ * (centerChartTailQ j / 0.00099)) +
    (1 / 2 : ℚ) * deltaQ ^ 2 * ((J.ddv.absMax : ℚ) / (diScale : ℚ)) +
    deltaQ * J.dval.radiusAbout d + J.val.radiusAbout (centerReferenceStart j)

private def checkCenterStartBounds : Bool :=
  (centerReferenceStartRow.any fun row => row.size == 12) &&
    (List.finRange 3).all fun j =>
      decide (centerStartBudget j ≤ RadialImplosion.Numeric.centerTransport.startError j)

set_option maxHeartbeats 0 in
private theorem centerStartBounds_checked : checkCenterStartBounds = true := by decide +native

private def checkJetDenoms : Bool :=
  (List.range polyDegree).all fun (k : ℕ) =>
    if k = 0 then true else
      let d := jetDecay.add (Jet2.const (2 * ((k : ℕ) : ℚ)))
      decide (0 < d.val.lo ∧ 0 < d.range.lo)

private theorem jetDenoms_checked : checkJetDenoms = true := by decide +native

private def PSJetHolds (P : ℂ → PowerSeries ℂ) (J : List Jet2) : Prop :=
  J.length = polyDegree ∧
  ∀ k < polyDegree,
    (J.getD k Jet2.zero).holds (fun ε => (coeff k (P (ε : ℂ))).re) ∧
    ∀ ε : ℝ, (coeff k (P (ε : ℂ))).im = 0

private lemma jetSum_holds {n : ℕ} {fs : Fin n → ℝ → ℝ} {js : List Jet2}
    (hlen : js.length = n) (h : ∀ i : Fin n, (js.getD i.1 Jet2.zero).holds (fs i)) :
    (jetSum js).holds (fun ε => ∑ i : Fin n, fs i ε) := by
  induction n generalizing js with
  | zero =>
    cases js with
    | nil => simpa [jetSum] using Jet2.zero_holds
    | cons _ _ => simp at hlen
  | succ n ih =>
    cases js with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have h0 : x.holds (fs 0) := by simpa using h 0
      have hxs : ∀ i : Fin n, (xs.getD i.1 Jet2.zero).holds (fs i.succ) := fun i => by
        simpa using h i.succ
      simpa only [jetSum, Fin.sum_univ_succ] using Jet2.add_holds h0 (ih hlen hxs)

private lemma jetVel_holds {P : ℂ → PowerSeries ℂ} {J : List Jet2} (hJ : PSJetHolds P J) :
    PSJetHolds (fun e => psVel (P e)) (jetVel J) := by
  refine ⟨by simp [jetVel, polyDegree], fun k hk => ?_⟩
  have hget : (jetVel J).getD k Jet2.zero =
      if k = 0 then Jet2.zero else (Jet2.const (1 / (2 * ((k : ℕ) : ℚ) + 3))).mul (J.getD k Jet2.zero) := by
    simp [jetVel, List.getD_eq_getElem?_getD, hk]
  rw [hget]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, psVel, PowerSeries.coeff_mk, Complex.zero_im, Complex.zero_re]
    exact ⟨Jet2.zero_holds, fun _ => trivial⟩
  · simp only [hk0, ↓reduceIte]
    have hkJ := hJ.2 k hk
    have hre : (fun ε : ℝ => (coeff k (psVel (P (ε : ℂ)))).re) =
        fun ε : ℝ => ((1 / (2 * ((k : ℕ) : ℚ) + 3) : ℚ) : ℝ) * (coeff k (P (ε : ℂ))).re := by
      funext ε
      simp only [psVel, PowerSeries.coeff_mk, hk0, ↓reduceIte, Complex.mul_re]
      have him : (((2 * (k : ℂ) + 3)⁻¹ : ℂ)).im = 0 := by
        rw [show (2 * (k : ℂ) + 3) = (((2 * (k : ℝ) + 3 : ℝ) : ℂ)) by push_cast; ring, ← Complex.ofReal_inv]
        exact Complex.ofReal_im _
      have hre_c : (((2 * (k : ℂ) + 3)⁻¹ : ℂ)).re = ((1 / (2 * ((k : ℕ) : ℚ) + 3) : ℚ) : ℝ) := by
        rw [show (2 * (k : ℂ) + 3) = (((2 * (k : ℝ) + 3 : ℝ) : ℂ)) by push_cast; ring, ← Complex.ofReal_inv,
          Complex.ofReal_re]
        push_cast; ring
      rw [him, zero_mul, sub_zero, hre_c]
    refine ⟨hre ▸ Jet2.mul_holds (Jet2.const_holds _) hkJ.1, fun ε => ?_⟩
    simp only [psVel, PowerSeries.coeff_mk, hk0, ↓reduceIte, Complex.mul_im, hkJ.2 ε, mul_zero, zero_add]
    have him : (((2 * (k : ℂ) + 3)⁻¹ : ℂ)).im = 0 := by
      rw [show (2 * (k : ℂ) + 3) = (((2 * (k : ℝ) + 3 : ℝ) : ℂ)) by push_cast; ring, ← Complex.ofReal_inv]
      exact Complex.ofReal_im _
    rw [him, zero_mul]

private lemma jetAdd_holds {P Q : ℂ → PowerSeries ℂ} {JA JB : List Jet2}
    (hA : PSJetHolds P JA) (hB : PSJetHolds Q JB) :
    PSJetHolds (fun e => P e + Q e) (jetAdd JA JB) := by
  refine ⟨by simp [jetAdd, polyDegree], fun k hk => ?_⟩
  have hget : (jetAdd JA JB).getD k Jet2.zero = (JA.getD k Jet2.zero).add (JB.getD k Jet2.zero) := by
    simp [jetAdd, List.getD_eq_getElem?_getD, hk]
  rw [hget]
  exact ⟨by simpa only [map_add, Complex.add_re] using Jet2.add_holds (hA.2 k hk).1 (hB.2 k hk).1,
    fun ε => by simp only [map_add, Complex.add_im, (hA.2 k hk).2 ε, (hB.2 k hk).2 ε, add_zero]⟩

private lemma jetSub_holds {P Q : ℂ → PowerSeries ℂ} {JA JB : List Jet2}
    (hA : PSJetHolds P JA) (hB : PSJetHolds Q JB) :
    PSJetHolds (fun e => P e - Q e) (jetSub JA JB) := by
  refine ⟨by simp [jetSub, polyDegree], fun k hk => ?_⟩
  have hget : (jetSub JA JB).getD k Jet2.zero = (JA.getD k Jet2.zero).sub (JB.getD k Jet2.zero) := by
    simp [jetSub, List.getD_eq_getElem?_getD, hk]
  rw [hget]
  exact ⟨by simpa only [map_sub, Complex.sub_re] using Jet2.sub_holds (hA.2 k hk).1 (hB.2 k hk).1,
    fun ε => by simp only [map_sub, Complex.sub_im, (hA.2 k hk).2 ε, (hB.2 k hk).2 ε, sub_zero]⟩

private lemma jetScale_holds {c : ℂ → ℂ} {jc : Jet2}
    (hc : jc.holds (fun ε => (c (ε : ℂ)).re)) (hcim : ∀ ε : ℝ, (c (ε : ℂ)).im = 0)
    {P : ℂ → PowerSeries ℂ} {J : List Jet2} (hJ : PSJetHolds P J) :
    PSJetHolds (fun e => PowerSeries.C (c e) * P e) (jetScale jc J) := by
  refine ⟨by simp [jetScale, hJ.1], fun k hk => ?_⟩
  have hget : (jetScale jc J).getD k Jet2.zero = jc.mul (J.getD k Jet2.zero) := by
    simp [jetScale, List.getD_eq_getElem?_getD, hJ.1, hk]
  rw [hget]
  have hre : (fun ε : ℝ => (coeff k (PowerSeries.C (c (ε : ℂ)) * P (ε : ℂ))).re) =
      fun ε : ℝ => (c (ε : ℂ)).re * (coeff k (P (ε : ℂ))).re := by
    funext ε
    rw [PowerSeries.coeff_C_mul, Complex.mul_re, hcim ε, (hJ.2 k hk).2 ε, mul_zero, sub_zero]
  refine ⟨hre ▸ Jet2.mul_holds hc (hJ.2 k hk).1, fun ε => ?_⟩
  rw [PowerSeries.coeff_C_mul, Complex.mul_im, hcim ε, (hJ.2 k hk).2 ε, mul_zero, zero_mul, add_zero]

private lemma jetMul_holds {P Q : ℂ → PowerSeries ℂ} {JA JB : List Jet2}
    (hA : PSJetHolds P JA) (hB : PSJetHolds Q JB) :
    PSJetHolds (fun e => P e * Q e) (jetMul JA JB) := by
  refine ⟨by simp [jetMul, polyDegree], fun k hk => ?_⟩
  have hget : (jetMul JA JB).getD k Jet2.zero =
      jetSum ((List.range (k + 1)).map fun (j : ℕ) => (JA.getD j Jet2.zero).mul (JB.getD (k - j) Jet2.zero)) := by
    simp [jetMul, List.getD_eq_getElem?_getD, hk]
  rw [hget]
  have hsum_eq : (fun ε : ℝ => (coeff k (P (ε : ℂ) * Q (ε : ℂ))).re) =
      fun ε : ℝ => ∑ j : Fin (k + 1), (coeff j.1 (P (ε : ℂ))).re * (coeff (k - j.1) (Q (ε : ℂ))).re := by
    funext ε
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (P (ε : ℂ)) * coeff j (Q (ε : ℂ))),
      Complex.re_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
    rw [Complex.mul_re, (hA.2 j.1 (hj.trans_lt hk)).2 ε,
      (hB.2 (k - j.1) ((Nat.sub_le k j.1).trans_lt hk)).2 ε, mul_zero, sub_zero]
  have hholds : (jetSum ((List.range (k + 1)).map fun (j : ℕ) =>
      (JA.getD j Jet2.zero).mul (JB.getD (k - j) Jet2.zero))).holds
      (fun ε : ℝ => ∑ j : Fin (k + 1), (coeff j.1 (P (ε : ℂ))).re * (coeff (k - j.1) (Q (ε : ℂ))).re) := by
    refine jetSum_holds (by simp) fun j => ?_
    have hj : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
    have hgetj : (((List.range (k + 1)).map fun (j : ℕ) =>
        (JA.getD j Jet2.zero).mul (JB.getD (k - j) Jet2.zero)).getD j.1 Jet2.zero) =
        (JA.getD j.1 Jet2.zero).mul (JB.getD (k - j.1) Jet2.zero) := by
      simp [List.getD_eq_getElem?_getD, j.2]
    rw [hgetj]
    exact Jet2.mul_holds (hA.2 j.1 (hj.trans_lt hk)).1 (hB.2 (k - j.1) ((Nat.sub_le k j.1).trans_lt hk)).1
  refine ⟨hsum_eq ▸ hholds, fun ε => ?_⟩
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (P (ε : ℂ)) * coeff j (Q (ε : ℂ))), Complex.im_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Complex.mul_im, (hA.2 j (hj'.trans_lt hk)).2 ε,
    (hB.2 (k - j) ((Nat.sub_le k j).trans_lt hk)).2 ε, mul_zero, zero_mul, add_zero]

private lemma jetConstPS_holds {c : ℂ → ℂ} {jc : Jet2}
    (hc : jc.holds (fun ε => (c (ε : ℂ)).re)) (hcim : ∀ ε : ℝ, (c (ε : ℂ)).im = 0) :
    PSJetHolds (fun e => PowerSeries.C (c e)) (jetConstPS jc) := by
  refine ⟨by simp [jetConstPS, polyDegree], fun k hk => ?_⟩
  cases k with
  | zero =>
    have hget : (jetConstPS jc).getD 0 Jet2.zero = jc := by simp [jetConstPS, List.getD_eq_getElem?_getD]
    rw [hget]
    simpa only [PowerSeries.coeff_zero_C] using ⟨hc, hcim⟩
  | succ k =>
    have hk' : k < polyDegree - 1 := by omega
    have hget : (jetConstPS jc).getD (k + 1) Jet2.zero = Jet2.zero := by
      simp [jetConstPS, List.getD_eq_getElem?_getD, hk']
    rw [hget]
    simpa only [PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte, Complex.zero_re, Complex.zero_im] using
      ⟨Jet2.zero_holds, fun _ => trivial⟩

private lemma jetShiftX_holds {P : ℂ → PowerSeries ℂ} {J : List Jet2} (hJ : PSJetHolds P J) :
    PSJetHolds (fun e => PowerSeries.X * P e) (jetShiftX J) := by
  refine ⟨by simp [jetShiftX, hJ.1, polyDegree], fun k hk => ?_⟩
  cases k with
  | zero =>
    have hget : (jetShiftX J).getD 0 Jet2.zero = Jet2.zero := by simp [jetShiftX, List.getD_eq_getElem?_getD]
    rw [hget]
    have h0 : ∀ e, coeff 0 (PowerSeries.X * P e) = 0 := fun e => by
      simp [PowerSeries.coeff_mul, PowerSeries.coeff_X]
    simp only [h0, Complex.zero_re, Complex.zero_im]
    exact ⟨Jet2.zero_holds, fun _ => trivial⟩
  | succ k =>
    have hk' : k < polyDegree - 1 := by omega
    have hget : (jetShiftX J).getD (k + 1) Jet2.zero = J.getD k Jet2.zero := by
      rw [jetShiftX, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
        List.getElem?_take_of_lt hk', ← List.getD_eq_getElem?_getD]
    rw [hget]
    have hs : ∀ e, coeff (k + 1) (PowerSeries.X * P e) = coeff k (P e) := fun e => by
      rw [PowerSeries.coeff_mul]
      rw [Finset.sum_eq_single (1, k)]
      · simp [PowerSeries.coeff_X]
      · intro p hp hne
        rw [Finset.mem_antidiagonal] at hp
        have hp1 : p.1 ≠ 1 := by
          intro h1
          apply hne
          ext <;> omega
        simp [PowerSeries.coeff_X, hp1]
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_antidiagonal]
        ring
    simp only [hs]
    exact hJ.2 k (by omega)

private lemma jetInvStep_len (W : List Jet2) (k : ℕ) :
    (jetInvStep W [] k).length = k + 1 := by
  induction k with
  | zero => simp [jetInvStep]
  | succ k ih => simp [jetInvStep, ih]

private lemma jetInvStep_getD_le (W : List Jet2) {m k : ℕ} (hm : m ≤ k) :
    (jetInvStep W [] k).getD m Jet2.zero = (jetInvStep W [] m).getD m Jet2.zero := by
  induction k with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp hm; rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rfl
    · have hk : m < (jetInvStep W [] k).length := by rw [jetInvStep_len]; omega
      simp only [jetInvStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
      exact ih (Nat.lt_succ_iff.mp hlt)

private lemma jetInv_holds {W : ℂ → PowerSeries ℂ} {JW : List Jet2} (hW : PSJetHolds W JW) :
    PSJetHolds (fun e => psInv (W e)) (jetInv JW) := by
  have hstep : ∀ k < polyDegree,
      ((jetInvStep JW [] k).getD k Jet2.zero).holds (fun ε => (coeff k (psInv (W (ε : ℂ)))).re) ∧
      ∀ ε : ℝ, (coeff k (psInv (W (ε : ℂ)))).im = 0 := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero =>
        simp only [jetInvStep, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
          psInv, PowerSeries.coeff_mk, psInvRec]
        refine ⟨?_, fun _ => by norm_num⟩
        convert Jet2.const_holds (5 / 3) using 2
        norm_num
      | succ k =>
        have hlen := jetInvStep_len JW k
        have hget : (jetInvStep JW [] (k + 1)).getD (k + 1) Jet2.zero =
            (Jet2.const (-5 / 3)).mul (jetSum ((List.range (k + 1)).map fun (j : ℕ) =>
              (JW.getD (k + 1 - j) Jet2.zero).mul ((jetInvStep JW [] k).getD j Jet2.zero))) := by
          simp [jetInvStep, List.getD_eq_getElem?_getD, hlen]
        rw [hget]
        have hsum_holds : (jetSum ((List.range (k + 1)).map fun (j : ℕ) =>
            (JW.getD (k + 1 - j) Jet2.zero).mul ((jetInvStep JW [] k).getD j Jet2.zero))).holds
            (fun ε : ℝ => ∑ j : Fin (k + 1),
              (coeff (k + 1 - j.1) (W (ε : ℂ))).re * (coeff j.1 (psInv (W (ε : ℂ)))).re) := by
          refine jetSum_holds (by simp) fun j => ?_
          have hj : j.1 < k + 1 := j.2
          have hgetj : (((List.range (k + 1)).map fun (j : ℕ) =>
              (JW.getD (k + 1 - j) Jet2.zero).mul ((jetInvStep JW [] k).getD j Jet2.zero)).getD j.1 Jet2.zero) =
              (JW.getD (k + 1 - j.1) Jet2.zero).mul ((jetInvStep JW [] k).getD j.1 Jet2.zero) := by
            simp [List.getD_eq_getElem?_getD, hj]
          rw [hgetj, jetInvStep_getD_le JW (Nat.lt_succ_iff.mp hj)]
          exact Jet2.mul_holds (hW.2 (k + 1 - j.1) (by omega)).1 (ih j.1 hj (by omega)).1
        have hre : (fun ε : ℝ => (coeff (k + 1) (psInv (W (ε : ℂ)))).re) =
            fun ε : ℝ => ((-5 / 3 : ℚ) : ℝ) * ∑ j : Fin (k + 1),
              (coeff (k + 1 - j.1) (W (ε : ℂ))).re * (coeff j.1 (psInv (W (ε : ℂ)))).re := by
          funext ε
          simp only [psInv, PowerSeries.coeff_mk, psInvRec, Complex.mul_re]
          have hneg : (-(5 / 3 : ℂ)).im = 0 := by norm_num
          have hneg_re : (-(5 / 3 : ℂ)).re = ((-5 / 3 : ℚ) : ℝ) := by norm_num
          rw [hneg, zero_mul, sub_zero, hneg_re,
            Finset.sum_attach (Finset.range (k + 1)) (fun i => coeff (k + 1 - i) (W (ε : ℂ)) * psInvRec (W (ε : ℂ)) i),
            Complex.re_sum, ← Fin.sum_univ_eq_sum_range]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : j.1 < k + 1 := j.2
          have h1 := (hW.2 (k + 1 - j.1) (by omega)).2 ε
          have h2 := (ih j.1 hj (by omega)).2 ε
          simp only [psInv, PowerSeries.coeff_mk] at h2 ⊢
          rw [Complex.mul_re, h1, h2, mul_zero, sub_zero]
        refine ⟨hre ▸ Jet2.mul_holds (Jet2.const_holds (-5 / 3)) hsum_holds, fun ε => ?_⟩
        simp only [psInv, PowerSeries.coeff_mk, psInvRec, Complex.mul_im]
        have hneg : (-(5 / 3 : ℂ)).im = 0 := by norm_num
        rw [hneg, zero_mul, add_zero, Complex.im_sum]
        convert mul_zero (-(5 / 3 : ℂ)).re
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj : j.1 < k + 1 := Finset.mem_range.mp j.2
        have h1 := (hW.2 (k + 1 - j.1) (by omega)).2 ε
        have h2 := (ih j.1 hj (by omega)).2 ε
        simp only [psInv, PowerSeries.coeff_mk] at h2
        rw [Complex.mul_im, h1, h2, mul_zero, zero_mul, add_zero]
  refine ⟨by simp [jetInv, jetInvStep_len, polyDegree], fun k hk => ?_⟩
  rw [jetInv, jetInvStep_getD_le JW (Nat.le_sub_one_of_lt hk)]
  exact hstep k hk

private lemma jetLog_holds {S : ℂ → PowerSeries ℂ} {JS JWinv : List Jet2}
    (hS : PSJetHolds S JS) (hWinv : PSJetHolds (fun e => psInv (psVel (S e))) JWinv) :
    PSJetHolds (fun e => psLog (S e)) (jetLog JS JWinv) := by
  have hprod := jetMul_holds hS hWinv
  refine ⟨by simp [jetLog, polyDegree], fun k hk => ?_⟩
  have hget : (jetLog JS JWinv).getD k Jet2.zero =
      if k = 0 then Jet2.zero else (Jet2.const (-1 / (2 * ((k : ℕ) : ℚ)))).mul ((jetMul JS JWinv).getD k Jet2.zero) := by
    simp [jetLog, List.getD_eq_getElem?_getD, hk]
  rw [hget]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, psLog, map_neg, PowerSeries.coeff_mk, Complex.zero_re, neg_zero,
      Complex.zero_im]
    exact ⟨Jet2.zero_holds, fun _ => trivial⟩
  · simp only [hk0, ↓reduceIte]
    have hre : (fun ε : ℝ => (coeff k (psLog (S (ε : ℂ)))).re) =
        fun ε : ℝ => ((-1 / (2 * ((k : ℕ) : ℚ)) : ℚ) : ℝ) * (coeff k (S (ε : ℂ) * psInv (psVel (S (ε : ℂ))))).re := by
      funext ε
      simp only [psLog, map_neg, PowerSeries.coeff_mk, hk0, ↓reduceIte, Complex.neg_re, Complex.mul_re]
      have him : (((2 * (k : ℂ))⁻¹ : ℂ)).im = 0 := by
        rw [show (2 * (k : ℂ)) = (((2 * (k : ℝ) : ℝ) : ℂ)) by push_cast; ring, ← Complex.ofReal_inv]
        exact Complex.ofReal_im _
      have hre_c : (((2 * (k : ℂ))⁻¹ : ℂ)).re = ((1 / (2 * ((k : ℕ) : ℚ)) : ℚ) : ℝ) := by
        rw [show (2 * (k : ℂ)) = (((2 * (k : ℝ) : ℝ) : ℂ)) by push_cast; ring, ← Complex.ofReal_inv,
          Complex.ofReal_re]
        push_cast; ring
      rw [him, zero_mul, sub_zero, hre_c]
      push_cast; ring
    refine ⟨hre ▸ Jet2.mul_holds (Jet2.const_holds _) (hprod.2 k hk).1, fun ε => ?_⟩
    simp only [psLog, map_neg, PowerSeries.coeff_mk, hk0, ↓reduceIte, Complex.neg_im, Complex.mul_im,
      (hprod.2 k hk).2 ε, mul_zero, zero_add, neg_eq_zero]
    have him : (((2 * (k : ℂ))⁻¹ : ℂ)).im = 0 := by
      rw [show (2 * (k : ℂ)) = (((2 * (k : ℝ) : ℝ) : ℂ)) by push_cast; ring, ← Complex.ofReal_inv]
      exact Complex.ofReal_im _
    rw [him, zero_mul]

private lemma jetExp_holds (a : ℚ) {L : ℂ → PowerSeries ℂ} {JL : List Jet2}
    (hL0 : ∀ e, coeff 0 (L e) = 0) (hL : PSJetHolds L JL) :
    PSJetHolds (fun e => psExp (a : ℂ) (L e)) (jetExp a JL) := by
  have hloop : ∀ m : ℕ, ∀ (fac : ℚ) (powL acc : List Jet2) (Ppow Pacc : ℂ → PowerSeries ℂ),
      m ≤ polyDegree →
      fac = ((polyDegree - m).factorial : ℚ) →
      (∀ e, ∀ j < polyDegree - m, coeff j (Ppow e) = 0) →
      PSJetHolds Ppow powL →
      PSJetHolds Pacc acc →
      PSJetHolds (fun e => Pacc e + PowerSeries.mk fun k =>
        ∑ i ∈ Finset.Ico (polyDegree - m) (min (k + 1) polyDegree),
          (i.factorial : ℂ)⁻¹ * (a : ℂ) ^ i * coeff k (Ppow e * (L e) ^ (i - (polyDegree - m))))
        (jetExp.loop a JL m fac powL acc) := by
    intro m
    induction m with
    | zero =>
      intro fac powL acc Ppow Pacc _ _ _ _ hPacc
      refine ⟨hPacc.1, fun k hk => ?_⟩
      have hico : Finset.Ico (polyDegree - 0) (min (k + 1) polyDegree) = ∅ := by
        rw [Finset.Ico_eq_empty_iff]; omega
      simp only [jetExp.loop, map_add, PowerSeries.coeff_mk, hico, Finset.sum_empty, add_zero]
      exact hPacc.2 k hk
    | succ m ih =>
      intro fac powL acc Ppow Pacc hm hfac hPpow0 hPpow hPacc
      have hfac_next : fac * ((polyDegree - 1 - m + 1 : ℕ) : ℚ) = ((polyDegree - m).factorial : ℚ) := by
        rw [show polyDegree - 1 - m + 1 = polyDegree - m by omega,
          show polyDegree - m = (polyDegree - (m + 1)) + 1 by omega, Nat.factorial_succ]
        rw [hfac]; push_cast; ring
      have hnextPow0 : ∀ e, ∀ j < polyDegree - m, coeff j (Ppow e * L e) = 0 := by
        intro e j hj
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp_sum : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
        by_cases hp2 : p.2 = 0
        · rw [hp2, hL0 e, mul_zero]
        · have hp1 : p.1 < polyDegree - (m + 1) := by omega
          rw [hPpow0 e p.1 hp1, zero_mul]
      have hnextAcc : PSJetHolds (fun e => Pacc e + PowerSeries.C (((a ^ (polyDegree - 1 - m) / fac : ℚ) : ℂ)) * Ppow e)
          (jetAdd acc (jetScale (Jet2.const (a ^ (polyDegree - 1 - m) / fac)) powL)) :=
        jetAdd_holds hPacc (jetScale_holds (Jet2.const_holds _) (fun _ => Complex.ofReal_im _) hPpow)
      have hnextPow : PSJetHolds (fun e => Ppow e * L e) (jetMul powL JL) := jetMul_holds hPpow hL
      have hih := ih (fac * ((polyDegree - 1 - m + 1 : ℕ) : ℚ)) (jetMul powL JL)
        (jetAdd acc (jetScale (Jet2.const (a ^ (polyDegree - 1 - m) / fac)) powL))
        (fun e => Ppow e * L e)
        (fun e => Pacc e + PowerSeries.C (((a ^ (polyDegree - 1 - m) / fac : ℚ) : ℂ)) * Ppow e)
        (by omega) hfac_next hnextPow0 hnextPow hnextAcc
      refine ⟨hih.1, fun k hk => ?_⟩
      have hEq : ∀ e, coeff k (Pacc e + PowerSeries.mk fun k' =>
          ∑ i ∈ Finset.Ico (polyDegree - (m + 1)) (min (k' + 1) polyDegree),
            (i.factorial : ℂ)⁻¹ * (a : ℂ) ^ i * coeff k' (Ppow e * (L e) ^ (i - (polyDegree - (m + 1))))) =
          coeff k ((Pacc e + PowerSeries.C (((a ^ (polyDegree - 1 - m) / fac : ℚ) : ℂ)) * Ppow e) +
            PowerSeries.mk fun k' =>
              ∑ i ∈ Finset.Ico (polyDegree - m) (min (k' + 1) polyDegree),
                (i.factorial : ℂ)⁻¹ * (a : ℂ) ^ i * coeff k' (Ppow e * L e * (L e) ^ (i - (polyDegree - m)))) := by
        intro e
        simp only [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
        have hsplit : polyDegree - (m + 1) < min (k + 1) polyDegree ∨ min (k + 1) polyDegree ≤ polyDegree - (m + 1) :=
          lt_or_ge _ _
        rcases hsplit with hlt | hge
        · have hico : Finset.Ico (polyDegree - (m + 1)) (min (k + 1) polyDegree) =
              insert (polyDegree - (m + 1)) (Finset.Ico (polyDegree - m) (min (k + 1) polyDegree)) := by
            ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hico, Finset.sum_insert (by simp [Finset.mem_Ico]; omega)]
          have h0 : polyDegree - (m + 1) - (polyDegree - (m + 1)) = 0 := Nat.sub_self _
          rw [h0, pow_zero, mul_one, show polyDegree - 1 - m = polyDegree - (m + 1) by omega]
          have hcoef : (((a ^ (polyDegree - (m + 1)) / fac : ℚ) : ℂ)) =
              ((polyDegree - (m + 1)).factorial : ℂ)⁻¹ * (a : ℂ) ^ (polyDegree - (m + 1)) := by
            rw [hfac]; push_cast; ring
          rw [hcoef]
          have htail : ∑ i ∈ Finset.Ico (polyDegree - m) (min (k + 1) polyDegree),
              (i.factorial : ℂ)⁻¹ * (a : ℂ) ^ i * coeff k (Ppow e * (L e) ^ (i - (polyDegree - (m + 1)))) =
              ∑ i ∈ Finset.Ico (polyDegree - m) (min (k + 1) polyDegree),
                (i.factorial : ℂ)⁻¹ * (a : ℂ) ^ i * coeff k (Ppow e * L e * (L e) ^ (i - (polyDegree - m))) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi' : polyDegree - m ≤ i := (Finset.mem_Ico.mp hi).1
            rw [show i - (polyDegree - (m + 1)) = (i - (polyDegree - m)) + 1 by omega, pow_succ']
            simp only [mul_assoc]
          rw [htail]; ring
        · have hico1 : Finset.Ico (polyDegree - (m + 1)) (min (k + 1) polyDegree) = ∅ :=
            Finset.Ico_eq_empty_iff.mpr (not_lt.mpr hge)
          have hico2 : Finset.Ico (polyDegree - m) (min (k + 1) polyDegree) = ∅ :=
            Finset.Ico_eq_empty_iff.mpr (by omega)
          rw [hico1, hico2, Finset.sum_empty, Finset.sum_empty]
          have hklt : k < polyDegree - (m + 1) := by omega
          rw [hPpow0 e k hklt, mul_zero, add_zero]; ring
      have hre : (fun ε : ℝ => (coeff k (Pacc (ε : ℂ) + PowerSeries.mk fun k' =>
          ∑ i ∈ Finset.Ico (polyDegree - (m + 1)) (min (k' + 1) polyDegree),
            (i.factorial : ℂ)⁻¹ * (a : ℂ) ^ i * coeff k' (Ppow (ε : ℂ) * (L (ε : ℂ)) ^ (i - (polyDegree - (m + 1)))))).re) =
          fun ε : ℝ => (coeff k ((Pacc (ε : ℂ) + PowerSeries.C (((a ^ (polyDegree - 1 - m) / fac : ℚ) : ℂ)) * Ppow (ε : ℂ)) +
            PowerSeries.mk fun k' =>
              ∑ i ∈ Finset.Ico (polyDegree - m) (min (k' + 1) polyDegree),
                (i.factorial : ℂ)⁻¹ * (a : ℂ) ^ i * coeff k' (Ppow (ε : ℂ) * L (ε : ℂ) * (L (ε : ℂ)) ^ (i - (polyDegree - m))))).re := by
        funext ε; rw [hEq (ε : ℂ)]
      refine ⟨hre ▸ (hih.2 k hk).1, fun ε => ?_⟩
      rw [hEq (ε : ℂ)]
      exact (hih.2 k hk).2 ε
  have hzero : PSJetHolds (fun _ => (0 : PowerSeries ℂ)) (List.replicate polyDegree Jet2.zero) := by
    refine ⟨by simp, fun k hk => ?_⟩
    have hget : (List.replicate polyDegree Jet2.zero).getD k Jet2.zero = Jet2.zero := by
      simp [List.getD_eq_getElem?_getD, hk]
    rw [hget]
    simp only [map_zero, Complex.zero_re, Complex.zero_im]
    exact ⟨Jet2.zero_holds, fun _ => trivial⟩
  have hone : PSJetHolds (fun _ => (1 : PowerSeries ℂ)) (jetConstPS (Jet2.const 1)) :=
    jetConstPS_holds (c := fun _ => (1 : ℂ)) (by simpa using Jet2.const_holds 1) (fun _ => rfl)
  have hres := hloop polyDegree 1 (jetConstPS (Jet2.const 1)) (List.replicate polyDegree Jet2.zero)
    (fun _ => 1) (fun _ => 0) le_rfl (by simp) (fun _ j hj => by simp at hj) hone hzero
  refine ⟨hres.1, fun k hk => ?_⟩
  have hEq : ∀ e, coeff k (psExp (a : ℂ) (L e)) =
      coeff k ((0 : PowerSeries ℂ) + PowerSeries.mk fun k' =>
        ∑ i ∈ Finset.Ico (polyDegree - polyDegree) (min (k' + 1) polyDegree),
          (i.factorial : ℂ)⁻¹ * (a : ℂ) ^ i * coeff k' (1 * (L e) ^ (i - (polyDegree - polyDegree)))) := by
    intro e
    simp only [psExp, zero_add, PowerSeries.coeff_mk, Nat.sub_self, Nat.sub_zero, one_mul,
      min_eq_left (Nat.succ_le_of_lt hk), Nat.Ico_zero_eq_range]
  have hre : (fun ε : ℝ => (coeff k (psExp (a : ℂ) (L (ε : ℂ)))).re) =
      fun ε : ℝ => (coeff k ((0 : PowerSeries ℂ) + PowerSeries.mk fun k' =>
        ∑ i ∈ Finset.Ico (polyDegree - polyDegree) (min (k' + 1) polyDegree),
          (i.factorial : ℂ)⁻¹ * (a : ℂ) ^ i * coeff k' (1 * (L (ε : ℂ)) ^ (i - (polyDegree - polyDegree))))).re := by
    funext ε; rw [hEq (ε : ℂ)]
  refine ⟨hre ▸ (hres.2 k hk).1, fun ε => ?_⟩
  rw [hEq (ε : ℂ)]
  exact (hres.2 k hk).2 ε

private lemma centerEta_real (ε : ℝ) :
    (RadialImplosion.Center.centerEta (ε : ℂ)).re = (2 * ε)⁻¹ ∧
    (RadialImplosion.Center.centerEta (ε : ℂ)).im = 0 := by
  simp only [RadialImplosion.Center.centerEta]
  have h2 : (2 * (ε : ℂ)) = (((2 * ε : ℝ) : ℂ)) := by push_cast; ring
  rw [h2, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨rfl, rfl⟩

private lemma centerDecay_real (ε : ℝ) :
    (RadialImplosion.Center.centerDecay (ε : ℂ)).re = (2 * ε)⁻¹ * (5 / 3 : ℚ) ∧
    (RadialImplosion.Center.centerDecay (ε : ℂ)).im = 0 := by
  simp only [RadialImplosion.Center.centerDecay, RadialImplosion.Center.centerEta]
  have h2 : (2 * (ε : ℂ)) = (((2 * ε : ℝ) : ℂ)) := by push_cast; ring
  rw [h2, ← Complex.ofReal_inv, div_eq_mul_inv]
  have h53 : ((3 / 5 : ℂ)⁻¹) = ((((5 / 3 : ℚ) : ℝ) : ℂ)) := by norm_num
  rw [h53, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨rfl, rfl⟩

private lemma jetJ_holds {S : ℂ → PowerSeries ℂ} {JS : List Jet2} (hS : PSJetHolds S JS) :
    PSJetHolds (fun e => psJ (S e)) (jetJ JS (jetVel JS)) := by
  have hW := jetVel_holds hS
  have hJ_raw := jetSub_holds
    (jetAdd_holds
      (jetSub_holds
        (jetAdd_holds (jetConstPS_holds (c := fun _ => (-4 / 25 : ℂ)) (by simpa using Jet2.const_holds (-4 / 25)) (fun _ => by norm_num))
          (jetScale_holds (c := fun _ => (3 / 5 : ℂ)) (by simpa using Jet2.const_holds (3 / 5)) (fun _ => by norm_num) hS))
        (jetScale_holds (c := fun _ => (6 / 5 : ℂ)) (by simpa using Jet2.const_holds (6 / 5)) (fun _ => by norm_num) hW))
      (jetMul_holds hW hS))
    (jetScale_holds (c := fun _ => (2 : ℂ)) (by simpa using Jet2.const_holds 2) (fun _ => by norm_num) (jetMul_holds hW hW))
  have heq : (fun e => psJ (S e)) = fun e =>
      ((PowerSeries.C (-4 / 25 : ℂ) + PowerSeries.C (3 / 5 : ℂ) * S e - PowerSeries.C (6 / 5 : ℂ) * psVel (S e) +
        psVel (S e) * S e) - PowerSeries.C (2 : ℂ) * (psVel (S e) * psVel (S e))) := funext fun e => by
    dsimp [psJ]; ring
  rw [heq]
  unfold jetJ
  exact hJ_raw

private lemma jetE_holds {S : ℂ → PowerSeries ℂ} {exp53 Winv : List Jet2}
    (hexp53 : PSJetHolds (fun e => psExp (5 / 3) (psLog (S e))) exp53)
    (hWinv : PSJetHolds (fun e => psInv (psVel (S e))) Winv) :
    PSJetHolds (fun e => psE e (S e)) (jetE exp53 Winv) := by
  have hdec_holds : jetDecay.holds (fun ε => (RadialImplosion.Center.centerDecay (ε : ℂ)).re) := by
    rw [show (fun ε : ℝ => (RadialImplosion.Center.centerDecay (ε : ℂ)).re) = fun ε => (2 * ε)⁻¹ * ((5 / 3 : ℚ) : ℝ) from
      funext fun ε => (centerDecay_real ε).1]
    exact jetDecay_holds
  have heta_holds : jetEta.holds (fun ε => (RadialImplosion.Center.centerEta (ε : ℂ)).re) := by
    rw [show (fun ε : ℝ => (RadialImplosion.Center.centerEta (ε : ℂ)).re) = fun ε => (2 * ε)⁻¹ from
      funext fun ε => (centerEta_real ε).1]
    exact jetEta_holds
  have hE_raw := jetSub_holds
    (jetConstPS_holds (c := RadialImplosion.Center.centerDecay) hdec_holds (fun ε => (centerDecay_real ε).2))
    (jetScale_holds (c := RadialImplosion.Center.centerEta) heta_holds (fun ε => (centerEta_real ε).2)
      (jetMul_holds hexp53 hWinv))
  have heq : (fun e => psE e (S e)) = fun e =>
      PowerSeries.C (RadialImplosion.Center.centerDecay e) -
        PowerSeries.C (RadialImplosion.Center.centerEta e) * (psExp (5 / 3) (psLog (S e)) * psInv (psVel (S e))) := funext fun e => by
    dsimp [psE]; ring
  rw [heq]
  unfold jetE
  exact hE_raw

private lemma jetRHS_holds {S : ℂ → PowerSeries ℂ} {JS exp1 J E : List Jet2}
    (hS : PSJetHolds S JS)
    (hexp1 : PSJetHolds (fun e => psExp 1 (psLog (S e))) exp1)
    (hJ : PSJetHolds (fun e => psJ (S e)) J)
    (hE : PSJetHolds (fun e => psE e (S e)) E) :
    PSJetHolds (fun e => psRHS e (S e)) (jetRHS JS exp1 J E) := by
  have heta_holds : jetEta.holds (fun ε => (RadialImplosion.Center.centerEta (ε : ℂ)).re) := by
    rw [show (fun ε : ℝ => (RadialImplosion.Center.centerEta (ε : ℂ)).re) = fun ε => (2 * ε)⁻¹ from
      funext fun ε => (centerEta_real ε).1]
    exact jetEta_holds
  have hrhs_raw := jetAdd_holds
    (jetShiftX_holds (jetScale_holds (c := RadialImplosion.Center.centerEta) heta_holds
      (fun ε => (centerEta_real ε).2) (jetMul_holds hexp1 hJ)))
    (jetMul_holds hE hS)
  have heq : (fun e => psRHS e (S e)) = fun e =>
      PowerSeries.X * (PowerSeries.C (RadialImplosion.Center.centerEta e) * (psExp 1 (psLog (S e)) * psJ (S e))) +
        psE e (S e) * S e := funext fun e => by
    dsimp [psRHS]; ring
  rw [heq]
  unfold jetRHS
  exact hrhs_raw

private lemma jetStepOf_holds {S : ℂ → PowerSeries ℂ} {rhs : List Jet2}
    (hrhs : PSJetHolds (fun e => psRHS e (S e)) rhs) :
    PSJetHolds (fun e =>
      let r := psRHS e (S e)
      PowerSeries.mk fun k =>
        if k = 0 then 0 else (2 * ((k - 1 : ℕ) : ℂ) + (RadialImplosion.Center.centerDecay e + 2))⁻¹ * coeff k r)
      (jetStepOf rhs) := by
  refine ⟨by simp [jetStepOf, polyDegree], fun k hk => ?_⟩
  have hget : (jetStepOf rhs).getD k Jet2.zero =
      if k = 0 then Jet2.zero else
        (jetDecay.add (Jet2.const (2 * (k : ℚ)))).inv.mul (rhs.getD k Jet2.zero) := by
    simp [jetStepOf, List.getD_eq_getElem?_getD, hk]
  rw [hget]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, PowerSeries.coeff_mk, Complex.zero_re, Complex.zero_im]
    exact ⟨Jet2.zero_holds, fun _ => trivial⟩
  · simp only [hk0, ↓reduceIte]
    have hchk : checkJetDenoms = true := jetDenoms_checked
    have hdk : 0 < (jetDecay.add (Jet2.const (2 * ((k : ℕ) : ℚ)))).val.lo ∧
        0 < (jetDecay.add (Jet2.const (2 * ((k : ℕ) : ℚ)))).range.lo := by
      have hall := List.all_eq_true.mp hchk k (List.mem_range.mpr hk)
      simpa [hk0] using hall
    have hd_holds : (jetDecay.add (Jet2.const (2 * ((k : ℕ) : ℚ)))).holds
        (fun ε => (2 * ε)⁻¹ * (5 / 3 : ℚ) + ((2 * ((k : ℕ) : ℚ) : ℚ) : ℝ)) :=
      Jet2.add_holds jetDecay_holds (Jet2.const_holds _)
    have hd_ne : ∀ x ∈ centerOpen, (2 * x)⁻¹ * (5 / 3 : ℚ) + ((2 * ((k : ℕ) : ℚ) : ℚ) : ℝ) ≠ 0 := by
      intro x hx
      have hx1 : (1 / 2 : ℝ) < x := hx.1
      have hx2 : x < (3 / 5 : ℝ) := hx.2
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      have hinv : (0 : ℝ) < (2 * x)⁻¹ := by positivity
      have hcast : ((2 * ((k : ℕ) : ℚ) : ℚ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
      rw [hcast]
      positivity
    have hinv_holds : (jetDecay.add (Jet2.const (2 * ((k : ℕ) : ℚ)))).inv.holds
        (fun ε => ((2 * ε)⁻¹ * (5 / 3 : ℚ) + ((2 * ((k : ℕ) : ℚ) : ℚ) : ℝ))⁻¹) :=
      Jet2.inv_holds hd_holds hdk.1 hdk.2 hd_ne
    have hden_real : ∀ ε : ℝ,
        (2 * ((k - 1 : ℕ) : ℂ) + (RadialImplosion.Center.centerDecay (ε : ℂ) + 2))⁻¹ =
        ((((2 * ε)⁻¹ * (5 / 3 : ℚ) + ((2 * ((k : ℕ) : ℚ) : ℚ) : ℝ))⁻¹ : ℝ) : ℂ) := by
      intro ε
      have hk1 : (k - 1 : ℕ) + 1 = k := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)
      have h2 : (2 * ((k - 1 : ℕ) : ℂ) + (RadialImplosion.Center.centerDecay (ε : ℂ) + 2)) =
          (((2 * ε)⁻¹ * (5 / 3 : ℚ) + ((2 * ((k : ℕ) : ℚ) : ℚ) : ℝ) : ℝ) : ℂ) := by
        simp only [RadialImplosion.Center.centerDecay, RadialImplosion.Center.centerEta]
        have hc : (2 * (ε : ℂ)) = (((2 * ε : ℝ) : ℂ)) := by push_cast; ring
        rw [hc, ← Complex.ofReal_inv, div_eq_mul_inv]
        have hkn : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk0), Nat.cast_one]
        rw [hkn]
        push_cast
        ring
      rw [h2, ← Complex.ofReal_inv]
    have hprod := Jet2.mul_holds hinv_holds (hrhs.2 k hk).1
    have hre : (fun ε : ℝ => (coeff k (PowerSeries.mk fun k' =>
        if k' = 0 then 0 else (2 * ((k' - 1 : ℕ) : ℂ) + (RadialImplosion.Center.centerDecay (ε : ℂ) + 2))⁻¹ *
          coeff k' (psRHS (ε : ℂ) (S (ε : ℂ))))).re) =
        fun ε : ℝ => ((2 * ε)⁻¹ * (5 / 3 : ℚ) + ((2 * ((k : ℕ) : ℚ) : ℚ) : ℝ))⁻¹ * (coeff k (psRHS (ε : ℂ) (S (ε : ℂ)))).re := by
      funext ε
      simp only [PowerSeries.coeff_mk, hk0, ↓reduceIte, hden_real ε, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    refine ⟨hre ▸ hprod, fun ε => ?_⟩
    simp only [PowerSeries.coeff_mk, hk0, ↓reduceIte, hden_real ε, Complex.mul_im,
      Complex.ofReal_im, zero_mul, add_zero, (hrhs.2 k hk).2 ε, mul_zero]

private lemma jetStep_holds {S : ℂ → PowerSeries ℂ} {JS : List Jet2} (hS : PSJetHolds S JS) :
    PSJetHolds (fun e =>
      let rhs := psRHS e (S e)
      PowerSeries.mk fun k =>
        if k = 0 then 0 else (2 * ((k - 1 : ℕ) : ℂ) + (RadialImplosion.Center.centerDecay e + 2))⁻¹ * coeff k rhs)
      (jetStep JS) := by
  have hW := jetVel_holds hS
  have hWinv := jetInv_holds hW
  have hL := jetLog_holds hS hWinv
  have hL0 : ∀ e, coeff 0 (psLog (S e)) = 0 := fun e => by simp [psLog]
  have hexp1 : PSJetHolds (fun e => psExp 1 (psLog (S e))) (jetExp 1 (jetLog JS (jetInv (jetVel JS)))) := by
    simpa using jetExp_holds 1 hL0 hL
  have hexp53 : PSJetHolds (fun e => psExp (5 / 3) (psLog (S e))) (jetExp (5 / 3) (jetLog JS (jetInv (jetVel JS)))) := by
    simpa using jetExp_holds (5 / 3) hL0 hL
  exact jetStepOf_holds (jetRHS_holds hS hexp1 (jetJ_holds hS) (jetE_holds hexp53 hWinv))

private lemma iterJet_holds (n : ℕ) : PSJetHolds (iterPS n) (iterJet n) := by
  induction n with
  | zero =>
    refine ⟨by simp [iterJet], fun k hk => ?_⟩
    have hget : (iterJet 0).getD k Jet2.zero = Jet2.zero := by
      simp [iterJet, List.getD_eq_getElem?_getD, hk]
    rw [hget]
    simp only [iterPS, map_zero, Complex.zero_re, Complex.zero_im]
    exact ⟨Jet2.zero_holds, fun _ => trivial⟩
  | succ n ih =>
    exact jetStep_holds ih

private lemma jetEvalZ25_holds {P : ℂ → PowerSeries ℂ} {J : List Jet2} (hJ : PSJetHolds P J) :
    (jetEvalZ25 J).holds (fun ε => (∑ k ∈ Finset.range polyDegree, coeff k (P (ε : ℂ)) * (1 / 25 : ℂ) ^ k).re) := by
  have hsum : (jetSum ((List.range polyDegree).map fun (k : ℕ) =>
      (Jet2.const ((1 / 25 : ℚ) ^ k)).mul (J.getD k Jet2.zero))).holds
      (fun ε => ∑ k : Fin polyDegree, (((1 / 25 : ℚ) ^ k.1 : ℚ) : ℝ) * (coeff k.1 (P (ε : ℂ))).re) := by
    refine jetSum_holds (by simp) fun k => ?_
    have hget : (((List.range polyDegree).map fun (k : ℕ) =>
        (Jet2.const ((1 / 25 : ℚ) ^ k)).mul (J.getD k Jet2.zero)).getD k.1 Jet2.zero) =
        (Jet2.const ((1 / 25 : ℚ) ^ k.1)).mul (J.getD k.1 Jet2.zero) := by
      simp [List.getD_eq_getElem?_getD, k.2]
    rw [hget]
    exact Jet2.mul_holds (Jet2.const_holds _) (hJ.2 k.1 k.2).1
  have hEq : (fun ε : ℝ => (∑ k ∈ Finset.range polyDegree, coeff k (P (ε : ℂ)) * (1 / 25 : ℂ) ^ k).re) =
      fun ε : ℝ => ∑ k : Fin polyDegree, (((1 / 25 : ℚ) ^ k.1 : ℚ) : ℝ) * (coeff k.1 (P (ε : ℂ))).re := by
    funext ε
    rw [Complex.re_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp : ((1 / 25 : ℂ) ^ k.1) = (((((1 / 25 : ℚ) ^ k.1 : ℚ) : ℝ)) : ℂ) := by push_cast; ring
    rw [hp, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re, mul_comm]
  exact hEq ▸ hsum

private lemma centerStartPolyJet_holds (j : Fin 3) :
    (centerStartPolyJet j).holds (fun ε => centerStartPolyReal 20 ε j) := by
  have hS := iterJet_holds 20
  have hW := jetVel_holds hS
  have hL := jetLog_holds hS (jetInv_holds hW)
  have heS := jetEvalZ25_holds hS
  have heW := jetEvalZ25_holds hW
  have heL := jetEvalZ25_holds hL
  fin_cases j
  · have h0 := Jet2.mul_holds (Jet2.const_holds 16) (Jet2.add_holds (Jet2.const_holds (-1 / 5)) heW)
    have hEq : (fun ε : ℝ => centerStartPolyReal 20 ε 0) =
        fun ε : ℝ => (16 : ℚ) * ((-1 / 5 : ℚ) + (∑ k ∈ Finset.range polyDegree, coeff k (psVel (iterPS 20 (ε : ℂ))) * (1 / 25 : ℂ) ^ k).re) := by
      funext ε
      simp [centerStartPolyReal, centerStartPolyComplex, polyDegree, Complex.mul_re, Complex.add_re]
      norm_num
    exact hEq ▸ h0
  · have h1 := Jet2.sub_holds (Jet2.add_holds (Jet2.const_holds (-1 / 5)) heS)
      (Jet2.mul_holds (Jet2.const_holds 2) heW)
    have hEq : (fun ε : ℝ => centerStartPolyReal 20 ε 1) =
        fun ε : ℝ => ((-1 / 5 : ℚ) + (∑ k ∈ Finset.range polyDegree, coeff k (iterPS 20 (ε : ℂ)) * (1 / 25 : ℂ) ^ k).re) -
          (2 : ℚ) * (∑ k ∈ Finset.range polyDegree, coeff k (psVel (iterPS 20 (ε : ℂ))) * (1 / 25 : ℂ) ^ k).re := by
      funext ε
      simp [centerStartPolyReal, centerStartPolyComplex, polyDegree, Complex.sub_re, Complex.add_re, Complex.mul_re]
      norm_num
    exact hEq ▸ h1
  · have h2 := Jet2.mul_holds (Jet2.const_holds 4) heL
    have hEq : (fun ε : ℝ => centerStartPolyReal 20 ε 2) =
        fun ε : ℝ => (4 : ℚ) * (∑ k ∈ Finset.range polyDegree, coeff k (psLog (iterPS 20 (ε : ℂ))) * (1 / 25 : ℂ) ^ k).re := by
      funext ε
      simp [centerStartPolyReal, centerStartPolyComplex, polyDegree, Complex.mul_re]
    exact hEq ▸ h2

private def checkStartMatZeroCols : Bool :=
  (List.finRange 3).all fun j =>
    decide (RadialImplosion.Numeric.centerTransport.start j 1 = 0 ∧
      RadialImplosion.Numeric.centerTransport.start j 2 = 0)

private theorem startMatZeroCols_checked : checkStartMatZeroCols = true := by decide +native

theorem eps_mem_centerClosedDisk_of_mem_epsInterval {ε : ℝ}
    (hε : ε ∈ Icc ((eps0Q : ℝ) - (deltaQ : ℝ)) ((eps0Q : ℝ) + (deltaQ : ℝ))) :
    (ε : ℂ) ∈ centerClosedDisk := by
  rw [centerClosedDisk, mem_closedBall, dist_eq_norm]
  have hcast : ((ε : ℂ) - (RadialImplosion.Center.centerEpsilonReference : ℂ)) =
      (((ε - (eps0Q : ℝ) : ℝ)) : ℂ) := by
    simp only [eps0Q, RadialImplosion.Center.centerEpsilonReference]
    push_cast; norm_num
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_le]
  simp only [Set.mem_Icc, deltaQ] at hε
  constructor <;> norm_num at hε ⊢ <;> linarith

private lemma centerStart_exact_remainder_bound {ε : ℝ} (hε : ε ∈ epsInterval) (j : Fin 3) :
    |centerStart ε (eps_mem_centerClosedDisk_of_mem_epsInterval hε) j -
        centerStartPolyReal 20 ε j| ≤
      ((centerChartScaleQ j * (centerChartTailQ j + deltaQ * (centerChartTailQ j / 0.00099)) : ℚ) : ℝ) := by
  let F (e : ℝ) := (centerChartRemainder (e : ℂ) j).re
  have hc (x : ℝ) (hx : x ∈ epsInterval) :
      |x - RadialImplosion.Center.centerEpsilonReference| ≤ 1e-8 := by
    rw [abs_le]
    change (eps0Q : ℝ) - (deltaQ : ℝ) ≤ x ∧ x ≤ (eps0Q : ℝ) + (deltaQ : ℝ) at hx
    norm_num [eps0Q, deltaQ, RadialImplosion.Center.centerEpsilonReference] at hx ⊢
    constructor <;> linarith [hx.1, hx.2]
  have htail : (centerChartTailQ j : ℝ) =
      centerChartRemainderFactor j * (2 / 25 : ℝ) ^ 21 := by
    fin_cases j <;> norm_num [centerChartTailQ, centerChartRemainderFactor]
  have h (x : ℝ) (hx : x ∈ epsInterval) := centerChartRemainder_value_and_derivative (hc x hx) j
  have hdiff : DifferentiableOn ℝ F epsInterval := fun x hx => (h x hx).2.1.differentiableWithinAt
  have hder : ∀ x ∈ epsInterval, |deriv F x| ≤ (centerChartTailQ j : ℝ) / 0.00099 := by
    intro x hx
    rw [htail]
    exact (h x hx).2.2
  have hvar := mvt_diff_le_on hdiff hder hε
  have hval : |F (eps0Q : ℝ)| ≤ (centerChartTailQ j : ℝ) := htail ▸ (h _ eps0_mem_epsInterval).1
  have hF : |F ε| ≤ (centerChartTailQ j : ℝ) +
      (deltaQ : ℝ) * ((centerChartTailQ j : ℝ) / 0.00099) := by
    calc
      |F ε| = |F (eps0Q : ℝ) + (F ε - F (eps0Q : ℝ))| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hval hvar)
  have hR := congrArg Complex.re (centerStart_sub_exactPoly
    (eps_mem_centerClosedDisk_of_mem_epsInterval hε) j)
  have hE : centerStart ε (eps_mem_centerClosedDisk_of_mem_epsInterval hε) j -
      centerStartPolyReal 20 ε j = (centerChartScaleQ j : ℝ) * F ε := by
    fin_cases j <;>
      simpa [centerStart, centerStartPolyReal, centerChartScaleQ, F, Complex.mul_re] using hR
  rw [hE, abs_mul, abs_of_nonneg (by fin_cases j <;> norm_num [centerChartScaleQ])]
  push_cast
  exact mul_le_mul_of_nonneg_left hF (by fin_cases j <;> norm_num [centerChartScaleQ])

/-- The center contribution to the nonlinear residual at node zero,
including the offset of the analytic start from the exported nominal node. -/
theorem centerStart_hlocal_bound {p : RadialImplosion.Parameter}
    (hp : |p 0 - referenceParameter 0| ≤ matchingRadius) (j : Fin 3) :
    let hε : (p 0 : ℂ) ∈ centerClosedDisk :=
      eps_mem_centerClosedDisk_of_mem_epsInterval (by
        have h0 : referenceParameter 0 = (eps0Q : ℝ) := by norm_num [referenceParameter, eps0Q]
        have hd : matchingRadius = (deltaQ : ℝ) := by norm_num [matchingRadius, deltaQ]
        rw [← h0, ← hd]; exact ⟨by linarith [(abs_le.mp hp).1], by linarith [(abs_le.mp hp).2]⟩)
    |centerStart (p 0) hε j - (centerReferenceStart j : ℝ) -
        ∑ k : Fin 3, (RadialImplosion.Numeric.realMatrix RadialImplosion.Numeric.centerTransport.start j k) * (p k - referenceParameter k)| ≤
      RadialImplosion.Numeric.centerTransport.startError j := by
  intro hε
  have h0 : referenceParameter 0 = (eps0Q : ℝ) := by norm_num [referenceParameter, eps0Q]
  have hd : matchingRadius = (deltaQ : ℝ) := by norm_num [matchingRadius, deltaQ]
  have hδ : |p 0 - (eps0Q : ℝ)| ≤ (deltaQ : ℝ) := by rw [← h0, ← hd]; exact hp
  have hε_int : p 0 ∈ epsInterval := by
    exact ⟨by linarith [(abs_le.mp hδ).1], by linarith [(abs_le.mp hδ).2]⟩
  have hcols : RadialImplosion.Numeric.centerTransport.start j 1 = 0 ∧
      RadialImplosion.Numeric.centerTransport.start j 2 = 0 := by
    have hall := List.all_eq_true.mp startMatZeroCols_checked j (List.mem_finRange j)
    simpa using hall
  let d := RadialImplosion.Numeric.centerTransport.start j 0
  let c := centerReferenceStart j
  let f (ε : ℝ) := centerStartPolyReal 20 ε j
  let J := centerStartPolyJet j
  have hsum : ∑ k : Fin 3, (RadialImplosion.Numeric.realMatrix RadialImplosion.Numeric.centerTransport.start j k) *
        (p k - referenceParameter k) = (d : ℝ) * (p 0 - (eps0Q : ℝ)) := by
    rw [Fin.sum_univ_three]
    simp only [RadialImplosion.Numeric.realMatrix, hcols.1, hcols.2, Rat.cast_zero, zero_mul,
      add_zero, h0, d]
  rw [hsum]
  have hf : J.holds f := centerStartPolyJet_holds j
  have htail := centerStart_exact_remainder_bound hε_int j
  have hTaylor := Jet2.taylor_bound_half hf hε_int
  have hdNom := DI.abs_sub_le_radiusAbout hf.2.2.1 d
  have hcNom := DI.abs_sub_le_radiusAbout hf.2.1 c
  have hder : |(deriv f (eps0Q : ℝ) - (d : ℝ)) * (p 0 - (eps0Q : ℝ))| ≤
      (deltaQ : ℝ) * (J.dval.radiusAbout d : ℝ) := by
    rw [abs_mul, mul_comm |deriv f (eps0Q : ℝ) - (d : ℝ)|]
    exact mul_le_mul hδ hdNom (abs_nonneg _) ((abs_nonneg _).trans hδ)
  have hcCert := List.all_eq_true.mp (Bool.and_eq_true_iff.mp centerStartBounds_checked).2
    j (List.mem_finRange j)
  have hbound : (centerStartBudget j : ℝ) ≤
      (RadialImplosion.Numeric.centerTransport.startError j : ℝ) :=
    Rat.cast_le.mpr (of_decide_eq_true hcCert)
  let a₁ := centerStart (p 0) hε j - f (p 0)
  let a₂ := f (p 0) - f (eps0Q : ℝ) - deriv f (eps0Q : ℝ) * (p 0 - (eps0Q : ℝ))
  let a₃ := (deriv f (eps0Q : ℝ) - (d : ℝ)) * (p 0 - (eps0Q : ℝ))
  let a₄ := f (eps0Q : ℝ) - (c : ℝ)
  change |centerStart (p 0) hε j - (c : ℝ) - (d : ℝ) * (p 0 - (eps0Q : ℝ))| ≤ _
  rw [show centerStart (p 0) hε j - (c : ℝ) - (d : ℝ) * (p 0 - (eps0Q : ℝ)) =
    a₁ + a₂ + a₃ + a₄ by dsimp [a₁, a₂, a₃, a₄]; ring]
  calc
    |a₁ + a₂ + a₃ + a₄| ≤ |a₁| + |a₂| + |a₃| + |a₄| :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ ((centerChartScaleQ j * (centerChartTailQ j + deltaQ * (centerChartTailQ j / 0.00099)) : ℚ) : ℝ) +
        (1 / 2 : ℝ) * (deltaQ : ℝ) ^ 2 *
        ((J.ddv.absMax : ℝ) * (2 : ℝ) ^ (-80 : ℤ)) +
        (deltaQ : ℝ) * (J.dval.radiusAbout d : ℝ) + (J.val.radiusAbout c : ℝ) :=
      add_le_add (add_le_add (add_le_add htail hTaylor) hder) hcNom
    _ = (centerStartBudget j : ℝ) := by
      simp only [centerStartBudget, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_div,
        Rat.cast_ofNat, J, d, c]
      have hscale := di_scaled (centerStartPolyJet j).ddv.absMax
      push_cast at hscale
      rw [← hscale]
      norm_num
    _ ≤ _ := hbound

end

end ConstantViscosity

