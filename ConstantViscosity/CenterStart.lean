import ConstantViscosity.CenterBranch
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv

open Complex Filter Finset Metric PowerSeries Set
open scoped ContDiff Topology NNReal

namespace ConstantViscosity

noncomputable section

open RadialImplosion.Center

def centerDisk : Set ℂ := ball (centerEpsilonReference : ℂ) 0.001
def centerClosedDisk : Set ℂ := closedBall (centerEpsilonReference : ℂ) 0.001

def centerFixedPoint (e : ℂ) (he : e ∈ centerClosedDisk) : centerWeightedBall :=
  Classical.choose (exists_centerWeighted_fixedPoint
    (by simpa [centerClosedDisk, mem_closedBall, dist_eq_norm] using he))

theorem centerFixedPoint_isFixedPt (e : ℂ) (he : e ∈ centerClosedDisk) :
    centerWeightedMap (center_parameter_bounds (by simpa [centerClosedDisk, mem_closedBall, dist_eq_norm] using he)).1
      (center_parameter_bounds (by simpa [centerClosedDisk, mem_closedBall, dist_eq_norm] using he)).2.le
      (centerFixedPoint e he) = centerFixedPoint e he :=
  Classical.choose_spec (exists_centerWeighted_fixedPoint
    (by simpa [centerClosedDisk, mem_closedBall, dist_eq_norm] using he))

theorem centerFixedPoint_unique {e : ℂ} (he : e ∈ centerClosedDisk) {S : centerWeightedBall}
    (hS : centerWeightedMap (center_parameter_bounds (by simpa [centerClosedDisk, mem_closedBall, dist_eq_norm] using he)).1
      (center_parameter_bounds (by simpa [centerClosedDisk, mem_closedBall, dist_eq_norm] using he)).2.le S = S) :
    S = centerFixedPoint e he := by
  have hc := centerWeightedMap_contracts
    (center_parameter_bounds (by simpa [centerClosedDisk, mem_closedBall, dist_eq_norm] using he)).1
    (center_parameter_bounds (by simpa [centerClosedDisk, mem_closedBall, dist_eq_norm] using he)).2.le
    S (centerFixedPoint e he)
  rw [hS, centerFixedPoint_isFixedPt e he] at hc
  have h0 : dist S (centerFixedPoint e he) = 0 := by
    linarith [dist_nonneg (x := S) (y := centerFixedPoint e he)]
  exact dist_eq_zero.mp h0

theorem centerFixedPoint_real {ε : ℝ} (hε : (ε : ℂ) ∈ centerClosedDisk) :
    centerSeriesConj (centerFixedPoint (ε : ℂ) hε).1 = (centerFixedPoint (ε : ℂ) hε).1 :=
  centerWeighted_fixedPoint_real (centerFixedPoint_isFixedPt (ε : ℂ) hε)

def centerIterate (e : ℂ) (he : e ∈ centerClosedDisk) : ℕ → centerWeightedBall
  | 0 => ⟨0, by norm_num [centerWeightedBall]⟩
  | n + 1 =>
    let hb := center_parameter_bounds (by simpa [centerClosedDisk, mem_closedBall, dist_eq_norm] using he)
    centerWeightedMap hb.1 hb.2.le (centerIterate e he n)

theorem centerIterate_dist_le (e : ℂ) (he : e ∈ centerClosedDisk) (n : ℕ) :
    ‖(centerIterate e he n).1 - (centerFixedPoint e he).1‖ ≤ 0.21 ^ n * 0.04 := by
  induction n with
  | zero =>
    simp only [centerIterate, zero_sub, norm_neg, pow_zero, one_mul]
    exact (centerFixedPoint e he).2.2
  | succ n ih =>
    let hb := center_parameter_bounds (by simpa [centerClosedDisk, mem_closedBall, dist_eq_norm] using he)
    have hc := centerWeightedMap_contracts hb.1 hb.2.le (centerIterate e he n) (centerFixedPoint e he)
    rw [centerFixedPoint_isFixedPt e he] at hc
    change dist (centerIterate e he (n + 1)) (centerFixedPoint e he) ≤ 0.21 * dist (centerIterate e he n) (centerFixedPoint e he) at hc
    rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm] at hc
    calc
      ‖(centerIterate e he (n + 1)).1 - (centerFixedPoint e he).1‖
          ≤ 0.21 * ‖(centerIterate e he n).1 - (centerFixedPoint e he).1‖ := hc
      _ ≤ 0.21 * (0.21 ^ n * 0.04) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = 0.21 ^ (n + 1) * 0.04 := by ring

theorem centerSeriesCoeff_norm_le (f : CenterSeries) (k : ℕ) :
    ‖coeff k (f : PowerSeries ℂ)‖ ≤ 2 ^ k * ‖f‖ := by
  have hle : centerWeightedTerm (fun n => coeff n (f : PowerSeries ℂ)) k ≤ ‖f‖ := by
    rw [centerSeries_norm f, centerWeightedNorm]
    exact f.2.le_tsum k (fun n _ => by unfold centerWeightedTerm; positivity)
  unfold centerWeightedTerm at hle
  calc
    ‖coeff k (f : PowerSeries ℂ)‖ = (‖coeff k (f : PowerSeries ℂ)‖ * (1 / 2 : ℝ) ^ k) * 2 ^ k := by
      rw [mul_assoc, ← mul_pow]; norm_num
    _ ≤ ‖f‖ * 2 ^ k := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 2 ^ k * ‖f‖ := mul_comm _ _

def centerStartComplex (e : ℂ) (he : e ∈ centerClosedDisk) : Fin 3 → ℂ :=
  let z : ℂ := (1 / 25 : ℂ)
  let A := (centerFixedPoint e he).1
  let W := centerWeightedVelocity A
  let L := centerWeightedLog A
  ![16 * (-(1 / 5 : ℂ) + centerSeriesEval W z),
    -(1 / 5 : ℂ) + centerSeriesEval A z - 2 * centerSeriesEval W z,
    4 * centerSeriesEval L z]

def centerStart (ε : ℝ) (hε : (ε : ℂ) ∈ centerClosedDisk) : Fin 3 → ℝ :=
  fun i => (centerStartComplex (ε : ℂ) hε i).re

def psVel (S : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => if k = 0 then 0 else (2 * (k : ℂ) + 3)⁻¹ * coeff k S

def psInvRec (W : PowerSeries ℂ) : ℕ → ℂ
  | 0 => 5 / 3
  | k + 1 => -(5 / 3) * ∑ j ∈ (Finset.range (k + 1)).attach,
      coeff (k + 1 - j.1) W * psInvRec W j.1
termination_by k => k
decreasing_by
  exact Finset.mem_range.mp j.2

def psInv (W : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (psInvRec W)

def psLog (S : PowerSeries ℂ) : PowerSeries ℂ :=
  -PowerSeries.mk fun k => if k = 0 then 0 else (2 * (k : ℂ))⁻¹ * coeff k (S * psInv (psVel S))

def psExp (a : ℂ) (f : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => ∑ m ∈ Finset.range (k + 1), (m.factorial : ℂ)⁻¹ * a ^ m * coeff k (f ^ m)

def psJ (S : PowerSeries ℂ) : PowerSeries ℂ :=
  let W := psVel S
  C (-4 / 25 : ℂ) - C (6 / 5 : ℂ) * W + C (3 / 5 : ℂ) * S + W * S - C (2 : ℂ) * (W * W)

def psE (e : ℂ) (S : PowerSeries ℂ) : PowerSeries ℂ :=
  C (centerDecay e) - C (centerEta e) * psExp (5 / 3) (psLog S) * psInv (psVel S)

def psRHS (e : ℂ) (S : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.X * C (centerEta e) * (psExp 1 (psLog S) * psJ S) + psE e S * S

def psStep (e : ℂ) (S : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k =>
    if k = 0 then 0 else (2 * ((k - 1 : ℕ) : ℂ) + (centerDecay e + 2))⁻¹ * coeff k (psRHS e S)

def iterPS : ℕ → ℂ → PowerSeries ℂ
  | 0, _ => 0
  | n + 1, e => psStep e (iterPS n e)

private theorem centerDisk_eta_ne_zero {e : ℂ} (he : e ∈ centerClosedDisk) : e ≠ 0 := by
  have h : ‖e - (centerEpsilonReference : ℂ)‖ ≤ 0.001 := by
    simpa [centerClosedDisk, mem_closedBall, dist_eq_norm] using he
  have h1 : ‖(centerEpsilonReference : ℂ)‖ - ‖e‖ ≤ 0.001 := by
    calc
      ‖(centerEpsilonReference : ℂ)‖ - ‖e‖ ≤ ‖(centerEpsilonReference : ℂ) - e‖ := norm_sub_norm_le _ _
      _ = ‖e - (centerEpsilonReference : ℂ)‖ := norm_sub_rev _ _
      _ ≤ 0.001 := h
  have h2 : (0.5 : ℝ) ≤ ‖e‖ := by
    have : ‖(centerEpsilonReference : ℂ)‖ = 0.5387308100335 := by
      norm_num [centerEpsilonReference]
    linarith
  exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h2)

private theorem centerDisk_denom_ne_zero {e : ℂ} (he : e ∈ centerClosedDisk) (k : ℕ) :
    2 * (k : ℂ) + (centerDecay e + 2) ≠ 0 := by
  have hd := (center_parameter_bounds (by simpa [centerClosedDisk, mem_closedBall, dist_eq_norm] using he)).2
  have hre : 0 < (2 * (k : ℂ) + (centerDecay e + 2)).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    linarith [show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity]
  intro h0
  rw [h0, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

private theorem coeff_pow_zero_of_lt {f : PowerSeries ℂ} (hf : coeff 0 f = 0) :
    ∀ {m k : ℕ}, k < m → coeff k (f ^ m) = 0
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, k, hk => by
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    rcases Finset.mem_antidiagonal.mp hij with hsum
    rcases Nat.eq_zero_or_pos ij.2 with h2 | h2
    · rw [h2, hf, mul_zero]
    · have hij1 : ij.1 < m := by omega
      rw [coeff_pow_zero_of_lt hf hij1, zero_mul]

private theorem coeff_exp_eq_sum {a : ℂ} {f : CenterSeries} (hf : coeff 0 (f : PowerSeries ℂ) = 0)
    (k : ℕ) :
    coeff k ((NormedSpace.exp (centerSeriesConstant a * f) : CenterSeries) : PowerSeries ℂ) =
      coeff k (psExp a (f : PowerSeries ℂ)) := by
  have hs := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) (centerSeriesConstant a * f)
  have h1 : coeff k ((NormedSpace.exp (centerSeriesConstant a * f) : CenterSeries) : PowerSeries ℂ) =
      ∑' m : ℕ, (m.factorial : ℂ)⁻¹ * a ^ m * coeff k ((f : PowerSeries ℂ) ^ m) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    change (centerSeriesCoeff k) (∑' m : ℕ, (m.factorial : ℂ)⁻¹ • (centerSeriesConstant a * f) ^ m) = _
    rw [(centerSeriesCoeff k).map_tsum hs.of_norm]
    refine tsum_congr fun m => ?_
    rw [mul_pow, map_smul, centerSeriesCoeff_apply,
      Subring.coe_mul, Subring.coe_pow, Subring.coe_pow,
      show (centerSeriesConstant a : PowerSeries ℂ) = PowerSeries.C a from rfl,
      ← map_pow, PowerSeries.coeff_C_mul, smul_eq_mul, mul_assoc]
  rw [h1, psExp, PowerSeries.coeff_mk]
  rw [tsum_eq_sum]
  intro m hm
  rw [Finset.mem_range, not_lt] at hm
  rw [coeff_pow_zero_of_lt hf (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hm), mul_zero]

private theorem psInv_eq {W : CenterSeries} (hW : ‖W‖ ≤ 0.008) (hW0 : coeff 0 (W : PowerSeries ℂ) = 0) :
    psInv (W : PowerSeries ℂ) = (centerSeriesInverse (3 / 5) W : PowerSeries ℂ) := by
  have hInv := (centerSeriesInverse_bounds centerTransportNorm hW).1
  have hmul := congrArg (fun x : CenterSeries => (x : PowerSeries ℂ)) hInv
  rw [Subring.coe_mul, Subring.coe_add, Subring.coe_one, mul_comm] at hmul
  ext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      have h0 := congrArg (coeff 0) hmul
      simp only [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        PowerSeries.coeff_one, ↓reduceIte, map_add,
        show (centerSeriesConstant (3 / 5) : PowerSeries ℂ) = PowerSeries.C (3 / 5 : ℂ) from rfl,
        PowerSeries.coeff_C, hW0, add_zero] at h0
      have hne : (3 / 5 : ℂ) ≠ 0 := by norm_num
      have hc0 : coeff 0 (centerSeriesInverse (3 / 5) W : PowerSeries ℂ) = 5 / 3 := by
        apply mul_left_cancel₀ hne
        linear_combination h0
      simp [psInv, psInvRec, hc0]
    | succ k =>
      have hk := congrArg (coeff (k + 1)) hmul
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero k))] at hk
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (centerSeriesInverse (3 / 5) W : PowerSeries ℂ) *
          coeff j ((centerSeriesConstant (3 / 5) : PowerSeries ℂ) + (W : PowerSeries ℂ))),
        Finset.sum_range_succ] at hk
      have hsum : (∑ j ∈ Finset.range (k + 1),
          coeff j (centerSeriesInverse (3 / 5) W : PowerSeries ℂ) *
            coeff (k + 1 - j) ((centerSeriesConstant (3 / 5) : PowerSeries ℂ) + (W : PowerSeries ℂ))) =
          ∑ j ∈ (Finset.range (k + 1)).attach,
            coeff (k + 1 - j.1) (W : PowerSeries ℂ) * psInvRec (W : PowerSeries ℂ) j.1 := by
        rw [← Finset.sum_attach (Finset.range (k + 1))]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : j.1 < k + 1 := Finset.mem_range.mp j.2
        have hne : k + 1 - j.1 ≠ 0 := by omega
        rw [← ih j.1 hj, map_add,
          show (centerSeriesConstant (3 / 5) : PowerSeries ℂ) = PowerSeries.C (3 / 5 : ℂ) from rfl,
          PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h => absurd h hne), zero_add, mul_comm]
        simp [psInv]
      rw [hsum] at hk
      simp only [Nat.sub_self, map_add,
        show (centerSeriesConstant (3 / 5) : PowerSeries ℂ) = PowerSeries.C (3 / 5 : ℂ) from rfl,
        PowerSeries.coeff_C, ↓reduceIte, hW0, add_zero] at hk
      have hne : (3 / 5 : ℂ) ≠ 0 := by norm_num
      have hc : coeff (k + 1) (centerSeriesInverse (3 / 5) W : PowerSeries ℂ) =
          psInvRec (W : PowerSeries ℂ) (k + 1) := by
        apply mul_left_cancel₀ hne
        rw [psInvRec]
        linear_combination hk
      simpa [psInv] using hc.symm

private theorem psStep_eq_map (e : ℂ) (he : e ∈ centerClosedDisk) (S : centerWeightedBall) :
    psStep e (S.1 : PowerSeries ℂ) = (centerWeightedMap
      (center_parameter_bounds (by simpa [centerClosedDisk, mem_closedBall, dist_eq_norm] using he)).1
      (center_parameter_bounds (by simpa [centerClosedDisk, mem_closedBall, dist_eq_norm] using he)).2.le S :
        PowerSeries ℂ) := by
    let W := centerWeightedVelocity S.1
    let L := centerWeightedLog S.1
    have hS0 : coeff 0 (S.1 : PowerSeries ℂ) = 0 := S.2.1
    have hW0 : coeff 0 (W : PowerSeries ℂ) = 0 := centerWeightedVelocity_zero S.1
    have hWnorm : ‖W‖ ≤ 0.008 := centerWeightedVelocity_norm S.2.2
    have hW : psVel (S.1 : PowerSeries ℂ) = (W : PowerSeries ℂ) := by
      ext k
      cases k with
      | zero => simp [psVel, W, centerWeightedVelocity_zero]
      | succ k =>
        simp only [psVel, W, centerWeightedVelocity_coeff, PowerSeries.coeff_mk,
          Nat.succ_ne_zero, ite_false, Nat.cast_succ]
        rw [show (2 : ℂ) * ((k : ℂ) + 1) + 3 = 2 * (k : ℂ) + 5 by ring]
    have hInv : psInv (psVel (S.1 : PowerSeries ℂ)) = (centerSeriesInverse (3 / 5) W : PowerSeries ℂ) := by
      rw [hW]
      exact psInv_eq hWnorm hW0
    have hL : psLog (S.1 : PowerSeries ℂ) = (L : PowerSeries ℂ) := by
      ext k
      cases k with
      | zero => simp [psLog, L, centerWeightedLog_zero]
      | succ k =>
        simp only [psLog, map_neg, PowerSeries.coeff_mk, Nat.succ_ne_zero, ite_false,
          L, centerWeightedLog_coeff, Subring.coe_neg, Subring.coe_mul, Nat.cast_succ]
        rw [← hInv, show (2 : ℂ) * ((k : ℂ) + 1) = 2 * (k : ℂ) + 2 by ring, mul_neg]
    have hL0 : coeff 0 (L : PowerSeries ℂ) = 0 := centerWeightedLog_zero S.1
    have hExp1 : psExp 1 (psLog (S.1 : PowerSeries ℂ)) = (centerWeightedExp 1 S.1 : PowerSeries ℂ) := by
      ext k
      rw [hL]
      exact (coeff_exp_eq_sum hL0 k).symm
    have hExpG : psExp (5 / 3) (psLog (S.1 : PowerSeries ℂ)) =
        (centerWeightedExp (5 / 3) S.1 : PowerSeries ℂ) := by
      ext k
      rw [hL]
      exact (coeff_exp_eq_sum hL0 k).symm
    have hJ : psJ (S.1 : PowerSeries ℂ) = (centerWeightedJ S.1 : PowerSeries ℂ) := by
      rw [psJ, hW]
      unfold centerWeightedJ
      dsimp only
      rw [show -(1 / 5 : ℂ) * (1 + -(1 / 5 : ℂ)) = (-4 / 25 : ℂ) by norm_num,
        show (2 : ℂ) * (3 / 5 : ℂ) = (6 / 5 : ℂ) by norm_num, pow_two]
      rfl
    have hE : psE e (S.1 : PowerSeries ℂ) = (centerWeightedE e S.1 : PowerSeries ℂ) := by
      rw [psE, hExpG, hInv]
      change C (centerDecay e) - C (centerEta e) * (centerWeightedExp (5 / 3) S.1 : PowerSeries ℂ) *
        (centerSeriesInverse (3 / 5) W : PowerSeries ℂ) =
        C (centerDecay e) - C (centerEta e) * (centerWeightedExp (5 / 3) S.1 : PowerSeries ℂ) *
          (centerSeriesInverse (3 / 5) W : PowerSeries ℂ)
      rfl
    have hRHS : psRHS e (S.1 : PowerSeries ℂ) = (centerWeightedRHS e S.1 : PowerSeries ℂ) := by
      rw [psRHS, hExp1, hJ, hE]
      rfl
    ext k
    rw [psStep, PowerSeries.coeff_mk, hRHS]
    cases k with
    | zero =>
      change 0 = coeff 0 (centerWeightedMap _ _ S : PowerSeries ℂ)
      exact (centerWeightedMap _ _ S).2.1.symm
    | succ k =>
      have hcb := center_parameter_bounds (by simpa [centerClosedDisk, mem_closedBall, dist_eq_norm] using he)
      have hmc := centerWeightedMap_coeff hcb.1 hcb.2.le S k
      simpa [Nat.succ_sub_one] using hmc.symm

private theorem iterPS_eq_iterate (e : ℂ) (he : e ∈ centerClosedDisk) (n : ℕ) :
    iterPS n e = ((centerIterate e he n).1 : PowerSeries ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterPS, ih]
    exact psStep_eq_map e he _

private theorem diff_mul_ps {f g : ℂ → PowerSeries ℂ}
    (hf : ∀ k, DifferentiableOn ℂ (fun e => coeff k (f e)) centerDisk)
    (hg : ∀ k, DifferentiableOn ℂ (fun e => coeff k (g e)) centerDisk) (k : ℕ) :
    DifferentiableOn ℂ (fun e => coeff k (f e * g e)) centerDisk := by
  have heq : (fun e => coeff k (f e * g e)) =
      fun e => ∑ ij ∈ Finset.antidiagonal k, coeff ij.1 (f e) * coeff ij.2 (g e) := by
    funext e
    exact PowerSeries.coeff_mul k (f e) (g e)
  rw [heq]
  exact DifferentiableOn.fun_sum fun ij _ => (hf ij.1).fun_mul (hg ij.2)

private theorem diff_pow_ps {f : ℂ → PowerSeries ℂ}
    (hf : ∀ k, DifferentiableOn ℂ (fun e => coeff k (f e)) centerDisk) (m k : ℕ) :
    DifferentiableOn ℂ (fun e => coeff k (f e ^ m)) centerDisk := by
  induction m generalizing k with
  | zero =>
    have heq : (fun e : ℂ => coeff k (f e ^ 0)) = fun _ => if k = 0 then 1 else 0 := by
      funext e; simp [PowerSeries.coeff_one]
    rw [heq]
    exact differentiableOn_const _
  | succ m ih =>
    simpa only [pow_succ] using diff_mul_ps ih hf k

private theorem iterPS_differentiableOn (n k : ℕ) :
    DifferentiableOn ℂ (fun e => coeff k (iterPS n e)) centerDisk := by
  induction n generalizing k with
  | zero => simp [iterPS, differentiableOn_const]
  | succ n ih =>
    have hVel : ∀ j, DifferentiableOn ℂ (fun e => coeff j (psVel (iterPS n e))) centerDisk := by
      intro j
      cases j with
      | zero => simp [psVel, differentiableOn_const]
      | succ j =>
        simpa [psVel] using (differentiableOn_const _).fun_mul (ih (j + 1))
    have hInv : ∀ j, DifferentiableOn ℂ (fun e => coeff j (psInv (psVel (iterPS n e)))) centerDisk := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ihj =>
        cases j with
        | zero => simp [psInv, psInvRec, differentiableOn_const]
        | succ j =>
          have heq : (fun e => coeff (j + 1) (psInv (psVel (iterPS n e)))) =
              fun e => -(5 / 3 : ℂ) * ∑ i ∈ (Finset.range (j + 1)).attach,
                coeff (j + 1 - i.1) (psVel (iterPS n e)) *
                  coeff i.1 (psInv (psVel (iterPS n e))) := by
            funext e
            simp [psInv, psInvRec]
          rw [heq]
          exact (differentiableOn_const _).fun_mul (DifferentiableOn.fun_sum fun i _ =>
            (hVel (j + 1 - i.1)).fun_mul (ihj i.1 (Finset.mem_range.mp i.2)))
    have hLog : ∀ j, DifferentiableOn ℂ (fun e => coeff j (psLog (iterPS n e))) centerDisk := by
      intro j
      cases j with
      | zero => simp [psLog, differentiableOn_const]
      | succ j =>
        have hmul := diff_mul_ps ih hInv (j + 1)
        simpa [psLog] using ((differentiableOn_const _).fun_mul hmul).fun_neg
    have hExp : ∀ (a : ℂ) (j : ℕ),
        DifferentiableOn ℂ (fun e => coeff j (psExp a (psLog (iterPS n e)))) centerDisk := by
      intro a j
      have heq : (fun e => coeff j (psExp a (psLog (iterPS n e)))) =
          fun e => ∑ m ∈ Finset.range (j + 1),
            (m.factorial : ℂ)⁻¹ * a ^ m * coeff j (psLog (iterPS n e) ^ m) := by
        funext e
        simp [psExp]
      rw [heq]
      exact DifferentiableOn.fun_sum fun m _ =>
        (differentiableOn_const _).fun_mul (diff_pow_ps hLog m j)
    have hEta : DifferentiableOn ℂ centerEta centerDisk := by
      have heq : centerEta = fun e => (2 * e)⁻¹ := rfl
      rw [heq]
      refine ((differentiableOn_const 2).fun_mul differentiableOn_id).inv ?_
      intro e he
      exact mul_ne_zero two_ne_zero (centerDisk_eta_ne_zero (ball_subset_closedBall he))
    have hDecay : DifferentiableOn ℂ centerDecay centerDisk := by
      have heq : centerDecay = fun e => centerEta e / (3 / 5 : ℂ) := rfl
      rw [heq]
      exact hEta.div_const _
    have hC : ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f centerDisk →
        ∀ j, DifferentiableOn ℂ (fun e => coeff j (PowerSeries.C (f e))) centerDisk := by
      intro f hf j
      cases j with
      | zero => simpa using hf
      | succ j => simp [differentiableOn_const]
    have hJ : ∀ j, DifferentiableOn ℂ (fun e => coeff j (psJ (iterPS n e))) centerDisk := by
      intro j
      dsimp [psJ]
      have hc1 : ∀ m, DifferentiableOn ℂ (fun _ : ℂ => coeff m (C (-4 / 25 : ℂ))) centerDisk :=
        fun m => differentiableOn_const _
      have hc2 := diff_mul_ps (f := fun _ => PowerSeries.C (6 / 5 : ℂ)) (fun m => differentiableOn_const _) hVel
      have hc3 := diff_mul_ps (f := fun _ => PowerSeries.C (3 / 5 : ℂ)) (fun m => differentiableOn_const _) ih
      have hc4 := diff_mul_ps hVel ih
      have hc5 := diff_mul_ps (f := fun _ => PowerSeries.C (2 : ℂ)) (fun m => differentiableOn_const _) (diff_mul_ps hVel hVel)
      simpa using ((((hc1 j).fun_sub (hc2 j)).fun_add (hc3 j)).fun_add (hc4 j)).fun_sub (hc5 j)
    have hE : ∀ j, DifferentiableOn ℂ (fun e => coeff j (psE e (iterPS n e))) centerDisk := by
      intro j
      dsimp [psE]
      have h1 := hC centerDecay hDecay j
      have h2 := diff_mul_ps (diff_mul_ps (hC centerEta hEta) (hExp (5 / 3))) hInv j
      simpa using h1.fun_sub h2
    have hRHS : ∀ j, DifferentiableOn ℂ (fun e => coeff j (psRHS e (iterPS n e))) centerDisk := by
      intro j
      dsimp [psRHS]
      have hX : ∀ m, DifferentiableOn ℂ (fun _ : ℂ => coeff m (PowerSeries.X : PowerSeries ℂ)) centerDisk :=
        fun m => differentiableOn_const _
      have h1 := diff_mul_ps (diff_mul_ps hX (hC centerEta hEta)) (diff_mul_ps (hExp 1) hJ) j
      have h2 := diff_mul_ps hE ih j
      simpa using h1.fun_add h2
    cases k with
    | zero => simp [iterPS, psStep, differentiableOn_const]
    | succ k =>
      have heq : (fun e => coeff (k + 1) (iterPS (n + 1) e)) =
          fun e => (2 * (k : ℂ) + (centerDecay e + 2))⁻¹ * coeff (k + 1) (psRHS e (iterPS n e)) := by
        funext e
        simp [iterPS, psStep]
      rw [heq]
      refine (DifferentiableOn.inv ?_ ?_).fun_mul (hRHS (k + 1))
      · exact (differentiableOn_const _).fun_add (hDecay.fun_add (differentiableOn_const _))
      · intro e he
        exact centerDisk_denom_ne_zero (ball_subset_closedBall he) k

theorem centerCoeff_differentiableOn (k : ℕ) :
    DifferentiableOn ℂ
      (fun e => by classical exact if he : e ∈ centerClosedDisk then coeff k ((centerFixedPoint e he).1 : PowerSeries ℂ) else 0)
      centerDisk := by
  classical
  let F : ℕ → ℂ → ℂ := fun n e => coeff k (iterPS n e)
  let G : ℂ → ℂ := fun e => if he : e ∈ centerClosedDisk then
    coeff k ((centerFixedPoint e he).1 : PowerSeries ℂ) else 0
  have hF : ∀ n, DifferentiableOn ℂ (F n) centerDisk := fun n => iterPS_differentiableOn n k
  have hUnif : TendstoLocallyUniformlyOn F G atTop centerDisk := by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h021 : Tendsto (fun n : ℕ => (2 : ℝ) ^ k * (0.21 ^ n * 0.04)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (0.21 : ℝ) < 1)).mul_const 0.04).const_mul ((2 : ℝ) ^ k)
    filter_upwards [h021.eventually (eventually_lt_nhds hε)] with n hn e he
    have hec := ball_subset_closedBall he
    rw [dist_eq_norm]
    dsimp [G, F]
    split_ifs with h_in
    · rw [iterPS_eq_iterate e h_in n, ← map_sub]
      calc
        ‖coeff k (((centerFixedPoint e h_in).1 - (centerIterate e h_in n).1 : CenterSeries) : PowerSeries ℂ)‖
            ≤ 2 ^ k * ‖(centerFixedPoint e h_in).1 - (centerIterate e h_in n).1‖ :=
          centerSeriesCoeff_norm_le _ k
        _ = 2 ^ k * ‖(centerIterate e h_in n).1 - (centerFixedPoint e h_in).1‖ := by rw [norm_sub_rev]
        _ ≤ 2 ^ k * (0.21 ^ n * 0.04) :=
          mul_le_mul_of_nonneg_left (centerIterate_dist_le e h_in n) (by positivity)
        _ < ε := hn
    · exact absurd hec h_in
  exact hUnif.differentiableOn (Eventually.of_forall hF) isOpen_ball

private theorem centerEval_differentiableOn
    (F : (e : ℂ) → e ∈ centerClosedDisk → CenterSeries)
    (B : ℝ) (hB : ∀ e he, ‖F e he‖ ≤ B)
    (hcoeff : ∀ k, DifferentiableOn ℂ
      (fun e => by classical exact if he : e ∈ centerClosedDisk then coeff k (F e he : PowerSeries ℂ) else 0)
      centerDisk) :
    DifferentiableOn ℂ
      (fun e => by classical exact if he : e ∈ centerClosedDisk then centerSeriesEval (F e he) (1 / 25 : ℂ) else 0)
      centerDisk := by
  classical
  let z : ℂ := (1 / 25 : ℂ)
  have hz : ‖z‖ ≤ 1 / 2 := by norm_num [z]
  have hz_norm : 2 * ‖z‖ = (2 / 25 : ℝ) := by norm_num [z]
  let P : ℕ → ℂ → ℂ := fun N e =>
    ∑ k ∈ Finset.range (N + 1),
      (if he : e ∈ centerClosedDisk then coeff k (F e he : PowerSeries ℂ) else 0) * z ^ k
  let G : ℂ → ℂ := fun e => if he : e ∈ centerClosedDisk then centerSeriesEval (F e he) z else 0
  have hP : ∀ N, DifferentiableOn ℂ (P N) centerDisk := fun N =>
    DifferentiableOn.fun_sum fun k _ => (hcoeff k).mul_const (z ^ k)
  have hUnif : TendstoLocallyUniformlyOn P G atTop centerDisk := by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend : Tendsto (fun N : ℕ => max B 0 * (2 / 25 : ℝ) ^ (N + 1)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 / 25 : ℝ) < 1)).comp
        (tendsto_add_atTop_nat 1)).const_mul (max B 0)
    filter_upwards [htend.eventually (eventually_lt_nhds hε)] with N hN e he
    have hec := ball_subset_closedBall he
    rw [dist_eq_norm]
    dsimp [G, P]
    split_ifs with h_in
    · have hrem := centerSeriesEval_remainder_le (F e h_in) hz N
      rw [hz_norm] at hrem
      calc
        ‖centerSeriesEval (F e h_in) z - ∑ k ∈ Finset.range (N + 1), coeff k (F e h_in : PowerSeries ℂ) * z ^ k‖
            ≤ ‖F e h_in‖ * (2 / 25 : ℝ) ^ (N + 1) := hrem
        _ ≤ max B 0 * (2 / 25 : ℝ) ^ (N + 1) :=
          mul_le_mul_of_nonneg_right ((hB e h_in).trans (le_max_left B 0)) (by positivity)
        _ < ε := hN
    · exact absurd hec h_in
  exact hUnif.differentiableOn (Eventually.of_forall hP) isOpen_ball

theorem centerVelocityCoeff_differentiableOn (k : ℕ) :
    DifferentiableOn ℂ (fun e => by
      classical
      exact if he : e ∈ centerClosedDisk then
        coeff k (centerWeightedVelocity (centerFixedPoint e he).1 : PowerSeries ℂ) else 0)
      centerDisk := by
  classical
  cases k with
  | zero =>
    have heq : (fun e => if he : e ∈ centerClosedDisk then coeff 0 (centerWeightedVelocity (centerFixedPoint e he).1 : PowerSeries ℂ) else (0 : ℂ)) = fun _ => 0 := by
      funext e
      split_ifs with he
      · exact centerWeightedVelocity_zero _
      · rfl
    rw [heq]
    exact differentiableOn_const 0
  | succ k =>
    have heq : (fun e => if he : e ∈ centerClosedDisk then coeff (k + 1) (centerWeightedVelocity (centerFixedPoint e he).1 : PowerSeries ℂ) else (0 : ℂ)) =
        fun e => (2 * (k : ℂ) + 5)⁻¹ * (if he : e ∈ centerClosedDisk then coeff (k + 1) ((centerFixedPoint e he).1 : PowerSeries ℂ) else 0) := by
      funext e
      by_cases he : e ∈ centerClosedDisk
      · simp only [he, ↓reduceDIte, centerWeightedVelocity_coeff]
      · simp only [he, ↓reduceDIte, mul_zero]
    rw [heq]
    exact (differentiableOn_const _).mul (centerCoeff_differentiableOn (k + 1))

theorem centerLogCoeff_differentiableOn (k : ℕ) :
    DifferentiableOn ℂ (fun e => by
      classical
      exact if he : e ∈ centerClosedDisk then
        coeff k (centerWeightedLog (centerFixedPoint e he).1 : PowerSeries ℂ) else 0)
      centerDisk := by
  classical
  have hInv_coeff : ∀ k, DifferentiableOn ℂ
      (fun e => if he : e ∈ centerClosedDisk then coeff k (centerSeriesInverse (3 / 5) (centerWeightedVelocity (centerFixedPoint e he).1) : PowerSeries ℂ) else 0)
      centerDisk := by
    let Wps : ℂ → PowerSeries ℂ := fun e =>
      PowerSeries.mk fun n => if he : e ∈ centerClosedDisk then coeff n (centerWeightedVelocity (centerFixedPoint e he).1 : PowerSeries ℂ) else 0
    have hInvRec : ∀ k, DifferentiableOn ℂ (fun e => psInvRec (Wps e) k) centerDisk := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        cases k with
        | zero => simp only [psInvRec]; exact differentiableOn_const _
        | succ k =>
          simp only [psInvRec]
          refine (differentiableOn_const _).mul (DifferentiableOn.fun_sum fun j _ => ?_)
          have hj : j.1 < k + 1 := Finset.mem_range.mp j.2
          have hW_diff_j : DifferentiableOn ℂ (fun e => coeff (k + 1 - j.1) (Wps e)) centerDisk := by
            simpa [Wps] using centerVelocityCoeff_differentiableOn (k + 1 - j.1)
          exact hW_diff_j.mul (ih j.1 hj)
    intro k
    refine (hInvRec k).congr fun e he => ?_
    have hec : e ∈ centerClosedDisk := ball_subset_closedBall he
    simp only [hec, ↓reduceDIte]
    have hW0 : coeff 0 (centerWeightedVelocity (centerFixedPoint e hec).1 : PowerSeries ℂ) = 0 := centerWeightedVelocity_zero _
    have hWnorm : ‖centerWeightedVelocity (centerFixedPoint e hec).1‖ ≤ 0.008 := centerWeightedVelocity_norm (centerFixedPoint e hec).2.2
    rw [← psInv_eq hWnorm hW0]
    simp only [psInv, PowerSeries.coeff_mk]
    change psInvRec _ k = psInvRec (Wps e) k
    clear hW0 hWnorm
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => simp [psInvRec]
      | succ k =>
        simp only [psInvRec]
        rw [Finset.sum_congr rfl fun j _ => ?_]
        have hj : j.1 < k + 1 := Finset.mem_range.mp j.2
        rw [ih j.1 hj, PowerSeries.coeff_mk]
        simp only [hec, ↓reduceDIte]
  cases k with
  | zero =>
    refine (differentiableOn_const 0).congr fun e he => ?_
    have hec : e ∈ centerClosedDisk := ball_subset_closedBall he
    simp only [hec, ↓reduceDIte, centerWeightedLog_zero]
  | succ k =>
    have hprod : DifferentiableOn ℂ
        (fun e => -(2 * ((k : ℂ) + 1))⁻¹ * ∑ j ∈ Finset.range (k + 2),
          (if he : e ∈ centerClosedDisk then coeff j ((centerFixedPoint e he).1 : PowerSeries ℂ) else 0) *
          (if he : e ∈ centerClosedDisk then coeff (k + 1 - j) (centerSeriesInverse (3 / 5) (centerWeightedVelocity (centerFixedPoint e he).1) : PowerSeries ℂ) else 0))
        centerDisk :=
      (differentiableOn_const _).mul (DifferentiableOn.fun_sum fun j _ => (centerCoeff_differentiableOn j).mul (hInv_coeff (k + 1 - j)))
    refine hprod.congr fun e he => ?_
    have hec : e ∈ centerClosedDisk := ball_subset_closedBall he
    simp only [hec, ↓reduceDIte, centerWeightedLog_coeff]
    rw [NegMemClass.coe_neg, MulMemClass.coe_mul, map_neg, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        coeff i ((centerFixedPoint e hec).1 : PowerSeries ℂ) *
          coeff j (centerSeriesInverse (3 / 5) (centerWeightedVelocity (centerFixedPoint e hec).1) : PowerSeries ℂ))]
    ring

theorem centerStartComplex_differentiableOn (i : Fin 3) :
    DifferentiableOn ℂ
      (fun e => by classical exact if he : e ∈ centerClosedDisk then centerStartComplex e he i else 0)
      centerDisk := by
  classical
  have hA_diff : DifferentiableOn ℂ
      (fun e => if he : e ∈ centerClosedDisk then centerSeriesEval (centerFixedPoint e he).1 (1 / 25 : ℂ) else 0)
      centerDisk :=
    centerEval_differentiableOn (fun e he => (centerFixedPoint e he).1) 0.04
      (fun e he => (centerFixedPoint e he).2.2) centerCoeff_differentiableOn
  have hW_diff : DifferentiableOn ℂ
      (fun e => if he : e ∈ centerClosedDisk then centerSeriesEval (centerWeightedVelocity (centerFixedPoint e he).1) (1 / 25 : ℂ) else 0)
      centerDisk :=
    centerEval_differentiableOn (fun e he => centerWeightedVelocity (centerFixedPoint e he).1) 0.008
      (fun e he => centerWeightedVelocity_norm (centerFixedPoint e he).2.2) centerVelocityCoeff_differentiableOn
  have hL_diff : DifferentiableOn ℂ
      (fun e => if he : e ∈ centerClosedDisk then centerSeriesEval (centerWeightedLog (centerFixedPoint e he).1) (1 / 25 : ℂ) else 0)
      centerDisk :=
    centerEval_differentiableOn (fun e he => centerWeightedLog (centerFixedPoint e he).1) 0.034
      (fun e he => centerWeightedLog_norm (centerFixedPoint e he).2.2) centerLogCoeff_differentiableOn
  fin_cases i
  · refine ((differentiableOn_const (16 : ℂ)).mul ((differentiableOn_const (-(1 / 5 : ℂ))).add hW_diff)).congr fun e he => ?_
    have hec : e ∈ centerClosedDisk := ball_subset_closedBall he
    simp only [centerStartComplex, hec, ↓reduceDIte, Pi.mul_apply, Pi.add_apply]; rfl
  · refine (((differentiableOn_const (-(1 / 5 : ℂ))).add hA_diff).sub ((differentiableOn_const (2 : ℂ)).mul hW_diff)).congr fun e he => ?_
    have hec : e ∈ centerClosedDisk := ball_subset_closedBall he
    simp only [centerStartComplex, hec, ↓reduceDIte, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]; rfl
  · refine ((differentiableOn_const (4 : ℂ)).mul hL_diff).congr fun e he => ?_
    have hec : e ∈ centerClosedDisk := ball_subset_closedBall he
    simp only [centerStartComplex, hec, ↓reduceDIte, Pi.mul_apply]; rfl

theorem centerStart_continuousOn :
    ContinuousOn
      (fun ε : ℝ => by classical exact if hε : (ε : ℂ) ∈ centerClosedDisk then centerStart ε hε else 0)
      {ε : ℝ | (ε : ℂ) ∈ centerDisk} := by
  classical
  have hpi : ContinuousOn
      (fun ε : ℝ => fun i : Fin 3 =>
        ((if hε : (ε : ℂ) ∈ centerClosedDisk then centerStartComplex (ε : ℂ) hε i else 0).re))
      {ε : ℝ | (ε : ℂ) ∈ centerDisk} := by
    refine continuousOn_pi.mpr fun i => ?_
    have hd := (centerStartComplex_differentiableOn i).continuousOn
    exact Complex.continuous_re.comp_continuousOn
      (hd.comp Complex.continuous_ofReal.continuousOn fun ε hε => hε)
  refine hpi.congr fun ε hε => ?_
  have hec : (ε : ℂ) ∈ centerClosedDisk := ball_subset_closedBall hε
  simp only [hec, ↓reduceDIte]
  funext i
  simp only [centerStart]

/-- Degree-20 truncation of the exact analytic center series at ξ = 1/5. -/
def centerExactTruncation (F : CenterSeries) : ℂ :=
  ∑ k ∈ Finset.range 21, coeff k (F : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k

private def centerExactSeriesRemainder (F : (e : ℂ) → e ∈ centerClosedDisk → CenterSeries)
    (e : ℂ) : ℂ := by
  classical
  exact if he : e ∈ centerClosedDisk then
    centerSeriesEval (F e he) (1 / 25 : ℂ) - centerExactTruncation (F e he) else 0

private theorem centerExactSeriesRemainder_bounds
    (F : (e : ℂ) → e ∈ centerClosedDisk → CenterSeries)
    (M : ℝ) (hM : ∀ e he, ‖F e he‖ ≤ M)
    (hcoeff : ∀ k, DifferentiableOn ℂ
      (fun e => by classical exact if he : e ∈ centerClosedDisk then coeff k (F e he : PowerSeries ℂ) else 0)
      centerDisk) :
    DifferentiableOn ℂ (centerExactSeriesRemainder F) centerDisk ∧
      ∀ e ∈ centerDisk, ‖centerExactSeriesRemainder F e‖ ≤ M * (2 / 25 : ℝ) ^ 21 := by
  classical
  let P (e : ℂ) : ℂ := ∑ k ∈ Finset.range 21,
    (if he : e ∈ centerClosedDisk then coeff k (F e he : PowerSeries ℂ) else 0) *
      (1 / 25 : ℂ) ^ k
  have hp : DifferentiableOn ℂ P centerDisk :=
    DifferentiableOn.fun_sum fun k _ => (hcoeff k).mul_const _
  refine ⟨((centerEval_differentiableOn F M hM hcoeff).sub hp).congr ?_, fun e he => ?_⟩
  · intro e he
    have hc : e ∈ centerClosedDisk := ball_subset_closedBall he
    simp only [centerExactSeriesRemainder, hc, ↓reduceDIte, P, centerExactTruncation, Pi.sub_apply]
  · have hc : e ∈ centerClosedDisk := ball_subset_closedBall he
    simp only [centerExactSeriesRemainder, hc, ↓reduceDIte, centerExactTruncation]
    have hz : ‖(1 / 25 : ℂ)‖ ≤ 1 / 2 := by norm_num
    have h := centerSeriesEval_remainder_le (F e hc) hz 20
    rw [show 2 * ‖(1 / 25 : ℂ)‖ = (2 / 25 : ℝ) by norm_num] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hM e hc) (by positivity))

/-- The errors of the exact truncations of the unscaled coordinates `q, W, ℓ`.
Constant terms cancel between the exact values and their truncations. -/
def centerChartRemainder (e : ℂ) : Fin 3 → ℂ :=
  let S := centerExactSeriesRemainder fun e he => (centerFixedPoint e he).1
  let v := centerExactSeriesRemainder fun e he => centerWeightedVelocity (centerFixedPoint e he).1
  let l := centerExactSeriesRemainder fun e he => centerWeightedLog (centerFixedPoint e he).1
  ![v e, S e - 2 * v e, l e]

def centerChartRemainderFactor : Fin 3 → ℝ := ![0.008, 0.056, 0.034]

theorem centerChartRemainder_bounds (j : Fin 3) :
    DifferentiableOn ℂ (fun e => centerChartRemainder e j) centerDisk ∧
      ∀ e ∈ centerDisk, ‖centerChartRemainder e j‖ ≤ centerChartRemainderFactor j * (2 / 25 : ℝ) ^ 21 := by
  have hS := centerExactSeriesRemainder_bounds (fun e he => (centerFixedPoint e he).1) 0.04
    (fun e he => (centerFixedPoint e he).2.2) centerCoeff_differentiableOn
  have hv := centerExactSeriesRemainder_bounds
    (fun e he => centerWeightedVelocity (centerFixedPoint e he).1) 0.008
    (fun e he => centerWeightedVelocity_norm (centerFixedPoint e he).2.2)
    centerVelocityCoeff_differentiableOn
  have hl := centerExactSeriesRemainder_bounds
    (fun e he => centerWeightedLog (centerFixedPoint e he).1) 0.034
    (fun e he => centerWeightedLog_norm (centerFixedPoint e he).2.2)
    centerLogCoeff_differentiableOn
  fin_cases j
  · exact hv
  · refine ⟨hS.1.sub (hv.1.const_mul 2), fun e he => ?_⟩
    change ‖centerExactSeriesRemainder (fun e he => (centerFixedPoint e he).1) e -
      2 * centerExactSeriesRemainder (fun e he => centerWeightedVelocity (centerFixedPoint e he).1) e‖ ≤
      0.056 * (2 / 25 : ℝ) ^ 21
    apply (norm_sub_le _ _).trans
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith [hS.2 e he, hv.2 e he]
  · exact hl

/-- The complex Cauchy bound in Lemma 2, restricted to first derivatives
with respect to the real shooting parameter. -/
theorem centerChartRemainder_value_and_derivative {ε : ℝ}
    (hε : |ε - centerEpsilonReference| ≤ 1e-8) (j : Fin 3) :
    let F (e : ℝ) := (centerChartRemainder (e : ℂ) j).re
    let M := centerChartRemainderFactor j * (2 / 25 : ℝ) ^ 21
    |F ε| ≤ M ∧ DifferentiableAt ℝ F ε ∧ |deriv F ε| ≤ M / 0.00099 := by
  let G (e : ℂ) := centerChartRemainder e j
  let M := centerChartRemainderFactor j * (2 / 25 : ℝ) ^ 21
  have hmem : closedBall (ε : ℂ) 0.00099 ⊆ centerDisk := by
    intro e he
    change dist e (centerEpsilonReference : ℂ) < 0.001
    have hd : dist (ε : ℂ) (centerEpsilonReference : ℂ) ≤ 1e-8 := by
      rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq]
      exact hε
    linarith [dist_triangle e (ε : ℂ) (centerEpsilonReference : ℂ), mem_closedBall.mp he]
  have h0 := hmem (mem_closedBall_self (by norm_num))
  obtain ⟨hG, hnorm⟩ := centerChartRemainder_bounds j
  have hD := hG.differentiableAt (isOpen_ball.mem_nhds h0)
  have hreal := hD.hasDerivAt.real_of_complex
  have hC : ‖Complex.cderiv 0.00099 G (ε : ℂ)‖ ≤ M / 0.00099 :=
    Complex.norm_cderiv_le (by norm_num) (fun e he => hnorm e (hmem (sphere_subset_closedBall he)))
  rw [Complex.cderiv_eq_deriv isOpen_ball hG (by norm_num) hmem] at hC
  exact ⟨(Complex.abs_re_le_norm _).trans (hnorm _ h0), hreal.differentiableAt,
    hreal.deriv ▸ (Complex.abs_re_le_norm _).trans hC⟩

def centerStartPolyComplex (n : ℕ) (e : ℂ) : Fin 3 → ℂ :=
  let z : ℂ := (1 / 25 : ℂ)
  let S := iterPS n e
  let W := psVel S
  let L := psLog S
  ![16 * (-(1 / 5 : ℂ) + ∑ k ∈ Finset.range 21, coeff k W * z ^ k),
    -(1 / 5 : ℂ) + ∑ k ∈ Finset.range 21, coeff k S * z ^ k -
      2 * ∑ k ∈ Finset.range 21, coeff k W * z ^ k,
    4 * ∑ k ∈ Finset.range 21, coeff k L * z ^ k]

def centerStartPolyReal (n : ℕ) (ε : ℝ) : Fin 3 → ℝ :=
  fun i => (centerStartPolyComplex n (ε : ℂ) i).re

private def AgreeThrough (n : ℕ) (f g : PowerSeries ℂ) : Prop :=
  ∀ k ≤ n, coeff k f = coeff k g

private theorem AgreeThrough.refl (n : ℕ) (f : PowerSeries ℂ) : AgreeThrough n f f :=
  fun _ _ => rfl

private theorem AgreeThrough.add {n : ℕ} {a b c d : PowerSeries ℂ}
    (h : AgreeThrough n a b) (h' : AgreeThrough n c d) : AgreeThrough n (a + c) (b + d) := by
  intro k hk
  simp only [map_add, h k hk, h' k hk]

private theorem AgreeThrough.sub {n : ℕ} {a b c d : PowerSeries ℂ}
    (h : AgreeThrough n a b) (h' : AgreeThrough n c d) : AgreeThrough n (a - c) (b - d) := by
  intro k hk
  simp only [map_sub, h k hk, h' k hk]

private theorem AgreeThrough.mul {n : ℕ} {a b c d : PowerSeries ℂ}
    (h : AgreeThrough n a b) (h' : AgreeThrough n c d) : AgreeThrough n (a * c) (b * d) := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hi := Finset.mem_antidiagonal.mp hij
  rw [h _ (by omega), h' _ (by omega)]

private theorem AgreeThrough.pow {n : ℕ} {a b : PowerSeries ℂ} (h : AgreeThrough n a b) (m : ℕ) :
    AgreeThrough n (a ^ m) (b ^ m) := by
  induction m with
  | zero => intro k _; simp
  | succ m hm => simpa only [pow_succ] using hm.mul h

private theorem psVel_agreement {n : ℕ} {S T : PowerSeries ℂ} (h : AgreeThrough n S T) :
    AgreeThrough n (psVel S) (psVel T) := by
  intro k hk
  simp only [psVel, PowerSeries.coeff_mk, h k hk]

private theorem psInv_agreement {n : ℕ} {S T : PowerSeries ℂ} (h : AgreeThrough n S T) :
    AgreeThrough n (psInv S) (psInv T) := by
  have hr (k : ℕ) (hk : k ≤ n) : psInvRec S k = psInvRec T k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => simp [psInvRec]
      | succ k =>
        rw [psInvRec, psInvRec]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        have hj := Finset.mem_range.mp j.2
        rw [ih _ hj (by omega), h _ (by omega)]
  intro k hk
  simpa only [psInv, PowerSeries.coeff_mk] using hr k hk

private theorem psLog_agreement {n : ℕ} {S T : PowerSeries ℂ} (h : AgreeThrough n S T) :
    AgreeThrough n (psLog S) (psLog T) := by
  intro k hk
  simp only [psLog, map_neg, PowerSeries.coeff_mk, (h.mul (psInv_agreement (psVel_agreement h))) k hk]

private theorem psExp_agreement {n : ℕ} {S T : PowerSeries ℂ} (h : AgreeThrough n S T) (a : ℂ) :
    AgreeThrough n (psExp a S) (psExp a T) := by
  intro k hk
  simp only [psExp, PowerSeries.coeff_mk, fun m => h.pow m k hk]

private theorem psE_zero (e : ℂ) (S : PowerSeries ℂ) : coeff 0 (psE e S) = 0 := by
  simp [psE, psExp, psLog, psInv, psInvRec, centerDecay,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  ring

private theorem psStep_agreement {n : ℕ} {S T : PowerSeries ℂ} (e : ℂ)
    (hS : coeff 0 S = 0) (hT : coeff 0 T = 0) (h : AgreeThrough n S T) :
    AgreeThrough (n + 1) (psStep e S) (psStep e T) := by
  let W := psVel_agreement h
  let L := psLog_agreement h
  have hJ : AgreeThrough n (psJ S) (psJ T) := by
    unfold psJ
    exact ((((AgreeThrough.refl n (C (-4 / 25))).sub
      ((AgreeThrough.refl n (C (6 / 5))).mul W)).add
      ((AgreeThrough.refl n (C (3 / 5))).mul h)).add (W.mul h)).sub
      ((AgreeThrough.refl n (C 2)).mul (W.mul W))
  have hE : AgreeThrough n (psE e S) (psE e T) := by
    unfold psE
    exact (AgreeThrough.refl n (C (centerDecay e))).sub
      (((AgreeThrough.refl n (C (centerEta e))).mul (psExp_agreement L (5 / 3))).mul (psInv_agreement W))
  have hprod : AgreeThrough (n + 1) (psE e S * S) (psE e T * T) := by
    intro k hk
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    have hr := Finset.mem_antidiagonal.mp hij
    by_cases hi : ij.1 ≤ n
    · by_cases hj : ij.2 ≤ n
      · rw [hE _ hi, h _ hj]
      · rw [show ij.1 = 0 by omega, psE_zero, psE_zero, zero_mul, zero_mul]
    · rw [show ij.2 = 0 by omega, hS, hT, mul_zero, mul_zero]
  intro k hk
  cases k with
  | zero => simp [psStep]
  | succ k =>
    have hfirst : coeff k (C (centerEta e) * (psExp 1 (psLog S) * psJ S)) =
        coeff k (C (centerEta e) * (psExp 1 (psLog T) * psJ T)) :=
      ((AgreeThrough.refl n (C (centerEta e))).mul ((psExp_agreement L 1).mul hJ)) k (by omega)
    have hRHS : coeff (k + 1) (psRHS e S) = coeff (k + 1) (psRHS e T) := by
      simp only [psRHS, mul_assoc PowerSeries.X, map_add, PowerSeries.coeff_succ_X_mul, hfirst, hprod _ hk]
    simp only [psStep, PowerSeries.coeff_mk, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, hRHS]

private theorem iterPS_exact (e : ℂ) (he : e ∈ centerClosedDisk) (n : ℕ) :
    AgreeThrough n (iterPS n e) ((centerFixedPoint e he).1 : PowerSeries ℂ) := by
  let S := centerFixedPoint e he
  have hfix : psStep e (S.1 : PowerSeries ℂ) = (S.1 : PowerSeries ℂ) := by
    rw [psStep_eq_map e he S, centerFixedPoint_isFixedPt]
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simpa [iterPS] using S.2.1.symm
  | succ n ih =>
    have h0 : coeff 0 (iterPS n e) = 0 := by rw [ih 0 (Nat.zero_le n)]; exact S.2.1
    rw [iterPS, ← hfix]
    exact psStep_agreement e h0 S.2.1 ih

/-- The first twenty updates determine the exact coefficients through degree twenty. -/
theorem centerStart_sub_exactPoly {e : ℂ} (he : e ∈ centerClosedDisk) (j : Fin 3) :
    centerStartComplex e he j - centerStartPolyComplex 20 e j =
      ![(16 : ℂ), 1, 4] j * centerChartRemainder e j := by
  let S := (centerFixedPoint e he).1
  let W := centerWeightedVelocity S
  let L := centerWeightedLog S
  let z : ℂ := 1 / 25
  have hS := iterPS_exact e he 20
  have hW : psVel (S : PowerSeries ℂ) = (W : PowerSeries ℂ) := by
    ext k
    cases k with
    | zero => simp [psVel, W, centerWeightedVelocity_zero]
    | succ k =>
      simp only [psVel, W, centerWeightedVelocity_coeff, PowerSeries.coeff_mk,
        Nat.succ_ne_zero, ite_false, Nat.cast_succ]
      rw [show (2 : ℂ) * ((k : ℂ) + 1) + 3 = 2 * (k : ℂ) + 5 by ring]
  have hL : psLog (S : PowerSeries ℂ) = (L : PowerSeries ℂ) := by
    have hInv := psInv_eq (centerWeightedVelocity_norm (centerFixedPoint e he).2.2)
      (centerWeightedVelocity_zero S)
    ext k
    cases k with
    | zero => simp [psLog, L, centerWeightedLog_zero]
    | succ k =>
      simp only [psLog, map_neg, PowerSeries.coeff_mk, Nat.succ_ne_zero, ite_false,
        L, centerWeightedLog_coeff, Subring.coe_neg, Subring.coe_mul, Nat.cast_succ]
      rw [hW, hInv, show (2 : ℂ) * ((k : ℂ) + 1) = 2 * (k : ℂ) + 2 by ring, mul_neg]
  have hs : (∑ k ∈ Finset.range 21, coeff k (iterPS 20 e) * z ^ k) = centerExactTruncation S := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hS _ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  have hw : (∑ k ∈ Finset.range 21, coeff k (psVel (iterPS 20 e)) * z ^ k) = centerExactTruncation W := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [psVel_agreement hS _ (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), hW]
  have hl : (∑ k ∈ Finset.range 21, coeff k (psLog (iterPS 20 e)) * z ^ k) = centerExactTruncation L := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [psLog_agreement hS _ (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), hL]
  unfold centerStartPolyComplex
  change centerStartComplex e he j - ![16 * (-(1 / 5 : ℂ) + _), -(1 / 5 : ℂ) + _ - 2 * _, 4 * _] j = _
  rw [← show z = (1 / 25 : ℂ) from rfl, hs, hw, hl]
  fin_cases j <;> simp [centerStartComplex, centerChartRemainder, centerExactSeriesRemainder, he, S, W, L] <;> ring

private theorem centerSeriesEval_sub_trunc_le (F G : CenterSeries) :
    ‖centerSeriesEval F (1 / 25 : ℂ) - ∑ k ∈ Finset.range 21, coeff k (G : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k‖ ≤
      ‖F‖ * (2 / 25 : ℝ) ^ 21 + (25 / 23 : ℝ) * ‖F - G‖ := by
  have hz : ‖(1 / 25 : ℂ)‖ ≤ 1 / 2 := by norm_num
  have h1 := centerSeriesEval_remainder_le F hz 20
  rw [show 2 * ‖(1 / 25 : ℂ)‖ = (2 / 25 : ℝ) by norm_num] at h1
  have h2 : ‖∑ k ∈ Finset.range 21, coeff k (F : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k -
      ∑ k ∈ Finset.range 21, coeff k (G : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k‖ ≤
      (25 / 23 : ℝ) * ‖F - G‖ := by
    rw [← Finset.sum_sub_distrib]
    calc
      ‖∑ k ∈ Finset.range 21,
          (coeff k (F : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k -
            coeff k (G : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k)‖
          ≤ ∑ k ∈ Finset.range 21,
              ‖coeff k (F : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k -
                coeff k (G : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range 21, (2 / 25 : ℝ) ^ k * ‖F - G‖ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← sub_mul, norm_mul, ← map_sub]
          have hc := centerSeriesCoeff_norm_le (F - G) k
          have hp : ‖(1 / 25 : ℂ) ^ k‖ = (1 / 25 : ℝ) ^ k := by norm_num
          rw [hp]
          calc
            ‖coeff k ((F - G : CenterSeries) : PowerSeries ℂ)‖ * (1 / 25 : ℝ) ^ k
                ≤ (2 ^ k * ‖F - G‖) * (1 / 25 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right hc (by positivity)
            _ = (2 / 25 : ℝ) ^ k * ‖F - G‖ := by rw [mul_right_comm, ← mul_pow]; norm_num
      _ = (∑ k ∈ Finset.range 21, (2 / 25 : ℝ) ^ k) * ‖F - G‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ (25 / 23 : ℝ) * ‖F - G‖ :=
          mul_le_mul_of_nonneg_right (by norm_num [Finset.sum_range_succ]) (norm_nonneg _)
  calc
    ‖centerSeriesEval F (1 / 25 : ℂ) - ∑ k ∈ Finset.range 21, coeff k (G : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k‖
        = ‖(centerSeriesEval F (1 / 25 : ℂ) - ∑ k ∈ Finset.range 21, coeff k (F : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k) +
            (∑ k ∈ Finset.range 21, coeff k (F : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k -
              ∑ k ∈ Finset.range 21, coeff k (G : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k)‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)

theorem centerStart_sub_poly_le {ε : ℝ} (hε : (ε : ℂ) ∈ centerClosedDisk) (i : Fin 3) :
    |centerStart ε hε i - centerStartPolyReal 30 ε i| ≤ 1e-21 := by
  let e : ℂ := (ε : ℂ)
  let A := (centerFixedPoint e hε).1
  let A30 := (centerIterate e hε 30).1
  let W := centerWeightedVelocity A
  let W30 := centerWeightedVelocity A30
  let L := centerWeightedLog A
  let L30 := centerWeightedLog A30
  have hA30 : ‖A - A30‖ ≤ 0.21 ^ 30 * 0.04 := by
    rw [norm_sub_rev]
    exact centerIterate_dist_le e hε 30
  have hW30 : ‖W - W30‖ ≤ (1 / 5 : ℝ) * (0.21 ^ 30 * 0.04) :=
    (centerWeightedVelocity_sub A A30).trans (mul_le_mul_of_nonneg_left hA30 (by norm_num))
  have hL30 : ‖L - L30‖ ≤ 0.862 * (0.21 ^ 30 * 0.04) :=
    (centerWeightedLog_sub (centerFixedPoint e hε).2.2 (centerIterate e hε 30).2.2).trans
      (mul_le_mul_of_nonneg_left hA30 (by norm_num))
  have hiter : iterPS 30 e = (A30 : PowerSeries ℂ) := iterPS_eq_iterate e hε 30
  have hW_eq : psVel (iterPS 30 e) = (W30 : PowerSeries ℂ) := by
    rw [hiter]
    ext k
    cases k with
    | zero => simp [psVel, W30, centerWeightedVelocity_zero]
    | succ k =>
      simp only [psVel, W30, centerWeightedVelocity_coeff, PowerSeries.coeff_mk,
        Nat.succ_ne_zero, ite_false, Nat.cast_succ]
      rw [show (2 : ℂ) * ((k : ℂ) + 1) + 3 = 2 * (k : ℂ) + 5 by ring]
  have hL_eq : psLog (iterPS 30 e) = (L30 : PowerSeries ℂ) := by
    rw [hiter]
    have hW0 : coeff 0 (W30 : PowerSeries ℂ) = 0 := centerWeightedVelocity_zero _
    have hWnorm : ‖W30‖ ≤ 0.008 := centerWeightedVelocity_norm (centerIterate e hε 30).2.2
    have hInv : psInv (psVel (A30 : PowerSeries ℂ)) = (centerSeriesInverse (3 / 5) W30 : PowerSeries ℂ) := by
      rw [← hiter, hW_eq]
      exact psInv_eq hWnorm hW0
    ext k
    cases k with
    | zero => simp [psLog, L30, centerWeightedLog_zero]
    | succ k =>
      simp only [psLog, map_neg, PowerSeries.coeff_mk, Nat.succ_ne_zero, ite_false,
        L30, centerWeightedLog_coeff, NegMemClass.coe_neg, Nat.cast_succ]
      rw [hInv, MulMemClass.coe_mul,
        show (2 : ℂ) * ((k : ℂ) + 1) = 2 * (k : ℂ) + 2 by ring, mul_neg]
  have hre : |centerStart ε hε i - centerStartPolyReal 30 ε i| ≤
      ‖centerStartComplex e hε i - centerStartPolyComplex 30 e i‖ := by
    rw [centerStart, centerStartPolyReal, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  refine hre.trans ?_
  have hEA := centerSeriesEval_sub_trunc_le A A30
  have hEW := centerSeriesEval_sub_trunc_le W W30
  have hEL := centerSeriesEval_sub_trunc_le L L30
  have hAn : ‖A‖ ≤ 0.04 := (centerFixedPoint e hε).2.2
  have hWn : ‖W‖ ≤ 0.008 := centerWeightedVelocity_norm hAn
  have hLn : ‖L‖ ≤ 0.034 := centerWeightedLog_norm hAn
  fin_cases i
  · change ‖16 * (-(1 / 5 : ℂ) + centerSeriesEval W (1 / 25 : ℂ)) -
        16 * (-(1 / 5 : ℂ) + ∑ k ∈ Finset.range 21, coeff k (psVel (iterPS 30 e)) * (1 / 25 : ℂ) ^ k)‖ ≤ 1e-21
    rw [hW_eq, ← mul_sub, show (-(1 / 5 : ℂ) + centerSeriesEval W (1 / 25 : ℂ)) -
        (-(1 / 5 : ℂ) + ∑ k ∈ Finset.range 21, coeff k (W30 : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k) =
        centerSeriesEval W (1 / 25 : ℂ) - ∑ k ∈ Finset.range 21, coeff k (W30 : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k by ring,
      norm_mul, show ‖(16 : ℂ)‖ = 16 by norm_num]
    calc
      16 * ‖centerSeriesEval W (1 / 25 : ℂ) - ∑ k ∈ Finset.range 21, coeff k (W30 : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k‖
          ≤ 16 * (‖W‖ * (2 / 25 : ℝ) ^ 21 + (25 / 23 : ℝ) * ‖W - W30‖) := mul_le_mul_of_nonneg_left hEW (by norm_num)
      _ ≤ 16 * (0.008 * (2 / 25 : ℝ) ^ 21 + (25 / 23 : ℝ) * ((1 / 5 : ℝ) * (0.21 ^ 30 * 0.04))) := by
          gcongr
      _ ≤ 1e-21 := by norm_num
  · change ‖(-(1 / 5 : ℂ) + centerSeriesEval A (1 / 25 : ℂ) - 2 * centerSeriesEval W (1 / 25 : ℂ)) -
        (-(1 / 5 : ℂ) + ∑ k ∈ Finset.range 21, coeff k (iterPS 30 e) * (1 / 25 : ℂ) ^ k -
          2 * ∑ k ∈ Finset.range 21, coeff k (psVel (iterPS 30 e)) * (1 / 25 : ℂ) ^ k)‖ ≤ 1e-21
    rw [hW_eq, hiter]
    calc
      ‖(-(1 / 5 : ℂ) + centerSeriesEval A (1 / 25 : ℂ) - 2 * centerSeriesEval W (1 / 25 : ℂ)) -
          (-(1 / 5 : ℂ) + ∑ k ∈ Finset.range 21, coeff k (A30 : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k -
            2 * ∑ k ∈ Finset.range 21, coeff k (W30 : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k)‖
          = ‖(centerSeriesEval A (1 / 25 : ℂ) - ∑ k ∈ Finset.range 21, coeff k (A30 : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k) -
              2 * (centerSeriesEval W (1 / 25 : ℂ) - ∑ k ∈ Finset.range 21, coeff k (W30 : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k)‖ := by ring_nf
      _ ≤ ‖centerSeriesEval A (1 / 25 : ℂ) - ∑ k ∈ Finset.range 21, coeff k (A30 : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k‖ +
            2 * ‖centerSeriesEval W (1 / 25 : ℂ) - ∑ k ∈ Finset.range 21, coeff k (W30 : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k‖ := by
          have h2 : ‖2 * (centerSeriesEval W (1 / 25 : ℂ) - ∑ k ∈ Finset.range 21, coeff k (W30 : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k)‖ =
              2 * ‖centerSeriesEval W (1 / 25 : ℂ) - ∑ k ∈ Finset.range 21, coeff k (W30 : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k‖ := by
            rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
          linarith [norm_sub_le
            (centerSeriesEval A (1 / 25 : ℂ) - ∑ k ∈ Finset.range 21, coeff k (A30 : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k)
            (2 * (centerSeriesEval W (1 / 25 : ℂ) - ∑ k ∈ Finset.range 21, coeff k (W30 : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k))]
      _ ≤ (‖A‖ * (2 / 25 : ℝ) ^ 21 + (25 / 23 : ℝ) * ‖A - A30‖) +
            2 * (‖W‖ * (2 / 25 : ℝ) ^ 21 + (25 / 23 : ℝ) * ‖W - W30‖) := add_le_add hEA (mul_le_mul_of_nonneg_left hEW (by norm_num))
      _ ≤ (0.04 * (2 / 25 : ℝ) ^ 21 + (25 / 23 : ℝ) * (0.21 ^ 30 * 0.04)) +
            2 * (0.008 * (2 / 25 : ℝ) ^ 21 + (25 / 23 : ℝ) * ((1 / 5 : ℝ) * (0.21 ^ 30 * 0.04))) := by
          gcongr
      _ ≤ 1e-21 := by norm_num
  · change ‖4 * centerSeriesEval L (1 / 25 : ℂ) -
        4 * ∑ k ∈ Finset.range 21, coeff k (psLog (iterPS 30 e)) * (1 / 25 : ℂ) ^ k‖ ≤ 1e-21
    rw [hL_eq, ← mul_sub, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    calc
      4 * ‖centerSeriesEval L (1 / 25 : ℂ) - ∑ k ∈ Finset.range 21, coeff k (L30 : PowerSeries ℂ) * (1 / 25 : ℂ) ^ k‖
          ≤ 4 * (‖L‖ * (2 / 25 : ℝ) ^ 21 + (25 / 23 : ℝ) * ‖L - L30‖) := mul_le_mul_of_nonneg_left hEL (by norm_num)
      _ ≤ 4 * (0.034 * (2 / 25 : ℝ) ^ 21 + (25 / 23 : ℝ) * (0.862 * (0.21 ^ 30 * 0.04))) := by
          gcongr
      _ ≤ 1e-21 := by norm_num

end

end ConstantViscosity
