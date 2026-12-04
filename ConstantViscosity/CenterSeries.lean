import RadialImplosion.CenterWeightedOperations
import ConstantViscosity.Constants
import Mathlib.Topology.MetricSpace.Contracting

open Metric PowerSeries Set
open scoped NNReal

namespace RadialImplosion.Center

noncomputable section

theorem centerTransportNorm : (0.597 : ℝ) ≤ ‖(3 / 5 : ℂ)‖ := by norm_num [norm_div]

private theorem transportNorm : (0.597 : ℝ) ≤ ‖(3 / 5 : ℂ)‖ := centerTransportNorm

private theorem norm_mul_bound {x y : CenterSeries} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x * y‖ ≤ a * b :=
  (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg x).trans hx))

private theorem norm_product_sub_bound (x y X Y : CenterSeries) :
    ‖x * y - X * Y‖ ≤ ‖x‖ * ‖y - Y‖ + ‖x - X‖ * ‖Y‖ := by
  rw [show x * y - X * Y = x * (y - Y) + (x - X) * Y by ring]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

private def velocityMultiplier (n : ℕ) : ℂ := if n = 0 then 0 else (2 * (n : ℂ) + 3)⁻¹
private def logMultiplier (n : ℕ) : ℂ := if n = 0 then 0 else (2 * (n : ℂ))⁻¹

private theorem velocityMultiplier_le (n : ℕ) : ‖velocityMultiplier n‖ ≤ 1 / 5 := by
  cases n with
  | zero => norm_num [velocityMultiplier]
  | succ n =>
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hd : (5 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) + 3 := by push_cast; linarith
    have he : ‖(2 : ℂ) * (↑(n + 1 : ℕ) : ℂ) + 3‖ = 2 * (↑(n + 1 : ℕ) : ℝ) + 3 := by
      rw [show (2 : ℂ) * (↑(n + 1 : ℕ) : ℂ) + 3 =
        ((2 * (↑(n + 1 : ℕ) : ℝ) + 3 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.norm_real _ |>.trans (Real.norm_of_nonneg (by positivity))
    simp only [velocityMultiplier, Nat.succ_ne_zero, ite_false, norm_inv, he, one_div]
    exact inv_anti₀ (by norm_num) hd

private theorem logMultiplier_le (n : ℕ) : ‖logMultiplier n‖ ≤ 1 / 2 := by
  cases n with
  | zero => norm_num [logMultiplier]
  | succ n =>
    simp only [logMultiplier, Nat.succ_ne_zero, ite_false, norm_inv, norm_mul, Complex.norm_natCast,
      one_div]
    have hd : (2 : ℝ) ≤ 2 * (↑(n + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    simpa only [Complex.norm_ofNat] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hd

/-- Solve the first equation of the center recursion coefficientwise. -/
def centerWeightedVelocity (S : CenterSeries) : CenterSeries :=
  centerSeriesDiagonal velocityMultiplier velocityMultiplier_le S

private def centerWeightedIntegrate (f : CenterSeries) : CenterSeries :=
  centerSeriesDiagonal logMultiplier logMultiplier_le f

/-- Recover the relative log density using the geometric inverse in the
weighted coefficient algebra. -/
def centerWeightedLog (S : CenterSeries) : CenterSeries :=
  -centerWeightedIntegrate (S * centerSeriesInverse (3 / 5 : ℂ) (centerWeightedVelocity S))

theorem centerWeightedVelocity_norm {S : CenterSeries} (hS : ‖S‖ ≤ 0.04) :
    ‖centerWeightedVelocity S‖ ≤ 0.008 := by
  exact (centerSeriesDiagonal_norm _ velocityMultiplier_le S).trans (by linarith)

theorem centerWeightedVelocity_sub (S T : CenterSeries) :
    ‖centerWeightedVelocity S - centerWeightedVelocity T‖ ≤ (1 / 5 : ℝ) * ‖S - T‖ := by
  unfold centerWeightedVelocity
  rw [centerSeriesDiagonal_sub]
  exact centerSeriesDiagonal_norm _ velocityMultiplier_le _

theorem centerWeightedLog_norm {S : CenterSeries}
    (hS : ‖S‖ ≤ 0.04) : ‖centerWeightedLog S‖ ≤ 0.034 := by
  have hI := (centerSeriesInverse_bounds transportNorm (centerWeightedVelocity_norm hS)).2
  rw [centerWeightedLog, norm_neg]
  refine (centerSeriesDiagonal_norm _ logMultiplier_le _).trans ?_
  exact (mul_le_mul_of_nonneg_left (norm_mul_bound hS hI) (by norm_num)).trans (by norm_num)

theorem centerWeightedLog_sub {S T : CenterSeries}
    (hS : ‖S‖ ≤ 0.04) (hT : ‖T‖ ≤ 0.04) :
    ‖centerWeightedLog S - centerWeightedLog T‖ ≤ 0.862 * ‖S - T‖ := by
  let a := centerSeriesInverse (3 / 5 : ℂ) (centerWeightedVelocity S)
  let b := centerSeriesInverse (3 / 5 : ℂ) (centerWeightedVelocity T)
  have hb : ‖b‖ ≤ 1.7 :=
    (centerSeriesInverse_bounds transportNorm (centerWeightedVelocity_norm hT)).2
  have hab : ‖a - b‖ ≤ (1.7 ^ 2 * (1 / 5 : ℝ)) * ‖S - T‖ := by
    refine (centerSeriesInverse_sub transportNorm (centerWeightedVelocity_norm hS)
      (centerWeightedVelocity_norm hT)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (centerWeightedVelocity_sub S T) (by norm_num)
  have hprod : ‖S * a - T * b‖ ≤ (0.04 * (1.7 ^ 2 * (1 / 5 : ℝ)) + 1.7) * ‖S - T‖ := by
    refine (norm_product_sub_bound S a T b).trans ?_
    calc
      _ ≤ 0.04 * ((1.7 ^ 2 * (1 / 5 : ℝ)) * ‖S - T‖) + ‖S - T‖ * 1.7 :=
        add_le_add (mul_le_mul hS hab (norm_nonneg _) (by norm_num))
          (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
      _ = _ := by ring
  change ‖-centerWeightedIntegrate (S * a) - -centerWeightedIntegrate (T * b)‖ ≤ _
  rw [show -centerWeightedIntegrate (S * a) - -centerWeightedIntegrate (T * b) =
    -(centerWeightedIntegrate (S * a) - centerWeightedIntegrate (T * b)) by abel,
    norm_neg, centerWeightedIntegrate, centerWeightedIntegrate, centerSeriesDiagonal_sub]
  refine (centerSeriesDiagonal_norm _ logMultiplier_le _).trans ?_
  exact (mul_le_mul_of_nonneg_left hprod (by norm_num)).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

def centerWeightedJ (S : CenterSeries) : CenterSeries :=
  let c := (-(1 / 5) : ℂ)
  let κ := (3 / 5 : ℂ)
  let v := centerWeightedVelocity S
  centerSeriesConstant (c * (1 + c)) - centerSeriesConstant (2 * κ) * v +
    centerSeriesConstant κ * S + v * S - centerSeriesConstant 2 * v ^ 2

theorem centerWeightedJ_norm {S : CenterSeries}
    (hS : ‖S‖ ≤ 0.04) : ‖centerWeightedJ S‖ ≤ 0.195 := by
  let v := centerWeightedVelocity S
  let c := (-(1 / 5) : ℂ)
  let κ := (3 / 5 : ℂ)
  let a := centerSeriesConstant (c * (1 + c))
  let b := centerSeriesConstant (2 * κ) * v
  let d := centerSeriesConstant κ * S
  let e := v * S
  let f := centerSeriesConstant 2 * v ^ 2
  have hv := centerWeightedVelocity_norm hS
  have ha : ‖a‖ ≤ 0.2 * 0.8 := by
    rw [show ‖a‖ = ‖c * (1 + c)‖ from centerSeriesConstant_norm _, norm_mul]
    norm_num [c, show (1 : ℂ) + -(1 / 5) = 4 / 5 by ring, norm_div]
  have hκ : ‖centerSeriesConstant κ‖ ≤ 0.6 := by norm_num [κ, centerSeriesConstant_norm, norm_div]
  have h2κ : ‖centerSeriesConstant (2 * κ)‖ ≤ 2 * 0.6 := by
    rw [centerSeriesConstant_norm, norm_mul, Complex.norm_ofNat]
    norm_num [κ, norm_div]
  have hb := norm_mul_bound h2κ hv
  have hd := norm_mul_bound hκ hS
  have he := norm_mul_bound hv hS
  have hf : ‖f‖ ≤ 2 * 0.008 ^ 2 := by
    refine norm_mul_bound (by norm_num [centerSeriesConstant_norm]) ((norm_pow_le _ _).trans ?_)
    exact pow_le_pow_left₀ (norm_nonneg _) hv _
  change ‖a - b + d + e - f‖ ≤ _
  calc
    _ ≤ ‖a - b + d + e‖ + ‖f‖ := norm_sub_le _ _
    _ ≤ ‖a - b + d‖ + ‖e‖ + ‖f‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖a - b‖ + ‖d‖ + ‖e‖ + ‖f‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ + ‖f‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ 0.2 * 0.8 + (2 * 0.6) * 0.008 + 0.6 * 0.04 + 0.008 * 0.04 + 2 * 0.008 ^ 2 :=
      add_le_add (add_le_add (add_le_add (add_le_add ha hb) hd) he) hf
    _ ≤ _ := by norm_num

theorem centerWeightedJ_sub {S T : CenterSeries}
    (hS : ‖S‖ ≤ 0.04) (hT : ‖T‖ ≤ 0.04) :
    ‖centerWeightedJ S - centerWeightedJ T‖ ≤ 0.863 * ‖S - T‖ := by
  let v := centerWeightedVelocity S
  let w := centerWeightedVelocity T
  let κ := (3 / 5 : ℂ)
  let A := centerSeriesConstant (2 * κ)
  let B := centerSeriesConstant κ
  let D := centerSeriesConstant 2
  have hA : ‖A‖ ≤ 2 * 0.6 := by
    rw [show ‖A‖ = ‖2 * κ‖ from centerSeriesConstant_norm _, norm_mul]
    norm_num [κ, norm_div]
  have hB : ‖B‖ ≤ 0.6 := by norm_num [B, κ, centerSeriesConstant_norm, norm_div]
  have hD : ‖D‖ ≤ 2 := by norm_num [D, centerSeriesConstant_norm]
  have hv := centerWeightedVelocity_norm hS
  have hw := centerWeightedVelocity_norm hT
  have hd := centerWeightedVelocity_sub S T
  have heu : centerWeightedJ S - centerWeightedJ T =
      -(A * (v - w)) + B * (S - T) + v * (S - T) + (v - w) * T - D * ((v + w) * (v - w)) := by
    dsimp only [centerWeightedJ, A, B, D, v, w, κ]
    ring
  have hsum : ‖v + w‖ ≤ 0.016 := (norm_add_le _ _).trans (by linarith)
  rw [heu]
  have h₁ := norm_mul_bound hA hd
  have h₂ := norm_mul_bound hB (le_refl ‖S - T‖)
  have h₃ := norm_mul_bound hv (le_refl ‖S - T‖)
  have h₄ := norm_mul_bound hd hT
  have h₅ := norm_mul_bound hD (norm_mul_bound hsum hd)
  calc
    _ ≤ ‖-(A * (v - w)) + B * (S - T) + v * (S - T) + (v - w) * T‖ +
        ‖D * ((v + w) * (v - w))‖ := norm_sub_le _ _
    _ ≤ ‖A * (v - w)‖ + ‖B * (S - T)‖ + ‖v * (S - T)‖ +
        ‖(v - w) * T‖ + ‖D * ((v + w) * (v - w))‖ := by
      gcongr
      calc
        _ ≤ ‖-(A * (v - w)) + B * (S - T) + v * (S - T)‖ + ‖(v - w) * T‖ := norm_add_le _ _
        _ ≤ ‖-(A * (v - w)) + B * (S - T)‖ + ‖v * (S - T)‖ + ‖(v - w) * T‖ := by
          gcongr; exact norm_add_le _ _
        _ ≤ _ := by rw [← norm_neg (A * (v - w))]; gcongr; exact norm_add_le _ _
    _ ≤ _ := by linarith only [h₁, h₂, h₃, h₄, h₅, norm_nonneg (S - T)]

def centerWeightedExp (a : ℂ) (S : CenterSeries) : CenterSeries :=
  NormedSpace.exp (centerSeriesConstant a * centerWeightedLog S)

private theorem centerWeightedExp_norm {a : ℂ} {A : ℝ}
    (ha : ‖a‖ ≤ A) {S : CenterSeries} (hS : ‖S‖ ≤ 0.04) (hr : A * 0.034 < 1) :
    ‖centerWeightedExp a S‖ ≤ (1 - A * 0.034)⁻¹ :=
  centerSeries_exp_norm (norm_mul_bound (by simpa only [centerSeriesConstant_norm] using ha)
    (centerWeightedLog_norm hS)) hr

private theorem centerWeightedExp_sub {a : ℂ} {A : ℝ}
    (ha : ‖a‖ ≤ A) {S T : CenterSeries} (hS : ‖S‖ ≤ 0.04) (hT : ‖T‖ ≤ 0.04)
    (hr : A * 0.034 < 1) :
    ‖centerWeightedExp a S - centerWeightedExp a T‖ ≤
      ((1 - A * 0.034)⁻¹ * A * 0.862) * ‖S - T‖ := by
  have hConst : ‖centerSeriesConstant a‖ ≤ A := by simpa only [centerSeriesConstant_norm] using ha
  have h := centerSeries_exp_sub_le (norm_mul_bound hConst (centerWeightedLog_norm hS))
    (norm_mul_bound hConst (centerWeightedLog_norm hT)) hr
  refine h.trans ?_
  rw [← mul_sub]
  calc
    _ ≤ (1 - A * 0.034)⁻¹ * (A * (0.862 * ‖S - T‖)) :=
      mul_le_mul_of_nonneg_left (norm_mul_bound hConst (centerWeightedLog_sub hS hT))
        (inv_nonneg.mpr (sub_nonneg.mpr hr.le))
    _ = _ := by ring

def centerEpsilonReference : ℝ := 0.5387308100335

def centerEta (e : ℂ) : ℂ := (2 * e)⁻¹

def centerDecay (e : ℂ) : ℂ := centerEta e / (3 / 5)

theorem center_parameter_bounds {e : ℂ} (he : ‖e - (centerEpsilonReference : ℂ)‖ ≤ 0.001) :
    ‖centerEta e‖ ≤ 0.931 ∧ 1.54 < (centerDecay e).re := by
  let c := centerEpsilonReference
  have hc : ‖(c : ℂ)‖ = c := Complex.norm_of_nonneg (by norm_num [c, centerEpsilonReference])
  have hc₀ : (0.5387 : ℝ) ≤ c := by norm_num [c, centerEpsilonReference]
  have hen : (0.5377 : ℝ) ≤ ‖e‖ := by
    have h := norm_sub_norm_le (c : ℂ) e
    rw [hc, norm_sub_rev] at h
    linarith
  have hne : e ≠ 0 := norm_pos_iff.mp (by linarith)
  have hcne : (c : ℂ) ≠ 0 := norm_pos_iff.mp (by rw [hc]; linarith)
  have hdiff : ‖centerEta e - centerEta c‖ ≤ 0.001727 := by
    rw [show centerEta e - centerEta c = ((c : ℂ) - e) / (2 * e * c) by
      unfold centerEta
      field_simp [hne, hcne], norm_div, norm_sub_rev, norm_mul, norm_mul, Complex.norm_two, hc]
    calc
      _ ≤ (0.001 : ℝ) / (2 * 0.5377 * 0.5387) := by
        gcongr
      _ ≤ _ := by norm_num
  have href : (centerEta c).re = (2 * c)⁻¹ := by
    rw [show centerEta c = (((2 * c)⁻¹ : ℝ) : ℂ) by unfold centerEta; push_cast; rfl]
    exact Complex.ofReal_re _
  constructor
  · unfold centerEta
    rw [norm_inv, norm_mul, Complex.norm_two]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2 * 0.5377)
      (mul_le_mul_of_nonneg_left hen (by norm_num))).trans (by norm_num)
  · have hl := (le_abs_self ((centerEta c - centerEta e).re)).trans
      ((Complex.abs_re_le_norm _).trans (by rwa [norm_sub_rev] :
        ‖centerEta c - centerEta e‖ ≤ 0.001727))
    rw [Complex.sub_re, href] at hl
    have hd : (centerDecay e).re = (centerEta e).re / (3 / 5) := by
      rw [centerDecay, show (3 / 5 : ℂ) = ((3 / 5 : ℝ) : ℂ) by push_cast; rfl,
        Complex.div_ofReal_re]
    rw [hd]
    have hr : (0.928 : ℝ) < (2 * c)⁻¹ := by norm_num [c, centerEpsilonReference]
    linarith

def centerWeightedE (e : ℂ) (S : CenterSeries) : CenterSeries :=
  centerSeriesConstant (centerDecay e) -
    (centerSeriesConstant (centerEta e) * centerWeightedExp (5 / 3) S) *
      centerSeriesInverse (3 / 5) (centerWeightedVelocity S)

theorem centerWeightedE_norm {e : ℂ} (hη : ‖centerEta e‖ ≤ 0.931) {S : CenterSeries}
    (hS : ‖S‖ ≤ 0.04) : ‖centerWeightedE e S‖ ≤ 0.117 := by
  let v := centerWeightedVelocity S
  let E := centerWeightedExp (5 / 3) S
  let R := centerSeriesInverse (3 / 5) v
  let C := centerSeriesConstant (centerEta e)
  let D := centerSeriesConstant (centerDecay e)
  have hv := centerWeightedVelocity_norm hS
  obtain ⟨hInv, hR⟩ := centerSeriesInverse_bounds transportNorm hv
  change (centerSeriesConstant (3 / 5) + v) * R = 1 at hInv
  have hD : ‖D‖ ≤ 0.931 / (3 / 5) := by
    unfold D centerDecay
    rw [centerSeriesConstant_norm, norm_div, show ‖(3 / 5 : ℂ)‖ = 3 / 5 by norm_num [norm_div]]
    exact div_le_div_of_nonneg_right hη (by norm_num)
  have hC : ‖C‖ ≤ 0.931 := by simpa only [C, centerSeriesConstant_norm] using hη
  have hE : ‖E - 1‖ ≤ 0.0601 := by
    refine (centerSeries_exp_sub_one_le (r := (5 / 3) * 0.034)
      (norm_mul_bound (by norm_num [centerSeriesConstant_norm, norm_div]) (centerWeightedLog_norm hS))
      (by norm_num)).trans (by norm_num)
  have hK : D * centerSeriesConstant (3 / 5) = C := by
    simp only [D, C, ← centerSeries_algebraMap, ← map_mul]
    congr 1
    exact div_mul_cancel₀ _ (by norm_num)
  have hEq : centerWeightedE e S = (D * v - C * (E - 1)) * R := by
    change D - (C * E) * R = _
    calc
      _ = (D * (centerSeriesConstant (3 / 5) + v) - C * E) * R := by
        rw [sub_mul, mul_assoc D, hInv, mul_one]
      _ = _ := by rw [mul_add, hK]; ring
  rw [hEq]
  have hA := norm_mul_bound hD hv
  have hB := norm_mul_bound hC hE
  refine (norm_mul_bound ((norm_sub_le _ _).trans (add_le_add hA hB)) hR).trans ?_
  norm_num

theorem centerWeightedE_sub {e : ℂ} (hη : ‖centerEta e‖ ≤ 0.931) {S T : CenterSeries}
    (hS : ‖S‖ ≤ 0.04) (hT : ‖T‖ ≤ 0.04) :
    ‖centerWeightedE e S - centerWeightedE e T‖ ≤ 3 * ‖S - T‖ := by
  let a := centerSeriesInverse (3 / 5) (centerWeightedVelocity S)
  let b := centerSeriesInverse (3 / 5) (centerWeightedVelocity T)
  let C := centerSeriesConstant (centerEta e)
  let N := C * centerWeightedExp (5 / 3) S
  let M := C * centerWeightedExp (5 / 3) T
  have hC : ‖C‖ ≤ 0.931 := by simpa only [C, centerSeriesConstant_norm] using hη
  have ha := (centerSeriesInverse_bounds transportNorm (centerWeightedVelocity_norm hS)).2
  have hq : ‖(5 / 3 : ℂ)‖ ≤ (5 / 3 : ℝ) := by norm_num [norm_div]
  have hNM : ‖N - M‖ ≤ (0.931 * (1.061 * (5 / 3) * 0.862)) * ‖S - T‖ := by
    unfold N M
    rw [← mul_sub, mul_assoc]
    refine norm_mul_bound hC ((centerWeightedExp_sub hq hS hT (by norm_num)).trans ?_)
    exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
  have hM : ‖M‖ ≤ 0.931 * 1.061 :=
    norm_mul_bound hC ((centerWeightedExp_norm hq hT (by norm_num)).trans (by norm_num))
  have hab : ‖a - b‖ ≤ (1.7 ^ 2 * (1 / 5 : ℝ)) * ‖S - T‖ := by
    refine (centerSeriesInverse_sub transportNorm (centerWeightedVelocity_norm hS)
      (centerWeightedVelocity_norm hT)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (centerWeightedVelocity_sub S T) (by norm_num)
  rw [show centerWeightedE e S - centerWeightedE e T = M * b - N * a by
    dsimp only [centerWeightedE, N, M, C, a, b]; ring, norm_sub_rev, mul_comm N a, mul_comm M b]
  refine (norm_product_sub_bound a N b M).trans ?_
  calc
    _ ≤ 1.7 * ((0.931 * (1.061 * (5 / 3) * 0.862)) * ‖S - T‖) +
        ((1.7 ^ 2 * (1 / 5 : ℝ)) * ‖S - T‖) * (0.931 * 1.061) :=
      add_le_add (mul_le_mul ha hNM (norm_nonneg _) (by norm_num))
        (mul_le_mul hab hM (norm_nonneg _) (by norm_num))
    _ = (1.7 * (0.931 * (1.061 * (5 / 3) * 0.862)) + 1.7 ^ 2 * (1 / 5) * (0.931 * 1.061)) *
        ‖S - T‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)

def centerWeightedRHS (e : ℂ) (S : CenterSeries) : CenterSeries :=
  (centerSeriesVariable * centerSeriesConstant (centerEta e)) *
    (centerWeightedExp 1 S * centerWeightedJ S) + centerWeightedE e S * S

private theorem centerWeightedRHS_zero (e : ℂ) {S : CenterSeries}
    (hS : coeff 0 (S : PowerSeries ℂ) = 0) :
    coeff 0 (centerWeightedRHS e S : PowerSeries ℂ) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply] at hS ⊢
  simp [centerWeightedRHS, centerSeriesVariable, hS]

private theorem centerWeightedRHS_norm {e : ℂ} (hη : ‖centerEta e‖ ≤ 0.931)
    {S : CenterSeries} (hS : ‖S‖ ≤ 0.04) :
    ‖centerWeightedRHS e S‖ ≤ (1 / 2 : ℝ) * 0.931 * (1.036 * 0.195) + 0.117 * 0.04 := by
  have hExp := (centerWeightedExp_norm (le_of_eq (norm_one (α := ℂ))) hS (by norm_num)).trans
    (by norm_num : (1 - (1 : ℝ) * 0.034)⁻¹ ≤ 1.036)
  exact (norm_add_le _ _).trans (add_le_add
    (norm_mul_bound (norm_mul_bound (by rw [centerSeriesVariable_norm])
      (by simpa only [centerSeriesConstant_norm] using hη))
      (norm_mul_bound hExp (centerWeightedJ_norm hS)))
    (norm_mul_bound (centerWeightedE_norm hη hS) hS))

def centerWeightedBall : Set CenterSeries :=
  {S | coeff 0 (S : PowerSeries ℂ) = 0 ∧ ‖S‖ ≤ 0.04}

instance : CompleteSpace centerWeightedBall :=
  ((isClosed_singleton (x := (0 : ℂ))).preimage (centerSeriesCoeff 0).continuous |>.inter
    (isClosed_le continuous_norm continuous_const)).completeSpace_coe

instance : Nonempty centerWeightedBall := ⟨⟨0, by norm_num [centerWeightedBall]⟩⟩

def centerWeightedMap {e : ℂ} (hη : ‖centerEta e‖ ≤ 0.931) (hd : 1.54 ≤ (centerDecay e).re)
    (S : centerWeightedBall) : centerWeightedBall := by
  let g := centerWeightedRHS e S.1
  have hg := centerWeightedRHS_zero e S.2.1
  refine ⟨centerSeriesResolvent hd g hg, ?_⟩
  constructor
  · simp [centerSeriesResolvent, hg, g]
  · refine (centerSeriesResolvent_norm hd g hg).trans ?_
    exact (div_le_div_of_nonneg_right (centerWeightedRHS_norm hη S.2.2) (by norm_num)).trans
      (by norm_num)

theorem centerWeightedMap_norm_lt {e : ℂ} (hη : ‖centerEta e‖ ≤ 0.931)
    (hd : 1.54 ≤ (centerDecay e).re) (S : centerWeightedBall) :
    ‖(centerWeightedMap hη hd S).1‖ < 0.03 := by
  have h := centerSeriesResolvent_norm hd (centerWeightedRHS e S.1) (centerWeightedRHS_zero e S.2.1)
  exact h.trans_lt ((div_le_div_of_nonneg_right (centerWeightedRHS_norm hη S.2.2)
    (by norm_num)).trans_lt (by norm_num))

theorem centerWeightedMap_contracts {e : ℂ} (hη : ‖centerEta e‖ ≤ 0.931)
    (hd : 1.54 ≤ (centerDecay e).re) (S T : centerWeightedBall) :
    dist (centerWeightedMap hη hd S) (centerWeightedMap hη hd T) ≤ 0.21 * dist S T := by
  have hOne : ‖(1 : ℂ)‖ ≤ (1 : ℝ) := by rw [norm_one]
  have hExp := (centerWeightedExp_norm hOne S.2.2 (by norm_num)).trans
    (by norm_num : (1 - (1 : ℝ) * 0.034)⁻¹ ≤ 1.036)
  have hdiff := (centerWeightedExp_sub hOne S.2.2 T.2.2 (by norm_num)).trans
    (mul_le_mul_of_nonneg_right (by norm_num : (1 - (1 : ℝ) * 0.034)⁻¹ * 1 * 0.862 ≤
      1.036 * 0.862) (norm_nonneg _))
  simpa only [Subtype.dist_eq, dist_eq_norm, centerWeightedMap, centerWeightedRHS] using
    centerSeries_nonlin_step_bound hd hη T.2.2 (centerWeightedE_norm hη S.2.2)
      (centerWeightedJ_norm T.2.2) hExp (centerWeightedE_sub hη S.2.2 T.2.2)
      (centerWeightedJ_sub S.2.2 T.2.2) hdiff (centerWeightedRHS_zero e S.2.1)
      (centerWeightedRHS_zero e T.2.1)

theorem exists_centerWeighted_fixedPoint {e : ℂ} (he : ‖e - (centerEpsilonReference : ℂ)‖ ≤ 0.001) :
    ∃ S : centerWeightedBall,
      centerWeightedMap (center_parameter_bounds he).1 (center_parameter_bounds he).2.le S = S := by
  obtain ⟨hη, hd⟩ := center_parameter_bounds he
  have h : ContractingWith (⟨0.21, by norm_num⟩ : ℝ≥0) (centerWeightedMap hη hd.le) :=
    ⟨by change (0.21 : ℝ) < 1; norm_num,
      LipschitzWith.of_dist_le_mul (centerWeightedMap_contracts hη hd.le)⟩
  exact ⟨h.fixedPoint, h.fixedPoint_isFixedPt⟩

@[simp] theorem centerWeightedVelocity_zero (S : CenterSeries) :
    coeff 0 (centerWeightedVelocity S : PowerSeries ℂ) = 0 := by
  simp [centerWeightedVelocity, velocityMultiplier]

@[simp] theorem centerWeightedLog_zero (S : CenterSeries) :
    coeff 0 (centerWeightedLog S : PowerSeries ℂ) = 0 := by
  simp only [centerWeightedLog, Subring.coe_neg, map_neg, centerWeightedIntegrate,
    centerSeriesDiagonal_coeff, logMultiplier, ite_true, zero_mul, neg_zero]

theorem centerWeightedVelocity_coeff (S : CenterSeries) (n : ℕ) :
    coeff (n + 1) (centerWeightedVelocity S : PowerSeries ℂ) =
      (2 * (n : ℂ) + 5)⁻¹ * coeff (n + 1) (S : PowerSeries ℂ) := by
  simp only [centerWeightedVelocity, centerSeriesDiagonal_coeff, velocityMultiplier, Nat.succ_ne_zero,
    ite_false, Nat.cast_succ]
  rw [show (2 : ℂ) * ((n : ℂ) + 1) + 3 = 2 * (n : ℂ) + 5 by ring]

theorem centerWeightedLog_coeff (S : CenterSeries) (n : ℕ) :
    coeff (n + 1) (centerWeightedLog S : PowerSeries ℂ) =
      (2 * (n : ℂ) + 2)⁻¹ * coeff (n + 1)
        (↑(-(S * centerSeriesInverse (3 / 5) (centerWeightedVelocity S))) : PowerSeries ℂ) := by
  simp only [centerWeightedLog, Subring.coe_neg, map_neg, centerWeightedIntegrate, centerSeriesDiagonal_coeff,
    logMultiplier, Nat.succ_ne_zero, ite_false, Nat.cast_succ]
  rw [show (2 : ℂ) * ((n : ℂ) + 1) = 2 * (n : ℂ) + 2 by ring, mul_neg]

theorem centerWeightedMap_coeff {e : ℂ} (hη : ‖centerEta e‖ ≤ 0.931)
    (hd : 1.54 ≤ (centerDecay e).re) (S : centerWeightedBall) (n : ℕ) :
    coeff (n + 1) (↑(centerWeightedMap hη hd S).1 : PowerSeries ℂ) =
      (2 * (n : ℂ) + (centerDecay e + 2))⁻¹ *
        coeff (n + 1) (centerWeightedRHS e S.1 : PowerSeries ℂ) := by
  simp only [centerWeightedMap, centerSeriesResolvent, coeff_mk, Nat.cast_succ, div_eq_mul_inv]
  rw [show (2 : ℂ) * ((n : ℂ) + 1) + centerDecay e =
    2 * (n : ℂ) + (centerDecay e + 2) by ring, mul_comm]

def centerSeriesConj : CenterSeries →+* CenterSeries where
  toFun f := ⟨PowerSeries.map (starRingEnd ℂ) f.1, by
    change Summable (centerWeightedTerm (fun n => coeff n (PowerSeries.map (starRingEnd ℂ) f.1)))
    have h : Summable (centerWeightedTerm (fun n => coeff n f.1)) := f.2
    have h2 : centerWeightedTerm (fun n => coeff n (PowerSeries.map (starRingEnd ℂ) f.1)) =
        centerWeightedTerm (fun n => coeff n f.1) := by
      ext n
      simp [centerWeightedTerm, PowerSeries.coeff_map, norm_star]
    rwa [h2]⟩
  map_one' := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)

@[simp] theorem centerSeriesConj_coeff (f : CenterSeries) (n : ℕ) :
    coeff n (centerSeriesConj f : PowerSeries ℂ) = star (coeff n (f : PowerSeries ℂ)) := by
  exact PowerSeries.coeff_map _ _ _

@[simp] private theorem centerSeriesConj_norm (f : CenterSeries) : ‖centerSeriesConj f‖ = ‖f‖ := by
  rw [centerSeries_norm, centerSeries_norm f]
  simp only [centerWeightedNorm, centerWeightedTerm, centerSeriesConj_coeff, norm_star]

private theorem centerSeriesConj_continuous : Continuous centerSeriesConj :=
  (AddMonoidHomClass.isometry_of_norm centerSeriesConj centerSeriesConj_norm).continuous

@[simp] private theorem centerSeriesConj_const (z : ℂ) :
    centerSeriesConj (centerSeriesConstant z) = centerSeriesConstant (star z) := by
  apply Subtype.ext
  exact PowerSeries.map_C _ _

@[simp] private theorem centerSeriesConj_var : centerSeriesConj centerSeriesVariable = centerSeriesVariable := by
  apply Subtype.ext
  exact PowerSeries.map_X _

private theorem centerSeriesConj_mult {m : ℝ} {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ m)
    (hstar : ∀ n, star (a n) = a n) (f : CenterSeries) :
    centerSeriesConj (centerSeriesDiagonal a ha f) = centerSeriesDiagonal a ha (centerSeriesConj f) := by
  apply Subtype.ext
  ext n
  simp [centerSeriesDiagonal_coeff, centerSeriesConj_coeff, star_mul, hstar, mul_comm]

@[simp] theorem centerSeriesConj_velocity (S : CenterSeries) :
    centerSeriesConj (centerWeightedVelocity S) = centerWeightedVelocity (centerSeriesConj S) := by
  apply centerSeriesConj_mult
  intro n
  unfold velocityMultiplier
  split_ifs <;> simp [← starRingEnd_apply, map_inv₀, map_ofNat]

private theorem centerSeriesConj_inv {S : CenterSeries} (hS : ‖S‖ ≤ 0.04) :
    centerSeriesConj (centerSeriesInverse (3 / 5) (centerWeightedVelocity S)) =
      centerSeriesInverse (3 / 5) (centerWeightedVelocity (centerSeriesConj S)) := by
  let K := centerSeriesConstant (3 / 5) + centerWeightedVelocity (centerSeriesConj S)
  let R := centerSeriesInverse (3 / 5) (centerWeightedVelocity S)
  let R' := centerSeriesInverse (3 / 5) (centerWeightedVelocity (centerSeriesConj S))
  have hR : K * centerSeriesConj R = 1 := by
    have hc := congrArg centerSeriesConj
      (centerSeriesInverse_bounds transportNorm (centerWeightedVelocity_norm hS)).1
    simpa [K, R, ← starRingEnd_apply, map_div₀, map_ofNat] using hc
  have hR' : K * R' = 1 :=
    (centerSeriesInverse_bounds transportNorm (centerWeightedVelocity_norm (by simpa using hS))).1
  change centerSeriesConj R = R'
  calc
    _ = centerSeriesConj R * (K * R') := by rw [hR', mul_one]
    _ = R' * (K * centerSeriesConj R) := by ring
    _ = _ := by rw [hR, mul_one]

private theorem centerSeriesConj_log {S : CenterSeries} (hS : ‖S‖ ≤ 0.04) :
    centerSeriesConj (centerWeightedLog S) = centerWeightedLog (centerSeriesConj S) := by
  unfold centerWeightedLog centerWeightedIntegrate
  rw [map_neg, centerSeriesConj_mult logMultiplier_le, map_mul, centerSeriesConj_inv hS]
  intro n
  unfold logMultiplier
  split_ifs <;> simp [← starRingEnd_apply, map_inv₀, map_ofNat]

private theorem centerSeriesConj_exp {S : CenterSeries} (hS : ‖S‖ ≤ 0.04) (a : ℂ) :
    centerSeriesConj (centerWeightedExp a S) = centerWeightedExp (star a) (centerSeriesConj S) := by
  unfold centerWeightedExp
  rw [NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) _ centerSeriesConj_continuous _
    ((NormedSpace.expSeries_radius_eq_top ℂ CenterSeries).symm ▸ edist_lt_top _ _), map_mul,
    centerSeriesConj_const, centerSeriesConj_log hS]

private def conjugateBall (S : centerWeightedBall) : centerWeightedBall :=
  ⟨centerSeriesConj S.1, by
    change coeff 0 (centerSeriesConj S.1 : PowerSeries ℂ) = 0 ∧ ‖centerSeriesConj S.1‖ ≤ 0.04
    rw [centerSeriesConj_coeff, S.2.1, star_zero, centerSeriesConj_norm]
    exact ⟨rfl, S.2.2⟩⟩

private theorem conjugateBall_map {e : ℝ} (hη : ‖centerEta e‖ ≤ 0.931) (hd : 1.54 ≤ (centerDecay e).re)
    (S : centerWeightedBall) :
    conjugateBall (centerWeightedMap hη hd S) = centerWeightedMap hη hd (conjugateBall S) := by
  have h₀ : star (centerEta (e : ℂ)) = centerEta e := by
    simp [centerEta, ← starRingEnd_apply, map_inv₀, map_ofNat]
  have h₀' : starRingEnd ℂ (centerEta (e : ℂ)) = centerEta e := h₀
  have hd₀ : star (centerDecay (e : ℂ)) = centerDecay e := by
    unfold centerDecay
    simp [← starRingEnd_apply, map_div₀, map_ofNat, h₀']
  have hd₀' : starRingEnd ℂ (centerDecay (e : ℂ)) = centerDecay e := hd₀
  have hR : centerSeriesConj (centerWeightedRHS (e : ℂ) S.1) =
      centerWeightedRHS e (centerSeriesConj S.1) := by
    simp [centerWeightedRHS, centerWeightedJ, centerWeightedE, centerSeriesConj_exp S.2.2,
      centerSeriesConj_inv S.2.2, h₀, hd₀, ← starRingEnd_apply, map_div₀, map_ofNat]
  apply Subtype.ext
  apply Subtype.ext
  ext n
  change coeff n (centerSeriesConj (centerWeightedMap hη hd S).1 : PowerSeries ℂ) = _
  rw [centerSeriesConj_coeff]
  cases n with
  | zero => rw [(centerWeightedMap hη hd S).2.1, (centerWeightedMap hη hd (conjugateBall S)).2.1, star_zero]
  | succ n =>
    rw [centerWeightedMap_coeff, centerWeightedMap_coeff, ← show centerSeriesConj
      (centerWeightedRHS e S.1) = centerWeightedRHS e (conjugateBall S).1 from hR,
      centerSeriesConj_coeff]
    simp [← starRingEnd_apply, map_inv₀, map_ofNat, hd₀']

theorem centerWeighted_fixedPoint_real {e : ℝ} {hη : ‖centerEta e‖ ≤ 0.931}
    {hd : 1.54 ≤ (centerDecay e).re} {S : centerWeightedBall}
    (hfix : centerWeightedMap hη hd S = S) : centerSeriesConj S.1 = S.1 := by
  have hc : centerWeightedMap hη hd (conjugateBall S) = conjugateBall S := by
    rw [← conjugateBall_map hη hd S, hfix]
  have h := centerWeightedMap_contracts hη hd S (conjugateBall S)
  rw [hfix, hc] at h
  have hz : dist S (conjugateBall S) = 0 := le_antisymm (by linarith) dist_nonneg
  exact congrArg Subtype.val (dist_eq_zero.mp hz).symm

theorem centerWeighted_real_components {S : centerWeightedBall} (h : centerSeriesConj S.1 = S.1) :
    centerSeriesConj (centerWeightedVelocity S.1) = centerWeightedVelocity S.1 ∧
      centerSeriesConj (centerWeightedLog S.1) = centerWeightedLog S.1 := by
  exact ⟨by rw [centerSeriesConj_velocity, h], by rw [centerSeriesConj_log S.2.2, h]⟩

end

end RadialImplosion.Center
