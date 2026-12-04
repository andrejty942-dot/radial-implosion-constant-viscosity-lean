import RadialImplosion.ShortFlow
import RadialImplosion.TaylorCoefficients
import RadialImplosion.EnclosedMassLocalization
import RadialImplosion.VariationalBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set
open scoped Interval

namespace RadialImplosion

/-- Differentiation of the normalized integral remainder in Appendix C.
The bound (B) is on the parameter derivative of the normalized
time coefficient, including its dependence on the trajectory. -/
theorem short_flow_remainder_derivative_bound
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {U : Set X} {V : Set (X × ℝ)} {p : X} {m : ℕ} {B : ℝ}
    {y : X → ℝ → ℝ} {c : X × ℝ → ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hp : p ∈ U)
    (hUV : U ×ˢ Icc (0 : ℝ) 1 ⊆ V) (hc : ContDiffOn ℝ 1 c V)
    (hy : ∀ q ∈ U, ContDiffOn ℝ (m + 1 : ℕ) (y q) (Icc 0 1))
    (hcoeff : ∀ q ∈ U, ∀ u ∈ Icc (0 : ℝ) 1,
      c (q, u) = iteratedDerivWithin (m + 1) (y q) (Icc 0 1) u / (m + 1).factorial)
    (hB : ∀ u ∈ Icc (0 : ℝ) 1,
      ‖(fderiv ℝ c (p, u)).comp (ContinuousLinearMap.inl ℝ X ℝ)‖ ≤ B) :
    ∃ D : X →L[ℝ] ℝ,
      HasFDerivAt (fun q => y q 1 - taylorWithinEval (y q) m (Icc 0 1) 0 1) D p ∧ ‖D‖ ≤ B := by
  let w (u : ℝ) := ((m : ℝ) + 1) * (1 - u) ^ m
  let F (z : X × ℝ) := w z.2 * c z
  let L (u : ℝ) := (fderiv ℝ F (p, u)).comp (ContinuousLinearMap.inl ℝ X ℝ)
  have hw : ContDiff ℝ 1 w := by unfold w; fun_prop
  have hF : ContDiffOn ℝ 1 F V := (hw.comp contDiff_snd).contDiffOn.mul hc
  have hInt := parametricIntegral_hasFDerivAt (a := 0) (b := 1) hV hU
    (by rwa [uIcc_of_le zero_le_one]) hp hF
  refine ⟨∫ u in (0 : ℝ)..1, L u, hInt.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hU.mem_nhds hp] with q hq
    rw [short_flow_integral_remainder (y q) m (hy q hq), ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    simp only [F, w, hcoeff q hq u hu, mul_assoc]
  · have hL : ContinuousOn L (Icc (0 : ℝ) 1) := by
      have hD := hF.continuousOn_fderiv_of_isOpen hV le_rfl
      exact (ContinuousLinearMap.compL ℝ X (X × ℝ) ℝ |>.flip
        (ContinuousLinearMap.inl ℝ X ℝ)).continuous.comp_continuousOn
        (hD.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hu => hUV ⟨hp, hu⟩))
    have hLi : IntervalIntegrable (fun u => ‖L u‖) volume 0 1 :=
      hL.norm.intervalIntegrable_of_Icc zero_le_one
    have hwi : IntervalIntegrable (fun u => w u * B) volume 0 1 :=
      (hw.continuous.mul continuous_const).intervalIntegrable 0 1
    have hweight : (∫ u in (0 : ℝ)..1, w u) = 1 := by
      unfold w
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ m) 1]
      simp only [sub_self, sub_zero]
      rw [integral_pow]
      simp [zero_pow (Nat.succ_ne_zero m), show (m : ℝ) + 1 ≠ 0 by positivity]
    calc
      _ ≤ ∫ u in (0 : ℝ)..1, ‖L u‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ u in (0 : ℝ)..1, w u * B := by
        apply intervalIntegral.integral_mono_on zero_le_one hLi hwi
        intro u hu
        have hpu : (p, u) ∈ V := hUV ⟨hp, hu⟩
        have hpartial {g : X × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g V) :
            HasFDerivAt (fun q => g (q, u))
              ((fderiv ℝ g (p, u)).comp (ContinuousLinearMap.inl ℝ X ℝ)) p :=
          ((hg.differentiableOn one_ne_zero _ hpu).differentiableAt
            (hV.mem_nhds hpu)).hasFDerivAt.comp p (hasFDerivAt_prodMk_left p u)
        have hEq : L u = w u • (fderiv ℝ c (p, u)).comp (ContinuousLinearMap.inl ℝ X ℝ) :=
          (hpartial hF).unique ((hpartial hc).const_smul (w u))
        have hw₀ : 0 ≤ w u := mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hu.2) _)
        rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw₀]
        exact mul_le_mul_of_nonneg_left (hB u hu) hw₀
      _ = B := by rw [intervalIntegral.integral_mul_const, hweight, one_mul]

/-- The derivative bound used in the checker after differentiating the
normalized Taylor coefficient in a unit shooting direction. The two cases
from Appendix C are `(I, P) = (1, 0)` and `(I, P) = (0, P₁)`. -/
theorem short_flow_coefficient_derivative_bound
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} {source V : ℝ → E}
    {Dstate : ℝ → E →L[ℝ] ℝ} {Dparam : ℝ → ℝ}
    {L P I Cstate Cparam : ℝ}
    (hL : 0 ≤ L) (hP : 0 ≤ P) (hI : ‖V 0‖ ≤ I) (hC : 0 ≤ Cstate)
    (hA : ∀ t ∈ Ico (0 : ℝ) 1, ‖A t‖ ≤ L)
    (hs : ∀ t ∈ Ico (0 : ℝ) 1, ‖source t‖ ≤ P)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt V (A t (V t) + source t) (Icc (0 : ℝ) 1) t)
    (hstate : ∀ t ∈ Icc (0 : ℝ) 1, ‖Dstate t‖ ≤ Cstate)
    (hparam : ∀ t ∈ Icc (0 : ℝ) 1, ‖Dparam t‖ ≤ Cparam) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Dstate t (V t) + Dparam t‖ ≤ Cstate * (Real.exp L * (I + P)) + Cparam := by
  intro t ht
  have hVt := norm_le_exp_mul_of_variational_ode hL hP hA hs hV t ht
  have hExp : Real.exp (L * t) ≤ Real.exp L :=
    Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_left ht.2 hL)
  have hInit : ‖V 0‖ + P * t ≤ I + P :=
    add_le_add hI (by simpa using mul_le_mul_of_nonneg_left ht.2 hP)
  have hSmall : ‖V t‖ ≤ Real.exp L * (I + P) :=
    hVt.trans (mul_le_mul hExp hInit (add_nonneg (norm_nonneg _) (mul_nonneg hP ht.1))
      (Real.exp_nonneg _))
  calc
    _ ≤ ‖Dstate t (V t)‖ + ‖Dparam t‖ := norm_add_le _ _
    _ ≤ ‖Dstate t‖ * ‖V t‖ + ‖Dparam t‖ :=
      add_le_add ((Dstate t).le_opNorm _) le_rfl
    _ ≤ _ := add_le_add (mul_le_mul (hstate t ht) hSmall (norm_nonneg _) hC) (hparam t ht)

/-- The normalized integral remainder preserves uniform enclosures of
differences of its Taylor coefficients. This also bounds difference
quotients of the remainder when the coefficient differences are scaled
by the initial-data or parameter displacement. -/
theorem short_flow_remainder_difference_le {y z : ℝ → ℝ} (m : ℕ) {C : ℝ}
    (hy : ContDiffOn ℝ (m + 1 : ℕ) y (Icc 0 1))
    (hz : ContDiffOn ℝ (m + 1 : ℕ) z (Icc 0 1))
    (hC : ∀ u ∈ Icc (0 : ℝ) 1,
      |timeCoefficient (Icc 0 1) u z (m + 1) - timeCoefficient (Icc 0 1) u y (m + 1)| ≤ C) :
    |(z 1 - taylorWithinEval z m (Icc 0 1) 0 1) -
      (y 1 - taylorWithinEval y m (Icc 0 1) 0 1)| ≤ C := by
  let w (u : ℝ) := ((m : ℝ) + 1) * (1 - u) ^ m
  let g (f : ℝ → ℝ) (u : ℝ) := w u * timeCoefficient (Icc 0 1) u f (m + 1)
  have hw : Continuous w := by unfold w; fun_prop
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hg {f : ℝ → ℝ} (hf : ContDiffOn ℝ (m + 1 : ℕ) f (Icc 0 1)) :
      ContinuousOn (g f) (Icc (0 : ℝ) 1) :=
    hw.continuousOn.mul ((hf.continuousOn_iteratedDerivWithin le_rfl hs).div_const _)
  have hR {f : ℝ → ℝ} (hf : ContDiffOn ℝ (m + 1 : ℕ) f (Icc 0 1)) :
      f 1 - taylorWithinEval f m (Icc 0 1) 0 1 = ∫ u in (0 : ℝ)..1, g f u := by
    rw [short_flow_integral_remainder f m hf, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    simp only [g, w, timeCoefficient, mul_assoc]
  have hweight : (∫ u in (0 : ℝ)..1, w u) = 1 := by
    unfold w
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ m) 1]
    simp only [sub_self, sub_zero]
    rw [integral_pow]
    simp [zero_pow (Nat.succ_ne_zero m), show (m : ℝ) + 1 ≠ 0 by positivity]
  rw [hR hz, hR hy, ← intervalIntegral.integral_sub
    ((hg hz).intervalIntegrable_of_Icc zero_le_one) ((hg hy).intervalIntegrable_of_Icc zero_le_one),
    ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ u in (0 : ℝ)..1, ‖g z u - g y u‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ u in (0 : ℝ)..1, w u * C := by
      apply intervalIntegral.integral_mono_on zero_le_one
        (((hg hz).sub (hg hy)).norm.intervalIntegrable_of_Icc zero_le_one)
        ((hw.mul continuous_const).intervalIntegrable 0 1)
      intro u hu
      have hpos : 0 ≤ w u := mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hu.2) _)
      change ‖g z u - g y u‖ ≤ w u * C
      rw [Real.norm_eq_abs, show g z u - g y u = w u *
        (timeCoefficient (Icc 0 1) u z (m + 1) - timeCoefficient (Icc 0 1) u y (m + 1)) by
          simp only [g, mul_sub], abs_mul, abs_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_left (hC u hu) hpos
    _ = C := by rw [intervalIntegral.integral_mul_const, hweight, one_mul]

end RadialImplosion
