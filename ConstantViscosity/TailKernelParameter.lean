import ConstantViscosity.TailBanachOperators
import ConstantViscosity.SecantBounds
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Asymptotics Filter MeasureTheory Metric RadialImplosion Set
open scoped ContDiff Topology

namespace ConstantViscosity

noncomputable section

private abbrev TailMeasure : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
private abbrev TailOperator := TailFunctions →L[ℝ] TailFunctions

private def tailArgument (s z : ℝ) : ℝ := s / (1 + s * z)

private theorem tailComposition_integrable {g : ℝ → ℝ} (hg : Integrable g TailMeasure)
    (w : TailFunctions) (s : ℝ) : Integrable (fun z => g z * tailExtend w (tailArgument s z)) TailMeasure := by
  have hm : Measurable (fun z => tailExtend w (tailArgument s z)) :=
    (tailExtend_continuous w).measurable.comp
      (measurable_const.div (measurable_const.add (measurable_const.mul measurable_id)))
  exact (hg.norm.mul_const ‖w‖).mono' (hg.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (ae_of_all _ fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) (norm_nonneg _))

private def tailWeightedMap (g : ℝ → ℝ) (hg : Integrable g TailMeasure)
    (w : TailFunctions) : TailFunctions :=
  ⟨fun s => ∫ z, g z * tailExtend w (tailArgument s z) ∂TailMeasure, by
    refine MeasureTheory.continuous_of_dominated (bound := fun z => ‖g z‖ * ‖w‖)
      (fun s => (tailComposition_integrable hg w s).aestronglyMeasurable)
      (fun s => ae_of_all _ fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) (norm_nonneg _))
      (hg.norm.mul_const _) ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with z hz
    have hden (s : Icc (0 : ℝ) tailH) : 1 + (s : ℝ) * z ≠ 0 :=
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg s.2.1 (mem_Ioi.mp hz).le)).ne'
    have hc : Continuous (fun s : Icc (0 : ℝ) tailH => tailArgument s z) :=
      continuous_subtype_val.div (continuous_const.add
        (continuous_subtype_val.mul continuous_const)) hden
    exact ((tailExtend_continuous w).comp hc).const_mul _⟩

private theorem tailWeightedMap_norm_le {g : ℝ → ℝ} (hg : Integrable g TailMeasure)
    (w : TailFunctions) :
    ‖tailWeightedMap g hg w‖ ≤ (∫ z, ‖g z‖ ∂TailMeasure) * ‖w‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (norm_nonneg _))).2
  intro s
  change ‖∫ z, g z * tailExtend w (tailArgument s z) ∂TailMeasure‖ ≤ _
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hg.norm.mul_const _) (ae_of_all _ fun z => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) (norm_nonneg _))

private def tailWeightedOperator (g : ℝ → ℝ) (hg : Integrable g TailMeasure) : TailOperator :=
  let L : TailFunctions →ₗ[ℝ] TailFunctions := {
    toFun := tailWeightedMap g hg
    map_add' := fun v w => by
      ext s
      change (∫ z, g z * (tailExtend v (tailArgument s z) + tailExtend w (tailArgument s z)) ∂TailMeasure) = _
      simp only [tailWeightedMap, ContinuousMap.add_apply, ContinuousMap.coe_mk, mul_add]
      exact integral_add (tailComposition_integrable hg v s) (tailComposition_integrable hg w s)
    map_smul' := fun c w => by
      ext s
      change (∫ z, g z * (c * tailExtend w (tailArgument s z)) ∂TailMeasure) =
        c * ∫ z, g z * tailExtend w (tailArgument s z) ∂TailMeasure
      simp_rw [mul_left_comm (g _) c, integral_const_mul] }
  L.mkContinuous (∫ z, ‖g z‖ ∂TailMeasure) (tailWeightedMap_norm_le hg)

private theorem weightedOperator_norm_le {g : ℝ → ℝ} (hg : Integrable g TailMeasure) :
    ‖tailWeightedOperator g hg‖ ≤ ∫ z, ‖g z‖ ∂TailMeasure := by
  apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg (fun _ => norm_nonneg _))
  exact tailWeightedMap_norm_le hg

private def momentWeight (m : ℕ) (κ z : ℝ) : ℝ := z ^ m * Real.exp (-κ * z)

private theorem moment_integrable (m : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    Integrable (momentWeight m κ) TailMeasure := by
  change IntegrableOn (fun z : ℝ => z ^ m * Real.exp (-κ * z)) (Ioi 0) volume
  have hn : (-1 : ℝ) < (m : ℝ) := (by norm_num : (-1 : ℝ) < 0).trans_le (Nat.cast_nonneg m)
  simpa only [Real.rpow_natCast, Real.rpow_one] using
    integrableOn_rpow_mul_exp_neg_mul_rpow hn one_pos hκ

private def tailMoment (m : ℕ) (κ : ℝ) : TailOperator :=
  if h : 0 < κ then tailWeightedOperator (momentWeight m κ) (moment_integrable m h) else 0

private theorem tailMoment_apply (m : ℕ) {κ : ℝ} (hκ : 0 < κ) (w : TailFunctions)
    (s : Icc (0 : ℝ) tailH) :
    tailMoment m κ w s =
      ∫ z, momentWeight m κ z * tailExtend w (tailArgument s z) ∂TailMeasure := by
  rw [tailMoment, dite_eq_left hκ]
  rfl

private theorem momentWeight_hasDerivAt (m : ℕ) (κ z : ℝ) :
    HasDerivAt (fun a => momentWeight m a z) (-momentWeight (m + 1) κ z) κ := by
  have hl : HasDerivAt (fun a : ℝ => -a * z) (-z) κ := by
    simpa only [Pi.neg_apply, id_eq, neg_mul, one_mul] using ((hasDerivAt_id κ).neg.mul_const z)
  have h := hl.exp.const_mul (z ^ m)
  change HasDerivAt (fun a => momentWeight m a z) _ κ at h
  apply h.congr_deriv
  simp only [momentWeight, pow_succ]
  ring

private theorem momentWeight_remainder (m : ℕ) {κ a z : ℝ}
    (hκ : 0 < κ) (ha : a ∈ Ioo (κ / 2) (κ + κ / 2)) (hz : 0 < z) :
    |momentWeight m a z - momentWeight m κ z + (a - κ) * momentWeight (m + 1) κ z| ≤
      momentWeight (m + 2) (κ / 2) z * (a - κ) ^ 2 / 2 := by
  let f (t : ℝ) := momentWeight m (κ + t) z
  have hf : ContDiff ℝ 2 f := by unfold f momentWeight; fun_prop
  have htrans (t : ℝ) : HasDerivAt f (-momentWeight (m + 1) (κ + t) z) t := by
    have h := (momentWeight_hasDerivAt m (κ + t) z).comp t ((hasDerivAt_id t).const_add κ)
    simpa only [one_mul, mul_one, Function.comp_def, id_eq, f] using h
  have hdiff : deriv f = fun t => -momentWeight (m + 1) (κ + t) z :=
    funext fun t => (htrans t).deriv
  have hdiff2 (t : ℝ) : iteratedDeriv 2 f t = momentWeight (m + 2) (κ + t) z := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hdiff]
    have h := ((momentWeight_hasDerivAt (m + 1) (κ + t) z).comp t
      ((hasDerivAt_id t).const_add κ)).neg
    simpa [Function.comp_def] using h.deriv
  have hbd (t : ℝ) (ht : t ∈ Icc (-(κ / 2)) (κ / 2)) :
      |iteratedDeriv 2 f t| ≤ momentWeight (m + 2) (κ / 2) z := by
    rw [hdiff2, abs_of_nonneg (by unfold momentWeight; positivity), momentWeight, momentWeight]
    gcongr
    nlinarith [ht.1, mul_nonneg hz.le (show 0 ≤ κ + t - κ / 2 by linarith [ht.1])]
  have hh := parameter_line_quadratic_bound (half_pos hκ) hf hbd (x := a - κ)
    ⟨by linarith [ha.1], by linarith [ha.2]⟩
  rw [hdiff] at hh
  have he : κ + (a - κ) = a := by ring
  simpa only [f, he, add_zero, neg_mul, mul_neg, sub_add_eq_sub_sub, sub_neg_eq_add, mul_comm] using hh

/-- Differentiation in operator norm follows from the same integrable
exponential majorant on the whole compact interval. -/
private theorem tailMoment_hasDerivAt (m : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    HasDerivAt (tailMoment m) (-tailMoment (m + 1) κ) κ := by
  let bound := momentWeight (m + 2) (κ / 2)
  let C := (∫ z, bound z ∂TailMeasure) / 2
  have hB := moment_integrable (m + 2) (half_pos hκ)
  have hsmall : (fun a : ℝ => tailMoment m a - tailMoment m κ + (a - κ) • tailMoment (m + 1) κ)
      =O[𝓝 κ] (fun a => (a - κ) ^ 2) := by
    refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [Ioo_mem_nhds (show κ / 2 < κ by linarith)
      (show κ < κ + κ / 2 by linarith)] with a ha
    have hapos : 0 < a := (half_pos hκ).trans ha.1
    let g (z : ℝ) := momentWeight m a z - momentWeight m κ z + (a - κ) * momentWeight (m + 1) κ z
    have hg : Integrable g TailMeasure :=
      ((moment_integrable m hapos).sub (moment_integrable m hκ)).add
        ((moment_integrable (m + 1) hκ).const_mul (a - κ))
    have he : tailMoment m a - tailMoment m κ + (a - κ) • tailMoment (m + 1) κ =
        tailWeightedOperator g hg := by
      ext w s
      simp only [add_apply, sub_apply, smul_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply,
        ContinuousMap.smul_apply, smul_eq_mul, tailMoment_apply _ hapos, tailMoment_apply _ hκ]
      change (_ - _ + (a - κ) * ∫ z,
          momentWeight (m + 1) κ z * tailExtend w (tailArgument s z) ∂TailMeasure) =
        ∫ z, g z * tailExtend w (tailArgument s z) ∂TailMeasure
      let f₁ (z : ℝ) := momentWeight m a z * tailExtend w (tailArgument s z)
      let f₂ (z : ℝ) := momentWeight m κ z * tailExtend w (tailArgument s z)
      let f₃ (z : ℝ) := momentWeight (m + 1) κ z * tailExtend w (tailArgument s z)
      have h₁ : Integrable f₁ TailMeasure := tailComposition_integrable (moment_integrable m hapos) w s
      have h₂ : Integrable f₂ TailMeasure := tailComposition_integrable (moment_integrable m hκ) w s
      have h₃ : Integrable f₃ TailMeasure := tailComposition_integrable (moment_integrable (m + 1) hκ) w s
      calc
        _ = ∫ z, (f₁ - f₂) z + (a - κ) * f₃ z ∂TailMeasure := by
          rw [integral_add (h₁.sub h₂) (h₃.const_mul (a - κ))]
          simp only [Pi.sub_apply, integral_sub h₁ h₂, integral_const_mul]; rfl
        _ = _ := by
          apply integral_congr_ae
          exact ae_of_all _ fun z => by simp only [Pi.sub_apply, f₁, f₂, f₃, g]; ring
    rw [he, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine (weightedOperator_norm_le hg).trans ?_
    have hin : Integrable (fun z => bound z * ((a - κ) ^ 2 / 2)) TailMeasure :=
      hB.mul_const _
    have hle : (∫ z, ‖g z‖ ∂TailMeasure) ≤
        ∫ z, bound z * ((a - κ) ^ 2 / 2) ∂TailMeasure := by
      apply integral_mono_ae hg.norm hin
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with z hz
      rw [Real.norm_eq_abs]
      exact (momentWeight_remainder m hκ ha (mem_Ioi.mp hz)).trans_eq (by simp [bound, mul_div_assoc])
    refine hle.trans_eq ?_
    rw [integral_mul_const]
    dsimp [C]
    ring
  have hsub : Tendsto (fun a : ℝ => a - κ) (𝓝 κ) (𝓝 0) := by
    have hc : Continuous (fun a : ℝ => a - κ) := by fun_prop
    simpa only [sub_self] using (hc.continuousAt (x := κ)).tendsto
  have ho := hsmall.trans_isLittleO ((isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by decide)).comp_tendsto hsub)
  exact HasDerivAt.of_isLittleO (f := tailMoment m) (f' := -tailMoment (m + 1) κ) (x := κ)
    (by simpa only [smul_neg, sub_neg_eq_add, Function.comp_def] using ho)

private theorem tailMoment_smooth (m : ℕ) : ContDiffOn ℝ ∞ (tailMoment m) (Ioi 0) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing m with
  | zero =>
    apply contDiffOn_zero.mpr
    exact fun κ hκ => (tailMoment_hasDerivAt m hκ).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun κ hκ => (tailMoment_hasDerivAt m hκ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih (m + 1)).neg.congr fun κ hκ => (tailMoment_hasDerivAt m hκ).deriv

/-- The integral operator of Lemma 3 with viscosity parameter left variable. -/
def tailKernelOperator (κ : ℝ) : TailOperator := κ • tailMoment 0 κ

theorem tailKernelOperator_pos {κ : ℝ} (hκ : 0 < κ) :
    tailKernelOperator κ = tailKernelLinear hκ := by
  ext w s
  rw [tailKernelOperator, smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
    tailMoment_apply 0 hκ, tailKernelLinear_eq]
  change _ = κ * ∫ z, Real.exp (-κ * z) * tailExtend w (tailArgument s z) ∂TailMeasure
  simp only [momentWeight, pow_zero, one_mul]

theorem tailKernelOperator_smoothAt {κ : ℝ} (hκ : 0 < κ) :
    ContDiffAt ℝ ∞ tailKernelOperator κ := by
  have h := (tailMoment_smooth 0).contDiffAt (Ioi_mem_nhds hκ)
  let : IsBoundedSMul ℝ TailOperator := .of_norm_smul_le
    (fun c T => ContinuousLinearMap.opNorm_smul_le c T)
  exact (contDiffAt_id : ContDiffAt ℝ ∞ (fun a : ℝ => a) κ).smul h

/-- The derivative of the positive kernel weight and its local majorant. -/
theorem tailKernelWeight_derivative {κ lower upper z : ℝ}
    (h₀ : 0 < lower) (h₁ : lower ≤ κ) (h₂ : κ ≤ upper) (hz : 0 ≤ z) :
    HasDerivAt (fun a => a * Real.exp (-a * z)) ((1 - κ * z) * Real.exp (-κ * z)) κ ∧
      |(1 - κ * z) * Real.exp (-κ * z)| ≤ (1 + upper * z) * Real.exp (-lower * z) := by
  have h : HasDerivAt (fun a : ℝ => -a * z) (-z) κ := by
    simpa only [Pi.neg_apply, id_eq, neg_mul, one_mul] using ((hasDerivAt_id κ).neg.mul_const z)
  refine ⟨((hasDerivAt_id κ).fun_mul h.exp).congr_deriv (by simp only [id_eq]; ring), ?_⟩
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul
    ((abs_sub _ _).trans (by
      rw [abs_one, abs_of_nonneg (mul_nonneg (h₀.le.trans h₁) hz)]
      gcongr))
    (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) hz]))
    (Real.exp_pos _).le (by have := h₀.le.trans (h₁.trans h₂); positivity)

end

end ConstantViscosity
