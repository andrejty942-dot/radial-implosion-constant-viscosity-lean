import ConstantViscosity.TailStart
import ConstantViscosity.BanachScalarMaps

open Filter MeasureTheory Metric RadialImplosion Set
open scoped ContDiff Topology

namespace ConstantViscosity

noncomputable section

abbrev TailFunctions := C(Icc (0 : ℝ) tailH, ℝ)

def tailExtend (w : TailFunctions) : ℝ → ℝ := w ∘ projIcc 0 tailH tailH_pos.le

@[simp]
theorem tailExtend_apply_of_mem (w : TailFunctions) {s : ℝ} (hs : s ∈ Icc 0 tailH) :
    tailExtend w s = w ⟨s, hs⟩ := by
  simp [tailExtend, projIcc_of_mem _ hs]

theorem tailExtend_continuous (w : TailFunctions) : Continuous (tailExtend w) :=
  w.continuous.comp continuous_projIcc

abbrev tailPrimitive : TailFunctions →L[ℝ] TailFunctions := intervalPrimitive tailH_pos.le

@[simp]
theorem tailPrimitive_apply (w : TailFunctions) (s : Icc (0 : ℝ) tailH) :
    tailPrimitive w s = ∫ z in (0 : ℝ)..(s : ℝ), tailExtend w z := rfl

private theorem integrable_tailKernel_term {κ : ℝ} (hκ : 0 < κ) (w : TailFunctions) (s : ℝ) :
    IntegrableOn (fun z : ℝ => Real.exp (-κ * z) * tailExtend w (s / (1 + s * z))) (Ioi 0) := by
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hκ) 0).mul_const ‖w‖).mono'
  · apply Measurable.aestronglyMeasurable
    exact (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
      ((tailExtend_continuous w).measurable.comp
        (measurable_const.div (measurable_const.add (measurable_const.mul measurable_id))))
  · refine Eventually.of_forall fun z => ?_
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) (Real.exp_pos _).le

/-- The kernel in Lemma 3 is a bounded linear operator for each positive stiffness. -/
def tailKernelLinear {κ : ℝ} (hκ : 0 < κ) : TailFunctions →L[ℝ] TailFunctions :=
  let L : TailFunctions →ₗ[ℝ] TailFunctions := {
    toFun := tailKernelMap tailH_pos.le hκ
    map_add' := fun v w => by
      ext s
      change tailKernel κ (tailExtend (v + w)) s =
        tailKernel κ (tailExtend v) s + tailKernel κ (tailExtend w) s
      unfold tailKernel
      rw [← mul_add, ← integral_add (integrable_tailKernel_term hκ v s)
        (integrable_tailKernel_term hκ w s)]
      congr 1
      apply integral_congr_ae
      filter_upwards with z
      change Real.exp (-κ * z) * (tailExtend v _ + tailExtend w _) = _
      rw [mul_add]
    map_smul' := fun c w => by
      ext s
      change tailKernel κ (tailExtend (c • w)) s = c * tailKernel κ (tailExtend w) s
      unfold tailKernel
      have he (z : ℝ) : Real.exp (-κ * z) * tailExtend (c • w) (s / (1 + s * z)) =
          c * (Real.exp (-κ * z) * tailExtend w (s / (1 + s * z))) := by
        change _ * (c * tailExtend w (s / (1 + s * z))) = _
        ring
      simp_rw [he, integral_const_mul]
      ring }
  L.mkContinuous 1 fun w => by
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro s
    rw [one_mul, Real.norm_eq_abs]
    exact tail_kernel_bound hκ s.2 fun x _ => by
      rw [← Real.norm_eq_abs]
      exact w.norm_coe_le_norm _

@[simp]
theorem tailKernelLinear_eq {κ : ℝ} (hκ : 0 < κ) (w : TailFunctions) :
    tailKernelLinear hκ w = tailKernelMap tailH_pos.le hκ w := rfl

end

end ConstantViscosity
