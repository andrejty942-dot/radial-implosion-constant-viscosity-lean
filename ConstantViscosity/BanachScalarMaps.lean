import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

open MeasureTheory Metric Set
open scoped ContDiff

namespace ConstantViscosity

noncomputable section

def extendInterval {H : ℝ} (hH : 0 ≤ H) (w : C(Icc (0 : ℝ) H, ℝ)) : ℝ → ℝ :=
  w ∘ projIcc 0 H hH

theorem extendInterval_continuous {H : ℝ} (hH : 0 ≤ H) (w : C(Icc (0 : ℝ) H, ℝ)) :
    Continuous (extendInterval hH w) :=
  w.continuous.comp continuous_projIcc

/-- Indefinite integration from zero, bounded by the interval length. -/
def intervalPrimitive {H : ℝ} (hH : 0 ≤ H) : C(Icc (0 : ℝ) H, ℝ) →L[ℝ] C(Icc (0 : ℝ) H, ℝ) :=
  let P (w : C(Icc (0 : ℝ) H, ℝ)) : C(Icc (0 : ℝ) H, ℝ) := by
    let f := extendInterval hH w
    have hf := extendInterval_continuous hH w
    have hcont : Continuous (fun s : ℝ => ∫ z in (0 : ℝ)..s, f z) :=
      continuous_iff_continuousAt.mpr fun s =>
        (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 s)
          hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).continuousAt
    exact ⟨fun s => ∫ z in (0 : ℝ)..(s : ℝ), f z, hcont.comp continuous_subtype_val⟩
  let L : C(Icc (0 : ℝ) H, ℝ) →ₗ[ℝ] C(Icc (0 : ℝ) H, ℝ) := {
    toFun := P
    map_add' := fun v w => by
      ext s
      change (∫ z in (0 : ℝ)..(s : ℝ), extendInterval hH v z + extendInterval hH w z) = _
      exact intervalIntegral.integral_add ((extendInterval_continuous hH v).intervalIntegrable _ _)
        ((extendInterval_continuous hH w).intervalIntegrable _ _)
    map_smul' := fun c w => by
      ext s
      change (∫ z in (0 : ℝ)..(s : ℝ), c * extendInterval hH w z) =
        c * ∫ z in (0 : ℝ)..(s : ℝ), extendInterval hH w z
      exact intervalIntegral.integral_const_mul c _ }
  L.mkContinuous H fun w => by
    apply (ContinuousMap.norm_le _ (mul_nonneg hH (norm_nonneg _))).2
    intro s
    change ‖∫ z in (0 : ℝ)..(s : ℝ), extendInterval hH w z‖ ≤ _
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := (s : ℝ)) (f := extendInterval hH w) (C := ‖w‖)
      (fun z _ => w.norm_coe_le_norm (projIcc 0 H hH z))
    rw [sub_zero, abs_of_nonneg s.2.1, mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_right s.2.2 (norm_nonneg _))

@[simp]
theorem intervalPrimitive_apply {H : ℝ} (hH : 0 ≤ H)
    (w : C(Icc (0 : ℝ) H, ℝ)) (s : Icc (0 : ℝ) H) :
    intervalPrimitive hH w s = ∫ z in (0 : ℝ)..(s : ℝ), extendInterval hH w z := rfl

theorem isUnit_of_pointwise_nonzero {K : Type*} [TopologicalSpace K] {d : C(K, ℝ)}
    (hd : ∀ s, d s ≠ 0) : IsUnit d := by
  let dinv : C(K, ℝ) := ⟨fun s => (d s)⁻¹, d.continuous.inv₀ hd⟩
  refine ⟨⟨d, dinv, ?_, ?_⟩, rfl⟩
  · ext s
    change d s * (d s)⁻¹ = 1
    exact mul_inv_cancel₀ (hd s)
  · ext s
    change (d s)⁻¹ * d s = 1
    exact inv_mul_cancel₀ (hd s)

theorem ringInverse_apply {K : Type*} [TopologicalSpace K] {d : C(K, ℝ)} (hd : IsUnit d) (s : K) :
    Ring.inverse d s = (d s)⁻¹ := by
  obtain ⟨u, rfl⟩ := hd
  rw [Ring.inverse_unit]
  have h := congrArg (fun f : C(K, ℝ) => f s) u.inv_val
  change (↑u⁻¹ : C(K, ℝ)) s * (↑u : C(K, ℝ)) s = 1 at h
  have hn : (↑u : C(K, ℝ)) s ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h
    norm_num at h
  calc
    (↑u⁻¹ : C(K, ℝ)) s = 1 / (↑u : C(K, ℝ)) s := (eq_div_iff hn).2 h
    _ = _ := one_div _

theorem normedExp_apply {K : Type*} [TopologicalSpace K] [CompactSpace K] (f : C(K, ℝ)) (s : K) :
    NormedSpace.exp f s = Real.exp (f s) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ s) (continuous_eval_const s) f

theorem normedExp_smooth {K : Type*} [TopologicalSpace K] [CompactSpace K] :
    ContDiff ℝ ∞ (NormedSpace.exp : C(K, ℝ) → C(K, ℝ)) :=
  contDiff_iff_contDiffAt.2 fun f => (NormedSpace.exp_analytic (𝕂 := ℝ) f).contDiffAt

end

end ConstantViscosity
