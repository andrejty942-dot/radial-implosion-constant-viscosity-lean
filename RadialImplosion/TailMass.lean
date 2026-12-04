module

public import RadialImplosion.Profile
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set

namespace RadialImplosion

noncomputable section

def tailSpeed (B : ℝ) (w : ℝ → ℝ) (s : ℝ) : ℝ := B + ∫ z in 0..s, w z

def tailMassDenominator (θ : ℝ) (ψ : ℝ → ℝ) (s : ℝ) : ℝ := 1 + s * ψ s / b θ

def tailLogDensity (θ logA : ℝ) (ψ : ℝ → ℝ) (s : ℝ) : ℝ :=
  logA + (3 - beta θ) * (∫ z in 0..s, ψ z / tailMassDenominator θ ψ z) -
    Real.log (tailMassDenominator θ ψ s)

@[simp] theorem tailSpeed_zero (B : ℝ) (w : ℝ → ℝ) : tailSpeed B w 0 = B := by
  simp [tailSpeed]

@[simp] theorem tailLogDensity_zero (θ logA : ℝ) (ψ : ℝ → ℝ) : tailLogDensity θ logA ψ 0 = logA := by
  simp [tailLogDensity, tailMassDenominator]

theorem tailSpeed_hasDerivAt {B s : ℝ} {w : ℝ → ℝ} (hw : Continuous w) :
    HasDerivAt (tailSpeed B w) (w s) s :=
  (intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 s)
    hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt).const_add B

/-- The mass reconstruction in §2 solves the tail mass equation with the
prescribed logarithmic density at zero. -/
theorem tailLogDensity_hasDerivAt {θ logA s : ℝ} {ψ : ℝ → ℝ} {w : ℝ}
    (hs : 0 ≤ s) (hψ : Continuous ψ) (hb : b θ ≠ 0)
    (hD : ∀ z ∈ Icc 0 s, tailMassDenominator θ ψ z ≠ 0)
    (hw : HasDerivAt ψ w s) :
    HasDerivAt (tailLogDensity θ logA ψ) (tailF θ s (ψ s) w) s := by
  let d := tailMassDenominator θ ψ
  let g := fun z => ψ z / d z
  have hds : d s ≠ 0 := hD s ⟨hs, le_rfl⟩
  have hc : Continuous d := by
    unfold d tailMassDenominator
    exact continuous_const.add ((continuous_id.mul hψ).div_const _)
  have hg : ContinuousAt g s := hψ.continuousAt.div hc.continuousAt hds
  have hgContinuous : ContinuousOn g (Icc 0 s) := hψ.continuousOn.div hc.continuousOn hD
  have hgInt : IntervalIntegrable g volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
    exact (hgContinuous.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hgMeas : Measurable g := hψ.measurable.div hc.measurable
  have hi := intervalIntegral.integral_hasDerivAt_right hgInt
    hgMeas.stronglyMeasurable.stronglyMeasurableAtFilter hg
  have hd : HasDerivAt d ((ψ s + s * w) / b θ) s := by
    change HasDerivAt (fun z => 1 + z * ψ z / b θ) _ s
    simpa only [Pi.mul_apply, id_eq, one_mul] using
      ((((hasDerivAt_id s).mul hw).div_const (b θ)).const_add 1)
  have hlog := (Real.hasDerivAt_log hds).comp s hd
  apply (((hi.const_mul (3 - beta θ)).const_add logA).sub hlog).congr_deriv
  change (3 - beta θ) * (ψ s / d s) - (d s)⁻¹ * ((ψ s + s * w) / b θ) = tailF θ s (ψ s) w
  change _ = ((2 - sigma θ - beta θ) * ψ s - s * w / b θ) / d s
  have hσ : sigma θ = (b θ)⁻¹ - 1 := by
    unfold sigma
    field_simp [hb]
  rw [hσ]
  field_simp [hds, hb]
  ring

end

end RadialImplosion
