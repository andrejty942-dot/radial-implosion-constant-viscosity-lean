module

public import RadialImplosion.MassFlux
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Metric Set
open scoped ContDiff

namespace RadialImplosion

/-- A smooth nonnegative radial bump, normalized against spherical area
and supported between two positive radii. -/
theorem exists_normalized_annular_mass_bump {rInner rOuter : ℝ}
    (hi : 0 < rInner) (hRadii : rInner < rOuter) :
    ∃ η : ℝ → ℝ,
      ContDiff ℝ ∞ η ∧ (∀ r, 0 ≤ η r) ∧
      (∀ r, r ≤ rInner ∨ rOuter ≤ r → η r = 0) ∧
      ∀ anchor ≤ rInner, (∫ r in anchor..rOuter, shellArea r * η r) = 1 := by
  let center := (rInner + rOuter) / 2
  let radius := (rOuter - rInner) / 2
  have hRadius : 0 < radius := by dsimp [radius]; linarith
  let bump : ContDiffBump center := ⟨radius / 2, radius, by linarith, by linarith⟩
  have hSupport : Function.support (bump : ℝ → ℝ) = Ioo rInner rOuter := by
    rw [bump.support_eq]
    ext r
    change r ∈ ball center radius ↔ r ∈ Ioo rInner rOuter
    rw [mem_ball, Real.dist_eq, abs_lt, mem_Ioo]
    dsimp [center, radius]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  let weighted := fun r => shellArea r * bump r
  have hArea : Continuous shellArea := by unfold shellArea; fun_prop
  have hSmooth : ContDiff ℝ ∞ (bump : ℝ → ℝ) := bump.contDiff
  have hWeighted : Continuous weighted := hArea.mul hSmooth.continuous
  let normalization := ∫ r in rInner..rOuter, weighted r
  have hNorm : 0 < normalization := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      (hWeighted.intervalIntegrable _ _) _ hRadii
    intro r hr
    have hm : r ∈ Function.support (bump : ℝ → ℝ) := by rw [hSupport]; exact hr
    have hNonzero : bump r ≠ 0 := Function.mem_support.mp hm
    exact mul_pos (shellArea_pos (hi.trans hr.1)) (lt_of_le_of_ne bump.nonneg hNonzero.symm)
  let η := fun r => bump r / normalization
  have hZero (r : ℝ) (hr : r ≤ rInner ∨ rOuter ≤ r) : bump r = 0 := by
    by_contra h
    have hm := Function.mem_support.mpr h
    rw [hSupport] at hm
    exact hr.elim (fun hi' => (not_lt_of_ge hi') hm.1) (fun ho => (not_lt_of_ge ho) hm.2)
  refine ⟨η, hSmooth.div_const _, fun r => div_nonneg bump.nonneg hNorm.le,
    fun r hr => by simp [η, hZero r hr], ?_⟩
  intro anchor ha
  have hWeightedFormula :
      (fun r => shellArea r * η r) = fun r => weighted r * normalization⁻¹ := by
    funext r
    simp only [η, weighted, div_eq_mul_inv]
    ring
  rw [hWeightedFormula, intervalIntegral.integral_mul_const]
  have hBefore : (∫ r in anchor..rInner, weighted r) = 0 := by
    calc
      _ = ∫ _r in anchor..rInner, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le ha] at hr
        simp [weighted, hZero r (Or.inl hr.2)]
      _ = _ := by simp
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hWeighted.intervalIntegrable anchor rInner) (hWeighted.intervalIntegrable rInner rOuter),
    hBefore, zero_add]
  exact mul_inv_cancel₀ hNorm.ne'

/-- The two disjoint cutoffs for the enclosed-mass localization. -/
theorem exists_enclosed_mass_cutoffs {rInner rShell rOuter : ℝ}
    (hInner : 0 < rInner) (hShell : rInner < rShell) (hOuter : rShell < rOuter) :
    ∃ χ η : ℝ → ℝ,
      ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ η ∧
      (∀ r, χ r ∈ Icc (0 : ℝ) 1) ∧ (∀ r, 0 ≤ η r) ∧
      (∀ r ≤ rInner, χ r = 1 ∧ η r = 0) ∧
      (∀ r ≥ rOuter, χ r = 0 ∧ η r = 0) ∧
      (∀ r, χ r * η r = 0) ∧
      ∀ anchor ≤ rInner, (∫ r in anchor..rOuter, shellArea r * η r) = 1 := by
  obtain ⟨η, hη, hNonneg, hηZero, hNorm⟩ :=
    exists_normalized_annular_mass_bump (hInner.trans hShell) hOuter
  let χ := fun r : ℝ => Real.smoothTransition ((rShell - r) / (rShell - rInner))
  have hDenom : 0 < rShell - rInner := sub_pos.mpr hShell
  have hχ : ContDiff ℝ ∞ χ := by
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hχOne (r : ℝ) (hr : r ≤ rInner) : χ r = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hDenom).mpr (by linarith))
  have hχZero (r : ℝ) (hr : rShell ≤ r) : χ r = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hDenom.le)
  refine ⟨χ, η, hχ, hη, ?_, hNonneg, ?_, ?_, ?_, ?_⟩
  · intro r
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro r hr
    exact ⟨hχOne r hr, hηZero r (Or.inl (hr.trans hShell.le))⟩
  · intro r hr
    exact ⟨hχZero r (hOuter.le.trans hr), hηZero r (Or.inr hr)⟩
  · intro r
    by_cases hr : r ≤ rShell
    · rw [hηZero r (Or.inl hr), mul_zero]
    · rw [hχZero r (le_of_not_ge hr), zero_mul]
  · intro anchor ha
    exact hNorm anchor (ha.trans hShell.le)

end RadialImplosion
