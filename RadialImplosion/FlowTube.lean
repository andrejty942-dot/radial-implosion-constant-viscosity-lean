module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.ODE.PicardLindelof

@[expose] public section

open Set MeasureTheory

namespace RadialImplosion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The Picard inclusion of Appendix C on the normalized interval `[0,1]`.
The vector field `f` includes the step size, and `K` is its closed convex enclosure.
Every continuous curve in the tube has a continuous Picard image in its interior. -/
theorem picard_maps_tube {f : ℝ → E → E} {y : ℝ → E} {y₀ : E} {B K : Set E}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 1 ×ˢ B))
    (hy : ContinuousOn y (Icc 0 1)) (hyB : MapsTo y (Icc 0 1) B)
    (hK : Convex ℝ K) (hclosed : IsClosed K)
    (hfield : ∀ t ∈ Icc 0 1, ∀ z ∈ B, f t z ∈ K)
    (hpush : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ K, y₀ + t • v ∈ interior B) :
    ContinuousOn (ODE.picard f 0 y₀ y) (Icc 0 1) ∧
      MapsTo (ODE.picard f 0 y₀ y) (Icc 0 1) (interior B) := by
  let g : ℝ → E := fun u ↦ f u (y u)
  have hg : ContinuousOn g (Icc 0 1) := ODE.continuousOn_comp hf hy hyB
  have hint : IntegrableOn g (Icc 0 1) := hg.integrableOn_compact isCompact_Icc
  constructor
  · apply (continuousOn_const.add (intervalIntegral.continuousOn_primitive hint)).congr
    intro t ht
    change y₀ + (∫ u in (0 : ℝ)..t, g u) = y₀ + ∫ u in Ioc (0 : ℝ) t, g u
    rw [intervalIntegral.integral_of_le ht.1]
  · intro t ht
    by_cases hz : t = 0
    · subst t
      simpa using hpush 0 ht (g 0) (hfield 0 ht (y 0) (hyB ht))
    have hp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
    have hsub : Ioc (0 : ℝ) t ⊆ Icc 0 1 :=
      fun _ h ↦ ⟨h.1.le, h.2.trans ht.2⟩
    have hmem : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) t)), g u ∈ K :=
      (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hfield u (hsub hu) (y u) (hyB (hsub hu))
    have havg : (⨍ u in Ioc (0 : ℝ) t, g u) ∈ K :=
      hK.set_average_mem hclosed (by simp [Real.volume_Ioc, hp]) (by simp)
        hmem (hint.mono_set hsub)
    have hsmul : t • (⨍ u in Ioc (0 : ℝ) t, g u) = ∫ u in (0 : ℝ)..t, g u := by
      rw [setAverage_eq, Real.volume_real_Ioc_of_le ht.1, sub_zero, smul_inv_smul₀ hz,
        intervalIntegral.integral_of_le ht.1]
    change y₀ + (∫ u in (0 : ℝ)..t, g u) ∈ interior B
    rw [← hsmul]
    exact hpush t ht _ havg

end RadialImplosion
