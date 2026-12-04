module

public import RadialImplosion.MeshGluing

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace RadialImplosion

/-- Agreeing solutions on both sides of a cut solve the same smooth ODE
across the cut. Derivatives and regularity are relative to the indicated
domain, so this also works at an outer endpoint of the domain. -/
theorem exists_smooth_solution_across_cut {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E}
    {y z : ℝ → E} {D : Set ℝ} {c : ℝ}
    (hD : UniqueDiffOn ℝ D) (hmatch : y c = z c)
    (hy : ∀ t ∈ D ∩ Iic c, HasDerivWithinAt y (f t (y t)) (D ∩ Iic c) t)
    (hz : ∀ t ∈ D ∩ Ici c, HasDerivWithinAt z (f t (z t)) (D ∩ Ici c) t)
    (hfy : ∀ t ∈ D ∩ Iic c, ContDiffAt ℝ ∞ (Function.uncurry f) (t, y t))
    (hfz : ∀ t ∈ D ∩ Ici c, ContDiffAt ℝ ∞ (Function.uncurry f) (t, z t)) :
    ∃ u : ℝ → E, EqOn u y (D ∩ Iic c) ∧ EqOn u z (D ∩ Ici c) ∧
      ContDiffOn ℝ ∞ u D ∧ ∀ t ∈ D, HasDerivWithinAt u (f t (u t)) D t := by
  let u (t : ℝ) := if t ≤ c then y t else z t
  have hleft : EqOn u y (D ∩ Iic c) := fun _ ht => ite_eq_left ht.2
  have hright : EqOn u z (D ∩ Ici c) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with he | hlt
    · subst t
      simpa only [u, ite_eq_left le_rfl] using hmatch
    · exact ite_eq_right hlt.not_ge
  have hDy (t : ℝ) (ht : t ∈ D ∩ Iic c) :
      HasDerivWithinAt u (f t (u t)) (D ∩ Iic c) t := by
    rw [hleft ht]
    exact (hy t ht).congr_of_mem (fun _ hs => hleft hs) ht
  have hDz (t : ℝ) (ht : t ∈ D ∩ Ici c) :
      HasDerivWithinAt u (f t (u t)) (D ∩ Ici c) t := by
    rw [hright ht]
    exact (hz t ht).congr_of_mem (fun _ hs => hright hs) ht
  have hODE (t : ℝ) (ht : t ∈ D) : HasDerivWithinAt u (f t (u t)) D t := by
    rcases lt_trichotomy t c with hlt | heq | hgt
    · apply (hDy t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)]
        with s hs hc using ⟨hs, hc.le⟩
    · subst t
      have he : (D ∩ Iic c) ∪ (D ∩ Ici c) = D := by
        rw [← inter_union_distrib_left, Iic_union_Ici, inter_univ]
      rw [← he]
      exact (hDy c ⟨ht, le_rfl⟩).union (hDz c ⟨ht, le_rfl⟩)
    · apply (hDz t ⟨ht, hgt.le⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)]
        with s hs hc using ⟨hs, hc.le⟩
  refine ⟨u, hleft, hright, contDiffOn_of_ode_along_graph hD hODE ?_, hODE⟩
  intro t ht
  rcases le_total t c with hc | hc
  · rw [hleft ⟨ht, hc⟩]
    exact hfy t ⟨ht, hc⟩
  · rw [hright ⟨ht, hc⟩]
    exact hfz t ⟨ht, hc⟩

end RadialImplosion
