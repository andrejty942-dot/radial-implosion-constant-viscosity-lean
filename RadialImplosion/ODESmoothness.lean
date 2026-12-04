module

public import Mathlib.Analysis.ODE.PicardLindelof

@[expose] public section

open Set
open scoped Nat NNReal Topology

namespace RadialImplosion

/-- If a solution has derivative `f (t, y t)` and the vector field is smooth
on the open time strip, then the solution is smooth on the open interval.
The proof applies Mathlib's ODE smoothness theorem on compact subintervals. -/
theorem contDiffOn_solution_Ioo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} {f : ℝ → E → E} {y : ℝ → E}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (Ioo a b ×ˢ (univ : Set E)))
    (hy : ∀ t ∈ Ioo a b, HasDerivAt y (f t (y t)) t) :
    ContDiffOn ℝ (⊤ : ℕ∞) y (Ioo a b) := by
  rw [isOpen_Ioo.contDiffOn_iff]
  intro t ht
  let c := (a + t) / 2
  let d := (b + t) / 2
  have hct : c < t := by dsimp [c]; linarith [ht.1]
  have htd : t < d := by dsimp [d]; linarith [ht.2]
  have hsub : Icc c d ⊆ Ioo a b := by
    intro s hs
    constructor
    · calc
        a < c := by dsimp [c]; linarith [ht.1]
        _ ≤ s := hs.1
    · calc
        s ≤ d := hs.2
        _ < b := by dsimp [d]; linarith [ht.2]
  have hf' : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (Icc c d ×ˢ (univ : Set E)) :=
    hf.mono (prod_subset_prod_left hsub)
  have hlocal : ContDiffOn ℝ (⊤ : ℕ∞) y (Icc c d) :=
    ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt
      (f := f) (α := y) (tmin := c) (tmax := d) (u := (univ : Set E))
      hf' (fun s hs => (hy s (hsub hs)).hasDerivWithinAt)
      (by intro s hs; simp)
  exact (hlocal t ⟨hct.le, htd.le⟩).contDiffAt (Icc_mem_nhds hct htd)

end RadialImplosion
