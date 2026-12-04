module

public import RadialImplosion.FlowTube

@[expose] public section

open Set Metric
open scoped NNReal

namespace RadialImplosion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A full-step Picard existence result on `[0,1]`.  Mathlib's Picard--Lindelöf
iteration permits arbitrary Lipschitz constants: its iterates become contracting.
The solution remains in the larger closed ball, provided the speed bound and
Lipschitz bound leave enough room around the initial ball. -/
theorem exists_solution_on_unit_interval
    {f : ℝ → E → E} {y₀ : E} {a r L K : ℝ≥0}
    (hf : IsPicardLindelof f
      (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Icc (0 : ℝ) 1) y₀ a r L K) :
    ∃ y : ℝ → E, y 0 = y₀ ∧
      ContinuousOn y (Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        y t = ODE.picard f 0 y₀ y t ∧ y t ∈ closedBall y₀ a := by
  let t₀ : Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have hx : y₀ ∈ closedBall y₀ r := by simp
  obtain ⟨β, hβ⟩ := ODE.FunSpace.exists_isFixedPt_next hf hx
  have hβeq : ODE.FunSpace.next hf hx β = β := hβ
  let y : ℝ → E := β.compProj
  have hy0 : y 0 = y₀ := by
    change β.compProj 0 = y₀
    rw [ODE.FunSpace.compProj_of_mem (t := 0) (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1)]
    have hfix : ODE.FunSpace.next hf hx β t₀ = β t₀ :=
      congrArg (fun γ : ODE.FunSpace t₀ y₀ r L => γ t₀) hβeq
    rw [ODE.FunSpace.next_apply₀] at hfix
    exact hfix.symm
  refine ⟨y, hy0, β.continuous_compProj.continuousOn, fun t ht ↦ ?_⟩
  have hβt : ODE.FunSpace.next hf hx β ⟨t, ht⟩ = β ⟨t, ht⟩ :=
    congrArg (fun γ : ODE.FunSpace t₀ y₀ r L => γ ⟨t, ht⟩) hβeq
  have heq : β ⟨t, ht⟩ = ODE.picard f 0 y₀ y t := by
    calc
      β ⟨t, ht⟩ = ODE.FunSpace.next hf hx β ⟨t, ht⟩ := hβt.symm
      _ = ODE.picard f 0 y₀ (β.compProj) t := by
        simp [ODE.FunSpace.next_apply]
  constructor
  · change β.compProj t = ODE.picard f 0 y₀ y t
    rw [ODE.FunSpace.compProj_of_mem ht]
    exact heq
  · exact ODE.FunSpace.compProj_mem_closedBall β hf.mul_max_le

/-- The full-step solution lies in the checked open tube when the Picard
inclusion from `FlowTube` holds for every curve in that tube. -/
theorem exists_solution_in_tube
    {f : ℝ → E → E} {y₀ : E} {a r L K : ℝ≥0} {B V : Set E}
    (hf : IsPicardLindelof f
      (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Icc (0 : ℝ) 1) y₀ a r L K)
    (hball : closedBall y₀ a ⊆ B)
    (hVconv : Convex ℝ V) (hVclosed : IsClosed V)
    (hflowcont : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ B))
    (hfield : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ B, f t z ∈ V)
    (hpush : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ V, y₀ + t • v ∈ interior B) :
    ∃ y : ℝ → E, y 0 = y₀ ∧ ContinuousOn y (Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, y t = ODE.picard f 0 y₀ y t) ∧
      MapsTo y (Icc (0 : ℝ) 1) (interior B) := by
  obtain ⟨y, hy0, hycont, hy⟩ := exists_solution_on_unit_interval hf
  have hyB : MapsTo y (Icc (0 : ℝ) 1) B := fun t ht => hball (hy t ht).2
  have hpicard := picard_maps_tube
    (f := f) (y := y) (y₀ := y₀) (B := B) (K := V)
    hflowcont hycont hyB hVconv hVclosed hfield hpush
  have hyInterior : MapsTo y (Icc (0 : ℝ) 1) (interior B) := by
    intro t ht
    rw [(hy t ht).1]
    exact hpicard.2 ht
  exact ⟨y, hy0, hycont, (fun t ht => (hy t ht).1), hyInterior⟩

/-- A nonexpansive projection extends the field off the tube. The checked
Picard inclusion then places the full solution back inside the tube, where
the projection fixes it. This avoids requiring a large ball inside the tube. -/
theorem exists_solution_of_tube_projection
    {f : ℝ → E → E} {y₀ : E} {L K : ℝ≥0} {B V : Set E} {P : E → E}
    (hP : LipschitzWith 1 P) (hPB : ∀ x, P x ∈ B)
    (hfix : ∀ x ∈ B, P x = x)
    (hVconv : Convex ℝ V) (hVclosed : IsClosed V)
    (hcont : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ B))
    (hLip : ∀ u ∈ Icc (0 : ℝ) 1, LipschitzOnWith K (f u) B)
    (hNorm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z ∈ B, ‖f u z‖ ≤ L)
    (hfield : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z ∈ B, f u z ∈ V)
    (hpush : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ V, y₀ + u • v ∈ interior B) :
    ∃ y : ℝ → E, y 0 = y₀ ∧ MapsTo y (Icc (0 : ℝ) 1) (interior B) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (f u (y u)) (Icc 0 1) u := by
  let g : ℝ → E → E := fun u z => f u (P z)
  have hgCont : ContinuousOn (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ (univ : Set E)) := by
    have hc : Continuous (fun p : ℝ × E => (p.1, P p.2)) :=
      continuous_fst.prodMk (hP.continuous.comp continuous_snd)
    exact hcont.comp hc.continuousOn (fun p hp => ⟨hp.1, hPB p.2⟩)
  have hg : IsPicardLindelof g
      (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Icc (0 : ℝ) 1) y₀ L 0 L K := by
    constructor
    · intro u hu
      have hmap : MapsTo P (closedBall y₀ L) B := fun z _ => hPB z
      simpa only [mul_one, g, Function.comp_def] using
        (hLip u hu).comp hP.lipschitzOnWith hmap
    · intro z _
      have hpair : Continuous (fun u : ℝ => (u, z)) := continuous_id.prodMk continuous_const
      change ContinuousOn ((Function.uncurry g) ∘ (fun u : ℝ => (u, z))) (Icc 0 1)
      exact hgCont.comp hpair.continuousOn (fun _ hu => ⟨hu, mem_univ _⟩)
    · exact fun u hu z _ => hNorm u hu (P z) (hPB z)
    · simp
  obtain ⟨y, hy₀, hycont, hy⟩ := exists_solution_on_unit_interval hg
  have hpicard := picard_maps_tube (y := P ∘ y) (y₀ := y₀) hcont
    (hP.continuous.comp_continuousOn hycont) (fun t _ => hPB (y t))
    hVconv hVclosed hfield hpush
  have hyB : MapsTo y (Icc (0 : ℝ) 1) (interior B) := by
    intro u hu
    rw [(hy u hu).1]
    exact hpicard.2 hu
  refine ⟨y, hy₀, hyB, ?_⟩
  intro u hu
  have hd := ODE.hasDerivWithinAt_picard_Icc
    (by simp : (0 : ℝ) ∈ Icc 0 1) hgCont hycont (fun _ _ => mem_univ _) y₀ hu
  have hd' := hd.congr_of_mem (fun v hv => (hy v hv).1) hu
  simpa only [g, hfix (y u) (interior_subset (hyB hu))] using hd'

end RadialImplosion
