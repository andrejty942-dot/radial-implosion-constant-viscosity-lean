module

public import RadialImplosion.ODESmoothness
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace RadialImplosion

theorem hasDerivWithinAt_Icc_join {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f d : ℝ → E} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : ∀ u ∈ Icc a b, HasDerivWithinAt f (d u) (Icc a b) u)
    (h₂ : ∀ u ∈ Icc b c, HasDerivWithinAt f (d u) (Icc b c) u) :
    ∀ u ∈ Icc a c, HasDerivWithinAt f (d u) (Icc a c) u := by
  intro u hu
  rcases lt_trichotomy u b with hlt | he | hgt
  · apply (h₁ u ⟨hu.1, hlt.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)]
      with v hv hv' using ⟨hv.1, hv'.le⟩
  · subst u
    rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact (h₁ b ⟨hab, le_rfl⟩).union (h₂ b ⟨le_rfl, hbc⟩)
  · apply (h₂ u ⟨hgt.le, hu.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)]
      with v hv hv' using ⟨hv'.le, hv.2⟩

theorem contDiffOn_of_ode_along_graph {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E} {y : ℝ → E} {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I)
    (hODE : ∀ u ∈ I, HasDerivWithinAt y (f u (y u)) I u)
    (hf : ∀ u ∈ I, ContDiffAt ℝ ∞ (Function.uncurry f) (u, y u)) :
    ContDiffOn ℝ ∞ y I := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => simpa only [Nat.cast_zero, contDiffOn_zero] using HasDerivWithinAt.continuousOn hODE
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hI]
    refine ⟨fun u hu => (hODE u hu).differentiableWithinAt, by simp, ?_⟩
    have h : ContDiffOn ℝ n (fun u => f u (y u)) I := by
      intro u hu
      have hp := contDiff_id.contDiffWithinAt.prodMk (ih u hu)
      exact ((hf u hu).of_le (by simp)).comp_contDiffWithinAt u hp
    exact h.congr fun u hu => (hODE u hu).derivWithin (hI u hu)

/-- An exact match at each node gives one flow over the entire finite mesh. -/
theorem exists_solution_on_mesh {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {nodes : ℕ → ℝ} (hnodes : Monotone nodes) (curves : ℕ → ℝ → E)
    (n : ℕ) (hODE : ∀ i < n + 1, ∀ t ∈ Icc (nodes i) (nodes (i + 1)),
      HasDerivWithinAt (curves i) (f t (curves i t)) (Icc (nodes i) (nodes (i + 1))) t)
    (hmatch : ∀ i < n, curves i (nodes (i + 1)) = curves (i + 1) (nodes (i + 1))) :
    ∃ y : ℝ → E, (∀ i < n + 1, EqOn y (curves i) (Icc (nodes i) (nodes (i + 1)))) ∧
      ∀ t ∈ Icc (nodes 0) (nodes (n + 1)),
        HasDerivWithinAt y (f t (y t)) (Icc (nodes 0) (nodes (n + 1))) t := by
  classical
  induction n with
  | zero =>
    refine ⟨curves 0, fun i hi => ?_, hODE 0 (by norm_num)⟩
    obtain rfl : i = 0 := by omega
    exact fun _ _ => rfl
  | succ n ih =>
    obtain ⟨y, hy, hDy⟩ := ih (fun i hi => hODE i (by omega)) (fun i hi => hmatch i (by omega))
    let a := nodes 0
    let b := nodes (n + 1)
    let c := nodes (n + 1 + 1)
    let g : ℝ → E := fun t => if t ≤ b then y t else curves (n + 1) t
    have hab : a ≤ b := hnodes (by omega)
    have hbc : b ≤ c := hnodes (by omega)
    have hbEq : y b = curves (n + 1) b := by
      calc
        y b = curves n b := hy n (by omega) ⟨hnodes (by omega), le_rfl⟩
        _ = _ := hmatch n (by omega)
    have hL : EqOn g y (Icc a b) := fun t ht => ite_eq_left ht.2
    have hR : EqOn g (curves (n + 1)) (Icc b c) := by
      intro t ht
      by_cases h : t ≤ b
      · have he : t = b := le_antisymm h ht.1
        rw [he]
        simpa only [g, ite_eq_left le_rfl] using hbEq
      · exact ite_eq_right h
    refine ⟨g, ?_, hasDerivWithinAt_Icc_join hab hbc ?_ ?_⟩
    · intro i hi
      by_cases h : i < n + 1
      · intro t ht
        exact (hL ⟨(hnodes (Nat.zero_le i)).trans ht.1, ht.2.trans (hnodes (by omega))⟩).trans (hy i h ht)
      · obtain rfl : i = n + 1 := by omega
        exact hR
    · intro t ht
      rw [hL ht]
      exact (hDy t ht).congr_of_mem (fun _ hu => hL hu) ht
    · intro t ht
      rw [hR ht]
      exact (hODE (n + 1) (by omega) t ht).congr_of_mem (fun _ hu => hR hu) ht

theorem mem_mesh_segment {nodes : ℕ → ℝ} (hnodes : Monotone nodes)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (nodes 0) (nodes (n + 1))) :
    ∃ i < n + 1, t ∈ Icc (nodes i) (nodes (i + 1)) := by
  induction n with
  | zero => exact ⟨0, by norm_num, ht⟩
  | succ n ih =>
    have hab : nodes 0 ≤ nodes (n + 1) := hnodes (by omega)
    have hbc : nodes (n + 1) ≤ nodes (n + 1 + 1) := hnodes (by omega)
    rw [← Icc_union_Icc_eq_Icc hab hbc] at ht
    rcases ht with ht | ht
    · obtain ⟨i, hi, hseg⟩ := ih ht
      exact ⟨i, by omega, hseg⟩
    · exact ⟨n + 1, by omega, ht⟩

theorem exists_smooth_solution_on_mesh {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {nodes : ℕ → ℝ} (hnodes : StrictMono nodes) (curves : ℕ → ℝ → E)
    (n : ℕ) (hODE : ∀ i < n + 1, ∀ t ∈ Icc (nodes i) (nodes (i + 1)),
      HasDerivWithinAt (curves i) (f t (curves i t)) (Icc (nodes i) (nodes (i + 1))) t)
    (hmatch : ∀ i < n, curves i (nodes (i + 1)) = curves (i + 1) (nodes (i + 1)))
    (hfield : ∀ i < n + 1, ∀ t ∈ Icc (nodes i) (nodes (i + 1)),
      ContDiffAt ℝ ∞ (Function.uncurry f) (t, curves i t)) :
    ∃ y : ℝ → E, (∀ i < n + 1, EqOn y (curves i) (Icc (nodes i) (nodes (i + 1)))) ∧
      ContDiffOn ℝ ∞ y (Icc (nodes 0) (nodes (n + 1))) ∧
      ∀ t ∈ Icc (nodes 0) (nodes (n + 1)),
        HasDerivWithinAt y (f t (y t)) (Icc (nodes 0) (nodes (n + 1))) t := by
  obtain ⟨y, hy, hDy⟩ := exists_solution_on_mesh hnodes.monotone curves n hODE hmatch
  have hI := uniqueDiffOn_Icc (hnodes (show 0 < n + 1 by omega))
  refine ⟨y, hy, contDiffOn_of_ode_along_graph hI hDy ?_, hDy⟩
  intro t ht
  obtain ⟨i, hi, hseg⟩ := mem_mesh_segment hnodes.monotone n ht
  rw [hy i hi hseg]
  exact hfield i hi t hseg

end RadialImplosion
