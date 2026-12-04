module

public import RadialImplosion.MeshGluing
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

@[expose] public section

open Set
open scoped ContDiff

namespace RadialImplosion

theorem mem_affine_mesh_step {start step t : ℝ} {n : ℕ} (hstep : 0 < step)
    (ht : t ∈ Icc start (start + step * (n + 1 : ℕ))) :
    ∃ (i : Fin (n + 1)) (u : ℝ), u ∈ Icc (0 : ℝ) 1 ∧ t = start + step * (i : ℕ) + step * u := by
  let nodes (i : ℕ) := start + step * i
  have hm : Monotone nodes := by
    intro i j hij
    have hcast : (i : ℝ) ≤ j := by exact_mod_cast hij
    change start + step * (i : ℝ) ≤ start + step * (j : ℝ)
    linarith only [mul_le_mul_of_nonneg_left hcast hstep.le]
  have ht' : t ∈ Icc (nodes 0) (nodes (n + 1)) := by simpa [nodes] using ht
  obtain ⟨i, hi, hseg⟩ := mem_mesh_segment hm n ht'
  let u := (t - nodes i) / step
  have hsucc : nodes (i + 1) = nodes i + step := by push_cast [nodes]; ring
  refine ⟨⟨i, hi⟩, u, ⟨div_nonneg (sub_nonneg.mpr hseg.1) hstep.le, (div_le_iff₀ hstep).mpr ?_⟩, ?_⟩
  · rw [hsucc] at hseg
    linarith [hseg.2]
  · change t = nodes i + step * ((t - nodes i) / step)
    rw [mul_comm step, div_mul_cancel₀ _ hstep.ne', add_sub_cancel]

/-- Join trajectories given in a unit time coordinate on each step of a
uniform mesh. The resulting trajectory solves the original ODE in its
own time coordinate and agrees with all the local trajectories. -/
theorem exists_smooth_solution_on_affine_mesh {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E} {start step : ℝ}
    (hstep : 0 < step) {n : ℕ} (z : Fin (n + 1) → ℝ → E)
    (hODE : ∀ (i : Fin (n + 1)) u, u ∈ Icc (0 : ℝ) 1 →
      HasDerivWithinAt (z i) (step • f (start + step * (i : ℕ) + step * u) (z i u)) (Icc 0 1) u)
    (hjoin : ∀ i : Fin n, z i.castSucc 1 = z i.succ 0)
    (hfield : ∀ (i : Fin (n + 1)) u, u ∈ Icc (0 : ℝ) 1 →
      ContDiffAt ℝ ∞ (Function.uncurry f) (start + step * (i : ℕ) + step * u, z i u)) :
    ∃ y : ℝ → E,
      (∀ (i : Fin (n + 1)) u, u ∈ Icc (0 : ℝ) 1 → y (start + step * (i : ℕ) + step * u) = z i u) ∧
      ContDiffOn ℝ ∞ y (Icc start (start + step * (n + 1 : ℕ))) ∧
      ∀ t ∈ Icc start (start + step * (n + 1 : ℕ)),
        HasDerivWithinAt y (f t (y t)) (Icc start (start + step * (n + 1 : ℕ))) t := by
  let nodes (i : ℕ) := start + step * i
  let time (i : ℕ) (t : ℝ) := (t - nodes i) / step
  let curves (i : ℕ) (t : ℝ) : E := if hi : i < n + 1 then z ⟨i, hi⟩ (time i t) else 0
  have hmono : StrictMono nodes := by
    intro i j hij
    have hcast : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    change start + step * (i : ℝ) < start + step * (j : ℝ)
    linarith [mul_lt_mul_of_pos_left hcast hstep]
  have hsucc (i : ℕ) : nodes (i + 1) = nodes i + step := by
    simp only [nodes, Nat.cast_add, Nat.cast_one]
    ring
  have htime (i : ℕ) : MapsTo (time i) (Icc (nodes i) (nodes (i + 1))) (Icc 0 1) := by
    intro t ht
    exact ⟨div_nonneg (sub_nonneg.mpr ht.1) hstep.le, (div_le_iff₀ hstep).mpr (by
      rw [hsucc] at ht
      linarith [ht.2])⟩
  have hforward (i : ℕ) (t : ℝ) : nodes i + step * time i t = t := by
    dsimp [time]
    rw [mul_comm step, div_mul_cancel₀ _ hstep.ne']
    ring
  have hback (i : ℕ) (u : ℝ) : time i (nodes i + step * u) = u := by
    dsimp [time]
    rw [add_sub_cancel_left, mul_comm step, mul_div_cancel_right₀ _ hstep.ne']
  have hstepODE (i : ℕ) (hi : i < n + 1) (t : ℝ) (ht : t ∈ Icc (nodes i) (nodes (i + 1))) :
      HasDerivWithinAt (curves i) (f t (curves i t)) (Icc (nodes i) (nodes (i + 1))) t := by
    have hd : HasDerivAt (time i) step⁻¹ t := by
      simpa only [time, one_div, id_eq] using ((hasDerivAt_id t).sub_const (nodes i)).div_const step
    have h := (hODE ⟨i, hi⟩ (time i t) (htime i ht)).scomp t hd.hasDerivWithinAt (htime i)
    have hfwd : start + step * (i : ℝ) + step * time i t = t := hforward i t
    simpa only [hfwd, smul_smul, inv_mul_cancel₀ hstep.ne', one_smul,
      Function.comp_def, curves, dite_eq_left hi] using h
  have hmatch (i : ℕ) (hi : i < n) : curves i (nodes (i + 1)) = curves (i + 1) (nodes (i + 1)) := by
    let k : Fin n := ⟨i, hi⟩
    have h₁ : i < n + 1 := by omega
    have h₂ : i + 1 < n + 1 := by omega
    have ht₁ : time i (nodes (i + 1)) = 1 := by rw [hsucc, ← mul_one step, hback]
    have ht₂ : time (i + 1) (nodes (i + 1)) = 0 := by simp [time]
    have hleft : k.castSucc = (⟨i, h₁⟩ : Fin (n + 1)) := Fin.ext rfl
    have hright : k.succ = (⟨i + 1, h₂⟩ : Fin (n + 1)) := Fin.ext rfl
    simpa only [curves, dite_eq_left h₁, dite_eq_left h₂, ht₁, ht₂, hleft, hright] using hjoin k
  have hreg (i : ℕ) (hi : i < n + 1) (t : ℝ) (ht : t ∈ Icc (nodes i) (nodes (i + 1))) :
      ContDiffAt ℝ ∞ (Function.uncurry f) (t, curves i t) := by
    have hfwd : start + step * (i : ℝ) + step * time i t = t := hforward i t
    simpa only [curves, dite_eq_left hi, hfwd] using hfield ⟨i, hi⟩ (time i t) (htime i ht)
  obtain ⟨y, hy, hSmooth, hDy⟩ := exists_smooth_solution_on_mesh hmono curves n hstepODE hmatch hreg
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i u hu
    have ht : nodes i + step * u ∈ Icc (nodes i) (nodes ((i : ℕ) + 1)) := by
      rw [hsucc]
      constructor
      · linarith [mul_nonneg hstep.le hu.1]
      · linarith [mul_le_mul_of_nonneg_left hu.2 hstep.le]
    simpa only [nodes, curves, dite_eq_left i.isLt, hback] using hy i i.isLt ht
  · simpa [nodes] using hSmooth
  · simpa [nodes] using hDy

end RadialImplosion
