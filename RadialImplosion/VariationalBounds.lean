module

public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic

@[expose] public section

open Real Set
open scoped NNReal Topology

namespace RadialImplosion

private theorem gronwallBound_le_exp_mul {δ L M t : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (ht : 0 ≤ t) :
    gronwallBound δ L M t ≤ exp (L * t) * (δ + M * t) := by
  by_cases hL0 : L = 0
  · simp [gronwallBound_K0, hL0]
  · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    rw [gronwallBound_of_K_ne_0 hL0]
    let z := L * t
    have hz : 0 ≤ z := mul_nonneg hL ht
    have hlin : 1 - exp (-z) ≤ z := by
      have h := add_one_le_exp (-z)
      linarith
    have hexp : exp z - 1 ≤ z * exp z := by
      calc
        exp z - 1 = exp z * (1 - exp (-z)) := by
          rw [mul_sub, mul_one, ← exp_add, add_neg_cancel, exp_zero]
        _ ≤ exp z * z := mul_le_mul_of_nonneg_left hlin (exp_nonneg z)
        _ = z * exp z := mul_comm _ _
    have hterm : M / L * (exp z - 1) ≤ M * t * exp z := by
      calc
        M / L * (exp z - 1) ≤ M / L * (z * exp z) :=
          mul_le_mul_of_nonneg_left hexp (div_nonneg hM hLpos.le)
        _ = M * t * exp z := by dsimp [z]; field_simp
    calc
      δ * exp (L * t) + M / L * (exp (L * t) - 1)
          ≤ δ * exp z + M * t * exp z := by simpa [z] using add_le_add_left hterm (δ * exp z)
      _ = exp (L * t) * (δ + M * t) := by ring

/-- Grönwall bound for a linear variational equation with bounded operator and forcing. -/
theorem norm_le_exp_mul_of_variational_ode
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} {p v : ℝ → E} {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hA : ∀ t ∈ Ico (0 : ℝ) 1, ‖A t‖ ≤ L)
    (hp : ∀ t ∈ Ico (0 : ℝ) 1, ‖p t‖ ≤ M)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt v (A t (v t) + p t) (Icc (0 : ℝ) 1) t) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ‖v t‖ ≤ exp (L * t) * (‖v 0‖ + M * t) := by
  have hcont : ContinuousOn v (Icc (0 : ℝ) 1) := HasDerivWithinAt.continuousOn hv
  have hright : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt v (A t (v t) + p t) (Ici t) t := by
    intro t ht
    exact (hv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (a := (0 : ℝ)) (b := 1) (δ := ‖v 0‖) (K := L) (ε := M) hcont hright le_rfl
      (fun t ht => by
        calc
          ‖A t (v t) + p t‖ ≤ ‖A t (v t)‖ + ‖p t‖ := norm_add_le _ _
          _ ≤ ‖A t‖ * ‖v t‖ + M := add_le_add ((A t).le_opNorm _) (hp t ht)
          _ ≤ L * ‖v t‖ + M := add_le_add_left
            (mul_le_mul_of_nonneg_right (hA t ht) (norm_nonneg _)) M)
  intro t ht
  calc
    ‖v t‖ ≤ gronwallBound ‖v 0‖ L M t := by simpa using hgron t ht
    _ ≤ exp (L * t) * (‖v 0‖ + M * t) :=
      gronwallBound_le_exp_mul hL hM ht.1

/-- Exact short trajectories depend on the initial data and on the
perturbation of the field while both stay in the checked tube. -/
theorem dist_short_trajectories_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {K : ℝ≥0} {η : ℝ} (hη : 0 ≤ η)
    {F G : ℝ → E → E} {y z : ℝ → E}
    (hLip : ∀ t ∈ Ico (0 : ℝ) 1, LipschitzOnWith K (F t) U)
    (hFields : ∀ t ∈ Ico (0 : ℝ) 1, ∀ w ∈ U, dist (G t w) (F t w) ≤ η)
    (hyU : MapsTo y (Icc 0 1) U) (hzU : MapsTo z (Icc 0 1) U)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (F t (y t)) (Icc 0 1) t)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z (G t (z t)) (Icc 0 1) t)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    dist (y u) (z u) ≤ Real.exp K * (dist (y 0) (z 0) + η) := by
  have hyR (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt y (F t (y t)) (Ici t) t :=
    (hy t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hzR (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt z (G t (z t)) (Ici t) t :=
    (hz t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have h := dist_le_of_approx_trajectories_ODE_of_mem (s := fun _ => U)
    (δ := dist (y 0) (z 0)) (εf := 0) (εg := η)
    hLip (HasDerivWithinAt.continuousOn hy) hyR (fun _ _ => by simp)
    (fun t ht => hyU (Ico_subset_Icc_self ht))
    (HasDerivWithinAt.continuousOn hz) hzR
    (fun t ht => hFields t ht (z t) (hzU (Ico_subset_Icc_self ht)))
    (fun t ht => hzU (Ico_subset_Icc_self ht)) le_rfl u hu
  rw [zero_add, sub_zero] at h
  have h' := gronwallBound_le_exp_mul (δ := dist (y 0) (z 0)) K.2 hη hu.1
  refine h.trans (h'.trans ?_)
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_of_le_one_right K.2 hu.2))
    (add_le_add le_rfl (mul_le_of_le_one_right hη hu.2))
    (add_nonneg dist_nonneg (mul_nonneg hη hu.1)) (Real.exp_nonneg _)

theorem dist_short_endpoints_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {K : ℝ≥0} {η : ℝ} (hη : 0 ≤ η)
    {F G : ℝ → E → E} {y z : ℝ → E}
    (hLip : ∀ t ∈ Ico (0 : ℝ) 1, LipschitzOnWith K (F t) U)
    (hFields : ∀ t ∈ Ico (0 : ℝ) 1, ∀ w ∈ U, dist (G t w) (F t w) ≤ η)
    (hyU : MapsTo y (Icc 0 1) U) (hzU : MapsTo z (Icc 0 1) U)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (F t (y t)) (Icc 0 1) t)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z (G t (z t)) (Icc 0 1) t) :
    dist (y 1) (z 1) ≤ Real.exp K * (dist (y 0) (z 0) + η) :=
  dist_short_trajectories_le hη hLip hFields hyU hzU hy hz (by simp)

/-- A joint Lipschitz bound on the field controls the endpoints of any
two trajectories starting in the same tube. -/
theorem dist_short_endpoints_of_joint_lipschitz {P E : Type*} [PseudoMetricSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set P} {U : Set E} {K : ℝ≥0}
    {F : P → ℝ → E → E}
    (hF : LipschitzOnWith K (fun x : P × ℝ × E => F x.1 x.2.1 x.2.2)
      (D ×ˢ Icc 0 1 ×ˢ U)) {p q : P} (hp : p ∈ D) (hq : q ∈ D)
    {y z : ℝ → E}
    (hyU : MapsTo y (Icc 0 1) U) (hzU : MapsTo z (Icc 0 1) U)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (F p t (y t)) (Icc 0 1) t)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z (F q t (z t)) (Icc 0 1) t) :
    dist (y 1) (z 1) ≤ Real.exp K * (dist (y 0) (z 0) + K * dist p q) := by
  apply dist_short_endpoints_le (mul_nonneg K.2 dist_nonneg) ?_ ?_ hyU hzU hy hz
  · intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
    have ht' := Ico_subset_Icc_self ht
    simpa [Prod.dist_eq, max_eq_right dist_nonneg] using
      hF.dist_le_mul (p, t, u) ⟨hp, ht', hu⟩ (p, t, v) ⟨hp, ht', hv⟩
  · intro t ht u hu
    have ht' := Ico_subset_Icc_self ht
    simpa [Prod.dist_eq, max_eq_left dist_nonneg, dist_comm q p] using
      hF.dist_le_mul (q, t, u) ⟨hq, ht', hu⟩ (p, t, u) ⟨hp, ht', hu⟩

end RadialImplosion
