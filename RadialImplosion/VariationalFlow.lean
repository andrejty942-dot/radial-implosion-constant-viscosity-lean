module

public import RadialImplosion.VariationalBounds
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped Topology

namespace RadialImplosion

/-- The row sums of the coordinate partials bound the operator norm in
the uniform state norm used by the shooting certificate. -/
theorem state_derivative_norm_le_of_rows {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {y : Fin n → ℝ} {C : ℝ}
    (hf : HasFDerivAt f A y) (hC : 0 ≤ C)
    (hrows : ∀ i, ∑ j, |deriv (fun t => f (Function.update y j t) i) (y j)| ≤ C) : ‖A‖ ≤ C := by
  let basis (j : Fin n) : Fin n → ℝ := Pi.single j 1
  have hentry (i j : Fin n) :
      deriv (fun t => f (Function.update y j t) i) (y j) = A (basis j) i := by
    have hline : HasDerivAt (Function.update y j) (basis j) (y j) := by
      apply hasDerivAt_pi.mpr
      intro l
      by_cases h : l = j
      · subst l
        simpa [basis] using hasDerivAt_id' (y j)
      · simpa [basis, Function.update_of_ne h, Pi.single_apply, h, Ne.symm h] using
          hasDerivAt_const (y j) (y l)
    let π : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hproj := π.hasFDerivAt.comp y hf
    exact (hproj.comp_hasDerivAt_of_eq (y j) hline (Function.update_eq_self j y).symm).deriv
  simp_rw [hentry] at hrows
  apply A.opNorm_le_bound hC
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg v))).mpr
  intro i
  have hsum : (∑ j, v j • basis j) = v := by
    ext l
    simp [basis, Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  have himage : A v i = ∑ j, v j * A (basis j) i := by
    nth_rw 1 [← hsum]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [himage]
  calc
    ‖∑ j, v j * A (basis j) i‖ ≤ ∑ j, ‖v j * A (basis j) i‖ := norm_sum_le _ _
    _ ≤ ∑ j, |A (basis j) i| * ‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Real.norm_eq_abs (A (basis j) i), mul_comm ‖v j‖]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ ≤ C * ‖v‖ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hrows i) (norm_nonneg _)

/-- A uniform linearization error along nearby solutions identifies the
derivative of the flow with the solution of its variational equation.
The constant parameter can be included as a state component with zero rate. -/
theorem flow_hasFDerivAt_of_uniform_remainder {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} {Y : E → ℝ → E} {p : E} {L : ℝ}
    {A J : ℝ → E →L[ℝ] E} (hL : 0 ≤ L)
    (hA : ∀ t ∈ Ico (0 : ℝ) 1, ‖A t‖ ≤ L)
    (hY : ∀ᶠ q in 𝓝 p, Y q 0 = q ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (Y q) (F t (Y q t)) (Icc 0 1) t)
    (hJ₀ : J 0 = ContinuousLinearMap.id ℝ E)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt J ((A t).comp (J t)) (Icc 0 1) t)
    (herror : ∀ ε > 0, ∀ᶠ q in 𝓝 p, ∀ t ∈ Ico (0 : ℝ) 1,
      ‖F t (Y q t) - F t (Y p t) - A t (Y q t - Y p t)‖ ≤ ε * ‖q - p‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : HasFDerivAt (fun q => Y q t) (J t) p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let δ := ε / Real.exp L
  have hexp := Real.exp_pos L
  have hδ : 0 < δ := div_pos hε hexp
  obtain ⟨hYp₀, hYp⟩ := hY.self_of_nhds
  filter_upwards [hY, herror δ hδ] with q hq hrest
  let d := q - p
  let e (u : ℝ) := Y q u - Y p u - J u d
  let r (u : ℝ) := F u (Y q u) - F u (Y p u) - A u (Y q u - Y p u)
  have he₀ : e 0 = 0 := by simp [e, d, hq.1, hYp₀, hJ₀]
  have he (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt e (A u (e u) + r u) (Icc 0 1) u := by
    have hj := (hJ u hu).clm_apply (hasDerivWithinAt_const u (Icc (0 : ℝ) 1) d)
    simp only [ContinuousLinearMap.map_zero, add_zero, ContinuousLinearMap.comp_apply] at hj
    apply (((hq.2 u hu).sub (hYp u hu)).sub hj).congr_deriv
    simp only [e, r, map_sub]
    abel
  have hb := norm_le_exp_mul_of_variational_ode hL (mul_nonneg hδ.le (norm_nonneg d)) hA hrest he t ht
  rw [he₀, norm_zero, zero_add] at hb
  change ‖e t‖ ≤ ε * ‖d‖
  calc
    _ ≤ Real.exp (L * t) * (δ * ‖d‖ * t) := hb
    _ ≤ Real.exp L * (δ * ‖d‖ * 1) := mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_of_le_one_right hL ht.2))
      (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hδ.le (norm_nonneg d)))
      (mul_nonneg (mul_nonneg hδ.le (norm_nonneg d)) ht.1) hexp.le
    _ = ε * ‖d‖ := by dsimp [δ]; field_simp [hexp.ne']

end RadialImplosion
