module

public import RadialImplosion.RadialDivergence
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

open Finset

namespace RadialImplosion

noncomputable section

/-- Cartesian divergence of the radial tensor `A(r) I + B(r) x ⊗ x`.
The identity is asserted away from the origin. -/
theorem divergence_radial_tensor {x : Point} {A B : ℝ → ℝ}
    (hx : 0 < radius x)
    (hA : DifferentiableAt ℝ A (radius x))
    (hB : DifferentiableAt ℝ B (radius x)) (i : Fin 3) :
    (∑ j, spaceDeriv j
      (fun z => A (radius z.2) * (if i = j then 1 else 0) +
        B (radius z.2) * (z.2 i * z.2 j)) (0, x)) =
      (deriv A (radius x) / radius x + radius x * deriv B (radius x) +
        4 * B (radius x)) * x i := by
  have hterm (j : Fin 3) :
      spaceDeriv j
        (fun z => A (radius z.2) * (if i = j then 1 else 0) +
          B (radius z.2) * (z.2 i * z.2 j)) (0, x) =
        (deriv A (radius x) * (x j / radius x)) * (if i = j then 1 else 0) +
          (deriv B (radius x) * (x j / radius x)) * x i * x j +
          B (radius x) * ((if i = j then x j else 0) + x i) := by
    have hAr : HasDerivAt A (deriv A (radius x))
        (radius (x + (0 : ℝ) • axis j)) := by
      simpa only [zero_smul, add_zero] using hA.hasDerivAt
    have hBr : HasDerivAt B (deriv B (radius x))
        (radius (x + (0 : ℝ) • axis j)) := by
      simpa only [zero_smul, add_zero] using hB.hasDerivAt
    have hApath := (hAr.comp 0 (radius_along_axis hx j)).mul_const
      (if i = j then 1 else 0)
    have hBpath := (hBr.comp 0 (radius_along_axis hx j)).mul
      ((coordinate_along_axis x i j).mul (coordinate_along_axis x j j))
    have hsum := hApath.add hBpath
    change deriv (fun h : ℝ =>
      A (radius (x + h • axis j)) * (if i = j then 1 else 0) +
        B (radius (x + h • axis j)) *
          ((x + h • axis j) i * (x + h • axis j) j)) 0 = _
    have hfun : (fun h : ℝ =>
        A (radius (x + h • axis j)) * (if i = j then 1 else 0) +
          B (radius (x + h • axis j)) *
            ((x + h • axis j) i * (x + h • axis j) j)) =
        (fun h : ℝ => (A ∘ fun q => radius (x + q • axis j)) h *
          (if i = j then 1 else 0) +
          (B ∘ fun q => radius (x + q • axis j)) h *
            ((x + h • axis j) i * (x + h • axis j) j)) := by
      funext h
      rfl
    rw [hfun]
    convert hsum.deriv using 1 <;>
      simp [Function.comp_apply, zero_smul, add_zero, axis] <;>
      ring
  have hsumSq : (∑ j : Fin 3, (x j) ^ 2) = radius x ^ 2 := by
    rw [← radius_sq]
  simp only [hterm, sum_add_distrib]
  rw [show (∑ j : Fin 3,
      (deriv A (radius x) * (x j / radius x)) * (if i = j then 1 else 0)) =
      deriv A (radius x) / radius x * x i by
        rw [Finset.sum_eq_single i]
        · simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
        · intro b hb hbi
          simp [Ne.symm hbi]
        · simp]
  rw [show (∑ j : Fin 3,
      (deriv B (radius x) * (x j / radius x)) * x i * x j) =
      (radius x * deriv B (radius x)) * x i by
        calc
          _ = (deriv B (radius x) / radius x) *
              (∑ j : Fin 3, (x j) ^ 2) * x i := by
                calc
                  _ = ∑ j : Fin 3,
                      ((deriv B (radius x) / radius x) * (x j) ^ 2) * x i := by
                        apply Finset.sum_congr rfl
                        intro j hj
                        field_simp
                  _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = _ := by rw [hsumSq]; field_simp]
  simp only [sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hone : (∑ j : Fin 3, if i = j then x j else 0) = x i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b hb hbi
      simp [Ne.symm hbi]
    · simp
  rw [hone]
  ring

/-- A component derivative of the radial velocity `x ↦ k(|x|) x`. -/
theorem spaceDeriv_radial_component {x : Point} {k : ℝ → ℝ}
    (hx : 0 < radius x) (hk : DifferentiableAt ℝ k (radius x))
    (i j : Fin 3) (t : ℝ) :
    spaceDeriv j (fun z => k (radius z.2) * z.2 i) (t, x) =
      deriv k (radius x) * (x j / radius x) * x i +
        k (radius x) * (if i = j then 1 else 0) := by
  have hk' : HasDerivAt k (deriv k (radius x))
      (radius (x + (0 : ℝ) • axis j)) := by
    simpa only [zero_smul, add_zero] using hk.hasDerivAt
  have hp := (hk'.comp 0 (radius_along_axis hx j)).mul
    (coordinate_along_axis x i j)
  change deriv (fun h : ℝ => k (radius (x + h • axis j)) *
    (x + h • axis j) i) 0 = _
  have hfun : (fun h : ℝ => k (radius (x + h • axis j)) *
      (x + h • axis j) i) =
    (fun h : ℝ => (k ∘ fun q => radius (x + q • axis j)) h *
      (x + h • axis j) i) := by
    funext h
    rfl
  rw [hfun]
  convert hp.deriv using 1 <;>
    simp [Function.comp_apply, zero_smul, add_zero, axis] <;>
    ring

/-- The stress tensor from `Statement.lean` for radial density and velocity.
Its coefficients are `A = 2 ρ^θ k` and `B = 2 ρ^θ k' / r`. -/
theorem stress_radial_velocity {x : Point} {ρ k : ℝ → ℝ} {θ t : ℝ}
    (hx : 0 < radius x) (hk : DifferentiableAt ℝ k (radius x))
    (i j : Fin 3) :
    stress θ (fun z => ρ (radius z.2))
      (fun z => fun a => k (radius z.2) * z.2 a) i j (t, x) =
      (2 * Real.rpow (ρ (radius x)) θ * k (radius x)) *
          (if i = j then 1 else 0) +
        (2 * Real.rpow (ρ (radius x)) θ * deriv k (radius x) / radius x) *
          (x i * x j) := by
  simp only [stress]
  rw [spaceDeriv_radial_component hx hk i j t,
    spaceDeriv_radial_component hx hk j i t]
  by_cases hij : i = j <;> simp [hij, eq_comm] <;> ring

end

end RadialImplosion
