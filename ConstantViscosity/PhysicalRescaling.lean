import ConstantViscosity.Assembly
import RadialImplosion.RadialSpeedEquation
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open Finset Set RadialImplosion
open scoped ContDiff

namespace ConstantViscosity

noncomputable section

def physicalDensityScale (K ν : ℝ) : ℝ := (3 * ν / (10 * K)) ^ (3 / 5 : ℝ)

def physicalSpaceScale (K ν : ℝ) : ℝ := Real.sqrt (2 * physicalDensityScale K ν / ν)

theorem physical_scales {K ν : ℝ} (hK : 0 < K) (hν : 0 < ν) :
    let α := physicalDensityScale K ν
    let β := physicalSpaceScale K ν
    0 < α ∧ 0 < β ∧ gamma * K * α ^ (gamma - 1) * β ^ 2 = 1 ∧ ν * β ^ 2 = 2 * α := by
  let c := 3 * ν / (10 * K)
  let α := physicalDensityScale K ν
  let β := physicalSpaceScale K ν
  have hc : 0 < c := by dsimp [c]; positivity
  have hα : 0 < α := Real.rpow_pos_of_pos hc _
  have hβ : 0 < β := Real.sqrt_pos.2 (by change 0 < 2 * α / ν; positivity)
  have hβsq : β ^ 2 = 2 * α / ν := Real.sq_sqrt (by positivity)
  have hpow : α ^ gamma = c := by
    change (c ^ (3 / 5 : ℝ)) ^ gamma = c
    rw [← Real.rpow_mul hc.le, show (3 / 5 : ℝ) * gamma = 1 by norm_num [gamma], Real.rpow_one]
  refine ⟨hα, hβ, ?_, ?_⟩
  · rw [hβsq, Real.rpow_sub hα, Real.rpow_one, hpow]
    norm_num [c, gamma]
    field_simp
    ring
  · rw [hβsq]
    field_simp [hν.ne']
    rfl

def dilateSpace (β : ℝ) (z : SpaceTime) : SpaceTime := (z.1, β • z.2)

def dilateScalar (α β : ℝ) (g : ScalarField) : ScalarField :=
  fun z => α * g (dilateSpace β z)

def dilateVector (β : ℝ) (u : VectorField) : VectorField :=
  fun z => β⁻¹ • u (dilateSpace β z)

theorem dilateSpace_smooth (β : ℝ) : ContDiff ℝ ∞ (dilateSpace β) := by
  unfold dilateSpace
  fun_prop

theorem radius_dilate {β : ℝ} (hβ : 0 ≤ β) (x : Point) :
    radius (β • x) = β * radius x := by rw [radius_smul, abs_of_nonneg hβ]

private theorem dilate_timeDeriv (a β : ℝ) (g : ScalarField) (z : SpaceTime) :
    timeDeriv (dilateScalar a β g) z = a * timeDeriv g (dilateSpace β z) := by
  exact deriv_const_mul_field a

theorem dilate_spaceDeriv (a β : ℝ) (g : ScalarField) (z : SpaceTime) (i : Fin 3) :
    spaceDeriv i (dilateScalar a β g) z = a * β * spaceDeriv i g (dilateSpace β z) := by
  have hpath (s : ℝ) : β • (z.2 + s • axis i) = β • z.2 + (β * s) • axis i := by
    rw [smul_add, smul_smul]
  unfold spaceDeriv dilateScalar dilateSpace
  simp only [hpath, deriv_const_mul_field]
  have h := deriv_comp_mul_left β (fun s => g (z.1, β • z.2 + s • axis i)) 0
  rw [mul_zero, smul_eq_mul] at h
  rw [h, mul_assoc]

/-- Momentum with the physical pressure coefficient and viscosity in its radial form. -/
def solvesRadialMomentum (T K ν : ℝ) (ρ : ScalarField) (u f : VectorField) : Prop :=
  ∀ z ∈ timeStrip T, ∀ i,
    ρ z * (timeDeriv (fun w => u w i) z + ∑ j, u z j * spaceDeriv j (fun w => u w i) z) +
      spaceDeriv i (fun w => K * ρ w ^ gamma) z =
      (ν / 2) * (∑ j, spaceDeriv j (constantStress u i j) z) + ρ z * f z i

theorem dilate_mass {T α β : ℝ} {ρ : ScalarField} {u : VectorField} (hβ : 0 < β)
    (hm : solvesMass T ρ u) : solvesMass T (dilateScalar α β ρ) (dilateVector β u) := by
  intro z hz
  have hflux (j : Fin 3) : (fun w => dilateScalar α β ρ w * dilateVector β u w j) =
      dilateScalar (α * β⁻¹) β (fun w => ρ w * u w j) := by
    funext w
    change (α * ρ (dilateSpace β w)) * (β⁻¹ * u (dilateSpace β w) j) = _
    unfold dilateScalar
    ring
  unfold solvesMass at hm
  simp only [dilate_timeDeriv, hflux, dilate_spaceDeriv, ← mul_sum]
  have h := hm (dilateSpace β z) ⟨hz.1, mem_univ _⟩
  rw [mul_assoc α β⁻¹ β, inv_mul_cancel₀ hβ.ne', mul_one, ← mul_add,
    h, mul_zero]

private theorem dilateVector_spaceDeriv {β : ℝ} (hβ : 0 < β) (u : VectorField)
    (z : SpaceTime) (i j : Fin 3) :
    spaceDeriv j (fun w => dilateVector β u w i) z =
      spaceDeriv j (fun w => u w i) (dilateSpace β z) := by
  change spaceDeriv j (dilateScalar β⁻¹ β (fun w => u w i)) z = _
  rw [dilate_spaceDeriv, inv_mul_cancel₀ hβ.ne', one_mul]

theorem dilate_stressDivergence {β : ℝ} (hβ : 0 < β) (u : VectorField) (z : SpaceTime)
    (i : Fin 3) :
    (∑ j, spaceDeriv j (constantStress (dilateVector β u) i j) z) =
      β * ∑ j, spaceDeriv j (constantStress u i j) (dilateSpace β z) := by
  have he (j : Fin 3) : constantStress (dilateVector β u) i j =
      dilateScalar 1 β (constantStress u i j) := by
    funext w
    simp only [constantStress, dilateScalar, one_mul, dilateVector_spaceDeriv hβ]
  simp only [he, dilate_spaceDeriv, one_mul, mul_sum]

theorem dilate_momentum {T K ν α β : ℝ} {ρ : ScalarField} {u f : VectorField}
    (hα : 0 < α) (hβ : 0 < β)
    (hK : gamma * K * α ^ (gamma - 1) * β ^ 2 = 1) (hν : ν * β ^ 2 = 2 * α)
    (hpos : ∀ z ∈ timeStrip T, 0 < ρ z) (hp : solvesConstantMomentum T ρ u f) :
    solvesRadialMomentum T K ν (dilateScalar α β ρ) (dilateVector β u) (dilateVector β f) := by
  intro z hz i
  -- The pressure derivative is spatial, so a fixed-time neighborhood suffices.
  let z' := dilateSpace β z
  have hz' : z' ∈ timeStrip T := ⟨hz.1, mem_univ _⟩
  have hpressure :
      spaceDeriv i (fun w => K * (dilateScalar α β ρ w) ^ gamma) z =
        (α / β) * spaceDeriv i (fun w => pressure (ρ w)) z' := by
    have hscalar : gamma * K * α ^ gamma = α / β ^ 2 := by
      have hpow : α ^ gamma = α ^ (gamma - 1) * α := by
        calc
          α ^ gamma = α ^ ((gamma - 1) + 1) := by rw [sub_add_cancel]
          _ = _ := by rw [Real.rpow_add hα, Real.rpow_one]
      rw [hpow]
      apply (eq_div_iff (pow_ne_zero 2 hβ.ne')).mpr
      linear_combination α * hK
    have he (s : ℝ) : K * (dilateScalar α β ρ (z.1, z.2 + s • axis i)) ^ gamma =
        dilateScalar (α / β ^ 2) β (fun w => pressure (ρ w)) (z.1, z.2 + s • axis i) := by
      unfold dilateScalar pressure
      simp only [Real.rpow_eq_pow]
      have h := hpos (dilateSpace β (z.1, z.2 + s • axis i)) ⟨hz.1, mem_univ _⟩
      rw [Real.mul_rpow hα.le h.le, ← hscalar]
      have hg : gamma ≠ 0 := by norm_num [gamma]
      field_simp
    unfold spaceDeriv
    rw [funext he]
    change spaceDeriv i (dilateScalar (α / β ^ 2) β (fun w => pressure (ρ w))) z = _
    rw [dilate_spaceDeriv]
    field_simp
    rfl
  have htime : timeDeriv (fun w => dilateVector β u w i) z =
      β⁻¹ * timeDeriv (fun w => u w i) z' :=
    dilate_timeDeriv β⁻¹ β (fun w => u w i) z
  have hadv : (∑ j, dilateVector β u z j *
      spaceDeriv j (fun w => dilateVector β u w i) z) =
      β⁻¹ * ∑ j, u z' j * spaceDeriv j (fun w => u w i) z' := by
    simp only [dilateVector_spaceDeriv hβ]
    simp only [dilateVector, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc, z']
  have hv : (ν / 2) * β = α / β := by
    apply (eq_div_iff hβ.ne').mpr
    linear_combination hν / 2
  rw [htime, hadv, hpressure, dilate_stressDivergence hβ, ← mul_assoc, hv]
  specialize hp z' hz' i
  change α * ρ z' * (β⁻¹ * timeDeriv (fun w => u w i) z' +
      β⁻¹ * ∑ j, u z' j * spaceDeriv j (fun w => u w i) z') +
      (α / β) * spaceDeriv i (fun w => pressure (ρ w)) z' =
      (α / β) * (∑ j, spaceDeriv j (constantStress u i j) z') +
        α * ρ z' * (β⁻¹ * f z' i)
  linear_combination (α / β) * hp

end

end ConstantViscosity
