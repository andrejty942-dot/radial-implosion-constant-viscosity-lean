import ConstantViscosity.LocalEnergy
import ConstantViscosity.PhysicalRescaling

open MeasureTheory Set RadialImplosion

namespace ConstantViscosity

noncomputable section

/-- Relative energy for the pressure law `K ρ^γ`, including energy relative to vacuum. -/
def physicalEnergyDensity (K a : ℝ) (ρ : ScalarField) (u : VectorField)
    (t : ℝ) (x : Point) : ℝ :=
  ρ (t, x) * radius (u (t, x)) ^ 2 / 2 +
    K * (ρ (t, x) ^ gamma - a ^ gamma - gamma * a ^ (gamma - 1) * (ρ (t, x) - a)) /
      (gamma - 1)

theorem physicalEnergy_dilate {K α β a : ℝ} {ρ : ScalarField} {u : VectorField}
    (hα : 0 < α) (hβ : 0 < β) (ha : 0 ≤ a)
    (hK : gamma * K * α ^ (gamma - 1) * β ^ 2 = 1)
    {t : ℝ} {x : Point} (hρ : 0 ≤ ρ (t, β • x)) :
    physicalEnergyDensity K (α * a) (dilateScalar α β ρ) (dilateVector β u) t x =
      (α / β ^ 2) * relativeEnergyDensity a ρ u t (β • x) := by
  have hpow : α ^ gamma = α ^ (gamma - 1) * α := by
    calc
      α ^ gamma = α ^ ((gamma - 1) + 1) := by rw [sub_add_cancel]
      _ = _ := by rw [Real.rpow_add hα, Real.rpow_one]
  have hscale : gamma * K * α ^ gamma = α / β ^ 2 := by
    rw [hpow, eq_div_iff (pow_ne_zero 2 hβ.ne')]
    linear_combination α * hK
  unfold physicalEnergyDensity relativeEnergyDensity dilateScalar dilateVector dilateSpace
  simp only [Real.rpow_eq_pow]
  rw [radius_dilate (inv_nonneg.mpr hβ.le), Real.mul_rpow hα.le hρ,
    Real.mul_rpow hα.le ha, Real.mul_rpow hα.le ha]
  have hg : gamma ≠ 0 := by norm_num [gamma]
  have hpressure : K * α ^ gamma = (α / β ^ 2) / gamma := by
    rw [eq_div_iff hg]
    linear_combination hscale
  let e := ρ (t, β • x) ^ gamma - a ^ gamma -
    gamma * a ^ (gamma - 1) * (ρ (t, β • x) - a)
  calc
    _ = α * ρ (t, β • x) * (β⁻¹ * radius (u (t, β • x))) ^ 2 / 2 +
          (K * α ^ gamma) * e / (gamma - 1) := by rw [hpow]; dsimp [e]; ring
    _ = _ := by
      rw [hpressure]
      dsimp [e]
      field_simp [hβ.ne', hg, show gamma - 1 ≠ 0 by norm_num [gamma]]

theorem dilate_relativeEnergy {T K α β a : ℝ} {ρ : ScalarField} {u : VectorField}
    (hα : 0 < α) (hβ : 0 < β) (ha : 0 ≤ a)
    (hK : gamma * K * α ^ (gamma - 1) * β ^ 2 = 1)
    (hρ : ∀ z ∈ timeStrip T, 0 < ρ z) (hE : uniformlyFiniteEnergy T a ρ u) :
    ∃ C : ℝ, ∀ t ∈ Ico 0 T,
      Integrable (physicalEnergyDensity K (α * a) (dilateScalar α β ρ) (dilateVector β u) t) ∧
      (∫ x, physicalEnergyDensity K (α * a) (dilateScalar α β ρ) (dilateVector β u) t x) ≤ C := by
  obtain ⟨C, hC⟩ := hE
  refine ⟨(α / β ^ 2) * ((β ^ 3)⁻¹ * C), fun t ht => ?_⟩
  have he := fun x => physicalEnergy_dilate (u := u) hα hβ ha hK
    (hρ (t, β • x) ⟨ht, mem_univ _⟩).le
  rw [funext he]
  refine ⟨((hC t ht).1.comp_smul hβ.ne').const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume _ _ (hR := hβ.le),
    Module.finrank_fin_fun, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC t ht).2 (by positivity))
    (by positivity)

theorem dilate_localEnergy {T K α β : ℝ} {ρ : ScalarField} {u : VectorField}
    (hα : 0 < α) (hβ : 0 < β) (hK : gamma * K * α ^ (gamma - 1) * β ^ 2 = 1)
    (hρ : ∀ z ∈ timeStrip T, 0 < ρ z) (hE : uniformlyLocallyFiniteEnergy T ρ u) :
    ∀ R > 0, ∃ C : ℝ, ∀ t ∈ Ico 0 T,
      IntegrableOn (physicalEnergyDensity K 0 (dilateScalar α β ρ) (dilateVector β u) t)
        (spatialBall R) ∧
      (∫ x in spatialBall R,
        physicalEnergyDensity K 0 (dilateScalar α β ρ) (dilateVector β u) t x) ≤ C := by
  intro R hR
  obtain ⟨C, hC⟩ := hE (β * R) (mul_pos hβ hR)
  have hb (x : Point) : β • x ∈ spatialBall (β * R) ↔ x ∈ spatialBall R := by
    change radius (β • x) < β * R ↔ radius x < R
    rw [radius_dilate hβ.le, mul_lt_mul_iff_of_pos_left hβ]
  have hm (r : ℝ) : MeasurableSet (spatialBall r) := isOpen_lt continuous_radius continuous_const |>.measurableSet
  refine ⟨(α / β ^ 2) * ((β ^ 3)⁻¹ * C), fun t ht => ?_⟩
  have he (x : Point) : physicalEnergyDensity K 0 (dilateScalar α β ρ) (dilateVector β u) t x =
      (α / β ^ 2) * energyDensity ρ u t (β • x) := by
    rw [energyDensity_eq_relative_zero]
    simpa only [mul_zero] using physicalEnergy_dilate (a := 0) hα hβ le_rfl hK
      (hρ (t, β • x) ⟨ht, mem_univ _⟩).le
  rw [funext he]
  let g := (spatialBall (β * R)).indicator (energyDensity ρ u t)
  have hi := (integrable_indicator_iff (hm (β * R))).2 (hC t ht).1
  have hg (x : Point) :
      (spatialBall R).indicator (fun y => (α / β ^ 2) * energyDensity ρ u t (β • y)) x =
        (α / β ^ 2) * g (β • x) := by
    by_cases hx : x ∈ spatialBall R
    · simp [g, hx, (hb x).2 hx]
    · simp [g, hx, (hb x).not.mpr hx]
  have hcomp := (hi.comp_smul hβ.ne').const_mul (α / β ^ 2)
  refine ⟨(integrable_indicator_iff (hm R)).1 (by rwa [funext hg]), ?_⟩
  rw [← integral_indicator (hm R), funext hg]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume _ _ (hR := hβ.le),
    Module.finrank_fin_fun, smul_eq_mul]
  unfold g
  rw [integral_indicator (hm (β * R))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC t ht).2 (by positivity))
    (by positivity)

end

end ConstantViscosity
