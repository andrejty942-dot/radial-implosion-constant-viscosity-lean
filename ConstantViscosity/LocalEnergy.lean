module

public import ConstantViscosity.Assembly
import Mathlib.Tactic

@[expose] public section

open Filter Metric MeasureTheory Set RadialImplosion
open scoped ContDiff

namespace ConstantViscosity

noncomputable section

def energyDensity (ρ : ScalarField) (u : VectorField) (t : ℝ) (x : Point) : ℝ :=
  ρ (t, x) * radius (u (t, x)) ^ 2 / 2 +
    ρ (t, x) ^ gamma / (gamma * (gamma - 1))

def spatialBall (R : ℝ) : Set Point := {x | radius x < R}

def uniformlyLocallyFiniteEnergy (T : ℝ) (ρ : ScalarField) (u : VectorField) : Prop :=
  ∀ R > 0, ∃ C : ℝ, ∀ t ∈ Ico 0 T,
    IntegrableOn (energyDensity ρ u t) (spatialBall R) ∧
      (∫ x in spatialBall R, energyDensity ρ u t x) ≤ C

theorem energyDensity_eq_relative_zero (ρ : ScalarField) (u : VectorField) (t : ℝ) :
    energyDensity ρ u t = relativeEnergyDensity 0 ρ u t := by
  funext x
  simp [energyDensity, relativeEnergyDensity, Real.zero_rpow (by norm_num [gamma] : gamma ≠ 0),
    Real.zero_rpow (by norm_num [gamma] : gamma - 1 ≠ 0)]

theorem local_energy_of_power_bounds {T Cρ Cu : ℝ} {ρ : ScalarField} {u : VectorField}
    (hCρ : 0 ≤ Cρ) (hCu : 0 ≤ Cu)
    (hmeas : ∀ t ∈ Ico 0 T, Measurable (fun x => ρ (t, x)) ∧ Measurable (fun x => u (t, x)))
    (hPos : ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ ρ (t, x))
    (hPow : ∀ t ∈ Ico 0 T, ∀ x : Point, x ≠ 0 →
      ρ (t, x) ≤ Cρ * radius x ^ (-(3 / 4) : ℝ) ∧
      radius (u (t, x)) ≤ Cu * radius x ^ (-(1 / 4) : ℝ)) :
    uniformlyLocallyFiniteEnergy T ρ u := by
  let q : ℝ := 5 / 4
  let C := Cρ * Cu ^ 2 / 2 + Cρ ^ gamma / (gamma * (gamma - 1))
  let g : Point → ℝ := fun x => C * ‖x‖ ^ (-q)
  have hγ : 0 < gamma * (gamma - 1) := by norm_num [gamma]
  have hC : 0 ≤ C := add_nonneg (by positivity)
    (div_nonneg (Real.rpow_nonneg hCρ _) hγ.le)
  intro R hR
  have hdim : Module.finrank ℝ Point = 3 := Module.finrank_fin_fun ℝ
  have hdim₁ : 1 ≤ Module.finrank ℝ Point := by rw [hdim]; decide
  have hdimq : q < (Module.finrank ℝ Point : ℝ) := by norm_num [q, hdim]
  have hpowInt : IntegrableOn (fun x : Point => ‖x‖ ^ (-q)) (ball 0 R) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := q) hdim₁ hdimq ?_ ?_
    · exact Eventually.of_forall fun x => by
        simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul, le_rfl]
    · exact (measurable_norm.pow_const (-q)).aestronglyMeasurable
  have hinc : spatialBall R ⊆ ball (0 : Point) R := fun x hx =>
    mem_ball_zero_iff.mpr ((norm_le_radius x).trans_lt hx)
  have hg : IntegrableOn g (spatialBall R) :=
    (hpowInt.mono_set hinc).const_mul C
  refine ⟨∫ x in spatialBall R, g x, fun t ht => ?_⟩
  have hm : Measurable (energyDensity ρ u t) := by
    rw [energyDensity_eq_relative_zero]
    exact relativeEnergyDensity_measurable (hmeas t ht).1 (hmeas t ht).2
  have hx₀ : ∀ᵐ x : Point ∂volume, x ≠ 0 := by simp [ae_iff]
  have hbound : ∀ᵐ x ∂volume.restrict (spatialBall R),
      ‖energyDensity ρ u t x‖ ≤ g x := by
    apply ae_restrict_of_ae
    filter_upwards [hx₀] with x hx
    let r := radius x
    let D := ρ (t, x)
    let U := radius (u (t, x))
    have hr : 0 < r := (norm_pos_iff.mpr hx).trans_le (norm_le_radius x)
    have hD : 0 ≤ D := hPos t ht x
    have hU : 0 ≤ U := radius_nonneg _
    obtain ⟨hρ, hu⟩ := hPow t ht x hx
    have hρpower : D ^ gamma ≤ Cρ ^ gamma * r ^ (-q) := by
      have hρ' := Real.rpow_le_rpow hD hρ (by norm_num [gamma] : 0 ≤ gamma)
      rw [Real.mul_rpow hCρ (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le] at hρ'
      simpa only [show -(3 / 4 : ℝ) * gamma = -q by norm_num [gamma, q]] using hρ'
    have hU₂ : U ^ 2 ≤ (Cu * r ^ (-(1 / 4) : ℝ)) ^ 2 :=
      (sq_le_sq₀ hU (mul_nonneg hCu (Real.rpow_nonneg hr.le _))).mpr hu
    have hkin : D * U ^ 2 / 2 ≤ Cρ * Cu ^ 2 / 2 * r ^ (-q) := by
      calc
        _ ≤ (Cρ * r ^ (-(3 / 4) : ℝ)) * (Cu * r ^ (-(1 / 4) : ℝ)) ^ 2 / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul hρ hU₂ (sq_nonneg U)
            (mul_nonneg hCρ (Real.rpow_nonneg hr.le _))) (by norm_num)
        _ = Cρ * Cu ^ 2 / 2 * (r ^ (-(3 / 4) : ℝ) * (r ^ (-(1 / 4) : ℝ)) ^ 2) := by ring
        _ = _ := by
          rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_add hr]
          norm_num [q]
    have hterm : 0 ≤ energyDensity ρ u t x := add_nonneg
      (div_nonneg (mul_nonneg hD (sq_nonneg U)) (by norm_num))
      (div_nonneg (Real.rpow_nonneg hD _) hγ.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hterm]
    have hd : energyDensity ρ u t x ≤ C * r ^ (-q) := by
      change D * U ^ 2 / 2 + D ^ gamma / (gamma * (gamma - 1)) ≤ _
      calc
        _ ≤ Cρ * Cu ^ 2 / 2 * r ^ (-q) +
            (Cρ ^ gamma * r ^ (-q)) / (gamma * (gamma - 1)) :=
          add_le_add hkin (div_le_div_of_nonneg_right hρpower hγ.le)
        _ = _ := by dsimp [C]; ring
    exact hd.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx) (norm_le_radius x)
        (by norm_num [q])) hC)
  have hint : IntegrableOn (energyDensity ρ u t) (spatialBall R) :=
    hg.mono' hm.aestronglyMeasurable hbound
  refine ⟨hint, integral_mono_ae hint hg (hbound.mono fun x hb => ?_)⟩
  exact (le_abs_self _).trans (by simpa only [← Real.norm_eq_abs] using hb)

variable [ν : ProfileNormalization]

theorem MatchedInput.local_energy (p : MatchedInput ν) (T : ℝ) :
    uniformlyLocallyFiniteEnergy T (p.density T) (p.velocity T) := by
  obtain ⟨Cρ, hCρ, Cu, hCu, hP⟩ := p.uniform_power_bounds T
  obtain ⟨hρ, hu⟩ := p.smooth_before T
  refine local_energy_of_power_bounds hCρ hCu (fun t ht => ?_)
    (fun t ht x => (p.density_positive ht.2 x).le) (fun t ht x hx =>
      hP t ht.2 x ((norm_pos_iff.mpr hx).trans_le (norm_le_radius x)))
  have hc : Continuous (fun x : Point => (t, x)) := continuous_const.prodMk continuous_id
  have hmaps : MapsTo (fun x : Point => (t, x)) univ (Iio T ×ˢ (univ : Set Point)) :=
    fun _ _ => ⟨ht.2, mem_univ _⟩
  exact ⟨(continuousOn_univ.mp (hρ.continuousOn.comp hc.continuousOn hmaps)).measurable,
    (continuousOn_univ.mp (hu.continuousOn.comp hc.continuousOn hmaps)).measurable⟩

end

end ConstantViscosity
