module

public import ConstantViscosity.Constants
public import RadialImplosion.MatchedProfile
import Mathlib.Tactic

@[expose] public section

open Filter Set RadialImplosion
open scoped BigOperators ContDiff Topology

namespace ConstantViscosity

noncomputable section

/-- Components of the constant viscous stress in the normalized PDE. -/
def constantStress (u : VectorField) (i j : Fin 3) : ScalarField :=
  fun z => spaceDeriv j (fun w => u w i) z + spaceDeriv i (fun w => u w j) z

theorem stress_zero (ρ : ScalarField) (u : VectorField) (i j : Fin 3) :
    stress 0 ρ u i j = constantStress u i j := by
  funext z
  simp [stress, constantStress, Real.rpow_zero]

def solvesConstantMomentum (T : ℝ) (ρ : ScalarField) (u f : VectorField) : Prop :=
  ∀ z ∈ timeStrip T, ∀ i,
    ρ z * (timeDeriv (fun w => u w i) z +
        ∑ j, u z j * spaceDeriv j (fun w => u w i) z) +
      spaceDeriv i (fun w => pressure (ρ w)) z =
        (∑ j, spaceDeriv j (constantStress u i j) z) + ρ z * f z i

theorem solvesMomentum_zero_iff {T : ℝ} {ρ : ScalarField} {u f : VectorField} :
    solvesMomentum T 0 ρ u f ↔ solvesConstantMomentum T ρ u f := by
  unfold solvesMomentum solvesConstantMomentum
  simp only [stress_zero]

/-- The analytic output required of the new shooting certificate.
The normalization is used in the profile ODE, while the physical stress is constant. -/
structure MatchedInput (ν : ProfileNormalization) where
  profile : @MatchedProfile ν 0
  normalized_viscosity : ν.viscosity ∈ epsilonInterval
  center_density : profile.R 0 = 1
  inward_tail : profile.ψ 0 < 0

variable [ν : ProfileNormalization]

theorem densityScale_zero : densityScale 0 = epsilon ^ (-(3 / 5) : ℝ) := by
  rw [densityScale, a_zero]

theorem radiusScale_zero : radiusScale 0 = densityScale 0 ^ ((1 / 3) : ℝ) := by
  unfold radiusScale
  norm_num [gamma]

def MatchedInput.density (p : MatchedInput ν) (T : ℝ) : ScalarField :=
  coreDensity T 0 p.profile.R

def MatchedInput.velocity (p : MatchedInput ν) (T : ℝ) : VectorField :=
  coreVelocity T 0 p.profile.V

def MatchedInput.physicalR (p : MatchedInput ν) : ℝ → ℝ :=
  rescaleProfile (densityScale 0) (radiusScale 0) p.profile.R

def MatchedInput.physicalV (p : MatchedInput ν) : ℝ → ℝ :=
  rescaleProfile (radiusScale 0) (radiusScale 0) p.profile.V

theorem MatchedInput.smooth_before (p : MatchedInput ν) (T : ℝ) :
    ContDiffOn ℝ ∞ (p.density T) (Iio T ×ˢ (univ : Set Point)) ∧
      ContDiffOn ℝ ∞ (p.velocity T) (Iio T ×ˢ (univ : Set Point)) := by
  exact core_smooth_of_center p.profile.η_pos p.profile.R_smooth p.profile.V_smooth
    p.profile.R₀_smooth p.profile.V₀_smooth p.profile.R_even p.profile.V_odd

theorem MatchedInput.unforced_equations (p : MatchedInput ν) (T : ℝ) :
    solvesMass T (p.density T) (p.velocity T) ∧
      solvesConstantMomentum T (p.density T) (p.velocity T) (fun _ => 0) := by
  obtain ⟨hρ, hu⟩ := p.smooth_before T
  obtain ⟨hm, hp⟩ := core_solves_from_profile zero_mem_parameterInterval
    p.profile.R_smooth p.profile.V_smooth p.profile.R_pos p.profile.mass p.profile.momentum
    hρ hu
  exact ⟨hm, solvesMomentum_zero_iff.mp hp⟩

theorem MatchedInput.density_positive (p : MatchedInput ν) {T t : ℝ} (ht : t < T)
    (x : Point) : 0 < p.density T (t, x) :=
  coreDensity_pos ht p.profile.R_pos

theorem MatchedInput.radial (p : MatchedInput ν) (T : ℝ) :
    scalarRadial T (p.density T) ∧ vectorRadial T (p.velocity T) := by
  exact ⟨⟨fun t r => scalarAnsatz T 0 (-a 0) p.physicalR t r, fun _ _ => rfl⟩,
    ⟨fun t r => scalarAnsatz T 0 (b 0 - 1) p.physicalV t r / r, fun _ _ => rfl⟩⟩

theorem MatchedInput.similarity (p : MatchedInput ν) (T rInner : ℝ) :
    similarityOn T 0 rInner (p.density T) (p.velocity T) p.physicalR p.physicalV := by
  rintro ⟨t, x⟩ ht _
  have hτ : 0 < T - t := sub_pos.mpr ht.1.2
  have hs : similarityCoordinate T 0 t (radius x) =
      radius x / (T - t) ^ b 0 := by
    rw [similarityCoordinate, Real.rpow_neg hτ.le, div_eq_mul_inv]
  constructor
  · unfold MatchedInput.density coreDensity scalarAnsatz MatchedInput.physicalR
    dsimp
    rw [hs]
  · funext i
    change ((T-t) ^ (b 0 - 1) *
      p.physicalV (similarityCoordinate T 0 t (radius x)) / radius x) * x i = _
    rw [hs]
    rfl

theorem MatchedInput.center_density_law (p : MatchedInput ν) (T t : ℝ) :
    p.density T (t, 0) = epsilon ^ (-(3 / 5) : ℝ) * (T - t) ^ (-(3 / 5) : ℝ) := by
  simp [MatchedInput.density, coreDensity, scalarAnsatz, rescaleProfile,
    similarityCoordinate, radius_zero, p.center_density, densityScale_zero,
    a_zero, mul_comm]

theorem MatchedInput.center_velocity (p : MatchedInput ν) (T t : ℝ) :
    p.velocity T (t, 0) = 0 := by
  funext i
  simp [MatchedInput.velocity, coreVelocity]

theorem MatchedInput.center_gradient (p : MatchedInput ν) (T : ℝ) :
    centerVelocityGradient T 0 (p.velocity T) := by
  obtain ⟨hρ, hu⟩ := p.smooth_before T
  exact center_gradient_of_smooth_mass (isOpen_Iio.prod isOpen_univ)
    (fun _ hz => ⟨hz.1.2, hz.2⟩) hρ hu
    (fun z hz => p.density_positive hz.1.2 z.2) (p.radial T).2
    (p.unforced_equations T).1 (by norm_num : (0 : ℝ) < 1) (p.similarity T 1)

theorem MatchedInput.center_gradient_law (p : MatchedInput ν) {T t : ℝ} (ht : t ∈ Ico 0 T)
    (i j : Fin 3) :
    spaceDeriv j (fun z => p.velocity T z i) (t, 0) =
      -(1 / (5 * (T - t))) * axis j i := by
  rw [p.center_gradient T t ht i j, centerSlope_zero]
  field_simp [(sub_pos.mpr ht.2).ne']
  <;> ring

theorem MatchedInput.collapse_density (p : MatchedInput ν) {T : ℝ} (hT : 0 < T) :
    densityBlowsUp T (p.density T) := by
  refine density_blowup_of_similarity hT (by norm_num : (0 : ℝ) < 1)
    zero_mem_parameterInterval (p.similarity T 1) ?_
  simpa [MatchedInput.physicalR, rescaleProfile, p.center_density] using densityScale_pos 0

theorem MatchedInput.smooth_extension (p : MatchedInput ν) {T : ℝ} {x : Point} (hx : x ≠ 0) :
    ∃ U : Set SpaceTime, IsOpen U ∧ (T, x) ∈ U ∧ ∃ ρ : ScalarField, ∃ u : VectorField,
      ContDiffOn ℝ ∞ ρ U ∧ ContDiffOn ℝ ∞ u U ∧
      ∀ z ∈ U, z.1 < T → ρ z = p.density T z ∧ u z = p.velocity T z :=
  core_extends_of_one_sided_tail zero_mem_parameterInterval p.profile.L_pos
    p.profile.φ_smooth p.profile.ψ_smooth p.profile.R_tail p.profile.V_tail hx

theorem MatchedInput.uniform_power_bounds (p : MatchedInput ν) (T : ℝ) :
    ∃ Cρ ≥ 0, ∃ Cu ≥ 0, ∀ t < T, ∀ x : Point, 0 < radius x →
      p.density T (t, x) ≤ Cρ * radius x ^ (-(3 / 4) : ℝ) ∧
      radius (p.velocity T (t, x)) ≤ Cu * radius x ^ (-(1 / 4) : ℝ) := by
  simpa only [MatchedInput.density, MatchedInput.velocity, beta_zero, sigma_zero] using
    (exists_core_power_bounds (T := T) zero_mem_parameterInterval p.profile.L_pos
      p.profile.R_cont p.profile.V_cont p.profile.φ_smooth.continuousOn
      p.profile.ψ_smooth.continuousOn p.profile.R_tail p.profile.V_tail)

theorem MatchedInput.localization (p : MatchedInput ν) {ρInf : ℝ} (hInf : 0 < ρInf) :
    ∃ S : Implosion 0 ρInf, S.R = p.physicalR ∧ S.V = p.physicalV ∧
      S.ProfileLocalization ∧ solvesConstantMomentum S.T S.ρ S.u S.f ∧
      ∃ D : ℝ, ∀ t ∈ Ico 0 S.T, S.excessMass t = D := by
  obtain ⟨S, hR, hV, hloc, hMass⟩ :=
    physical_localization_of_matched_profile zero_mem_parameterInterval p.profile ρInf hInf
  exact ⟨S, hR, hV, hloc, solvesMomentum_zero_iff.mp S.momentum, hMass⟩

end

end ConstantViscosity
