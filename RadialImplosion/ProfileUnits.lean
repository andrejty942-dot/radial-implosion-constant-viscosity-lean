module

public import RadialImplosion.SimilarityPDE
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped Topology

namespace RadialImplosion

variable [ProfileNormalization]

noncomputable section

def rescaleProfile (c k : ℝ) (H : ℝ → ℝ) (ξ : ℝ) : ℝ := c * H (ξ / k)

theorem rescaleProfile_hasDerivAt {c k ξ : ℝ} {H : ℝ → ℝ}
    (h : DifferentiableAt ℝ H (ξ / k)) :
    HasDerivAt (rescaleProfile c k H) (c / k * deriv H (ξ / k)) ξ := by
  have hd : HasDerivAt (fun r : ℝ => r / k) (1 / k) ξ :=
    (hasDerivAt_id ξ).div_const k
  exact ((h.hasDerivAt.comp ξ hd).const_mul c).congr_deriv (by ring)

theorem rescaleProfile_deriv_eventually_eq {c k ξ : ℝ} {H : ℝ → ℝ}
    (h : ∀ᶠ z in 𝓝 (ξ / k), DifferentiableAt ℝ H z) :
    deriv (rescaleProfile c k H) =ᶠ[𝓝 ξ] rescaleProfile (c / k) k (deriv H) := by
  have hc : Continuous (fun r : ℝ => r / k) := continuous_id.div_const k
  exact (hc.continuousAt.tendsto.eventually h).mono fun _ hu => (rescaleProfile_hasDerivAt hu).deriv

theorem rescaleProfile_deriv2 {c k ξ : ℝ} {H : ℝ → ℝ}
    (h : ∀ᶠ z in 𝓝 (ξ / k), DifferentiableAt ℝ H z)
    (h' : DifferentiableAt ℝ (deriv H) (ξ / k)) :
    deriv (deriv (rescaleProfile c k H)) ξ = c / k / k * deriv (deriv H) (ξ / k) := by
  rw [(rescaleProfile_deriv_eventually_eq (c := c) h).deriv_eq]
  exact (rescaleProfile_hasDerivAt h').deriv

theorem massResidual_rescaleProfile {θ c k ξ : ℝ} {R V : ℝ → ℝ}
    (hk : 0 < k) (hx : 0 < ξ) (hR : DifferentiableAt ℝ R (ξ / k))
    (hV : DifferentiableAt ℝ V (ξ / k)) :
    normalizedMassResidual θ (rescaleProfile c k R) (rescaleProfile k k V) ξ =
      c * normalizedMassResidual θ R V (ξ / k) := by
  let z := ξ / k
  have hξ : ξ = k * z := by dsimp [z]; field_simp
  have hz : 0 < z := div_pos hx hk
  unfold normalizedMassResidual
  rw [(rescaleProfile_hasDerivAt hR).deriv, (rescaleProfile_hasDerivAt hV).deriv]
  simp only [rescaleProfile]
  change (b θ * ξ + k * V z) * (c / k * deriv R z) +
    c * R z * (a θ + k / k * deriv V z + 2 * (k * V z) / ξ) = _
  change _ = c * ((b θ * z + V z) * deriv R z + R z * (a θ + deriv V z + 2 * V z / z))
  rw [hξ]
  field_simp [hk.ne', hz.ne']

theorem profileViscosity_rescaleProfile {θ c k ξ : ℝ} {R V : ℝ → ℝ}
    (hc : 0 < c) (hk : 0 < k) (hx : 0 < ξ)
    (hR : DifferentiableAt ℝ R (ξ / k)) (hRpos : 0 < R (ξ / k))
    (hV : ∀ᶠ z in 𝓝 (ξ / k), DifferentiableAt ℝ V z)
    (hV' : DifferentiableAt ℝ (deriv V) (ξ / k)) :
    profileViscosity θ (rescaleProfile c k R) (rescaleProfile k k V) ξ =
      c ^ (θ - 1) / k * profileViscosity θ R V (ξ / k) := by
  let z := ξ / k
  have hξ : ξ = k * z := by dsimp [z]; field_simp
  have hz : 0 < z := div_pos hx hk
  unfold profileViscosity
  rw [rescaleProfile_deriv2 hV hV', (rescaleProfile_hasDerivAt hR).deriv,
    (rescaleProfile_hasDerivAt hV.self_of_nhds).deriv]
  simp only [rescaleProfile, Real.rpow_eq_pow, Real.mul_rpow hc.le hRpos.le]
  change 2 * (c ^ (θ - 1) * R z ^ (θ - 1)) *
    (k / k / k * deriv (deriv V) z + 2 * (k / k * deriv V z) / ξ - 2 * (k * V z) / ξ ^ 2 +
      θ * (c / k * deriv R z) / (c * R z) * (k / k * deriv V z)) =
    c ^ (θ - 1) / k * (2 * R z ^ (θ - 1) *
      (deriv (deriv V) z + 2 * deriv V z / z - 2 * V z / z ^ 2 + θ * deriv R z / R z * deriv V z))
  rw [hξ]
  field_simp [hk.ne', hc.ne', hz.ne', hRpos.ne']

theorem radiusScale_squared (θ : ℝ) : radiusScale θ ^ 2 = densityScale θ ^ (gamma - 1) := by
  unfold radiusScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (densityScale_pos θ).le]
  congr 1
  norm_num

/-- Undo the units of §2. The physical ODE has coefficient one on
the density-dependent viscous term. -/
theorem physicalProfileMomentum_rescale {θ ξ : ℝ} {R V : ℝ → ℝ}
    (hθ : θ ∈ parameterInterval) (hξ : 0 < ξ)
    (hR : DifferentiableAt ℝ R (ξ / radiusScale θ)) (hRpos : 0 < R (ξ / radiusScale θ))
    (hV : ∀ᶠ z in 𝓝 (ξ / radiusScale θ), DifferentiableAt ℝ V z)
    (hV' : DifferentiableAt ℝ (deriv V) (ξ / radiusScale θ)) :
    physicalProfileMomentum θ (rescaleProfile (densityScale θ) (radiusScale θ) R)
      (rescaleProfile (radiusScale θ) (radiusScale θ) V) ξ =
        radiusScale θ * normalizedMomentumResidual θ R V (ξ / radiusScale θ) := by
  let c := densityScale θ
  let k := radiusScale θ
  let z := ξ / k
  have hc : 0 < c := densityScale_pos θ
  have hk : 0 < k := radiusScale_pos θ
  have hx : ξ = k * z := by dsimp [z]; field_simp
  have hp : c ^ (gamma - 2) * c = k ^ 2 := by
    calc
      _ = c ^ (gamma - 2) * c ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = c ^ (gamma - 1) := by rw [← Real.rpow_add hc, show gamma - 2 + 1 = gamma - 1 by ring]
      _ = _ := (radiusScale_squared θ).symm
  have hvis : c ^ (θ - 1) / k = k * epsilon := by
    have h := (div_eq_iff (pow_ne_zero 2 hk.ne')).mp (normalized_viscosity hθ)
    change c ^ (θ - 1) = epsilon * k ^ 2 at h
    rw [h]
    field_simp [hk.ne']
  unfold physicalProfileMomentum normalizedMomentumResidual
  rw [profileViscosity_rescaleProfile hc hk hξ hR hRpos hV hV',
    (rescaleProfile_hasDerivAt hR).deriv, (rescaleProfile_hasDerivAt hV.self_of_nhds).deriv, hvis]
  simp only [rescaleProfile]
  change (1 - b θ) * (k * V z) + (b θ * ξ + k * V z) * (k / k * deriv V z) +
    (c * R z) ^ (gamma - 2) * (c / k * deriv R z) -
    k * epsilon * profileViscosity θ R V z = _
  change _ = k * ((1 - b θ) * V z + (b θ * z + V z) * deriv V z +
    R z ^ (gamma - 2) * deriv R z - epsilon * profileViscosity θ R V z)
  rw [Real.mul_rpow hc.le (show 0 ≤ R z from hRpos.le), hx, div_self hk.ne', one_mul]
  have hpressure : (c ^ (gamma - 2) * R z ^ (gamma - 2)) * (c / k * deriv R z) =
      k * (R z ^ (gamma - 2) * deriv R z) := by
    calc
      _ = (c ^ (gamma - 2) * c / k) * (R z ^ (gamma - 2) * deriv R z) := by ring
      _ = _ := by rw [hp, pow_two, mul_div_cancel_left₀ _ hk.ne']
  rw [hpressure]
  ring

end

end RadialImplosion
