module

public import RadialImplosion.Profile
public import RadialImplosion.RadialSpeedEquation
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped Topology

namespace RadialImplosion

noncomputable section

def physicalProfileMomentum (θ : ℝ) (R V : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (1 - b θ) * V ξ + (b θ * ξ + V ξ) * deriv V ξ +
    R ξ ^ (gamma - 2) * deriv R ξ - profileViscosity θ R V ξ

theorem similarityCoordinate_pos {T θ t r : ℝ} (ht : t < T) (hr : 0 < r) :
    0 < similarityCoordinate T θ t r := mul_pos hr (Real.rpow_pos_of_pos (sub_pos.mpr ht) _)

theorem deriv_scalarAnsatz_radius {T θ p t r : ℝ} {H : ℝ → ℝ} (ht : t < T)
    (hH : DifferentiableAt ℝ H (similarityCoordinate T θ t r)) :
    deriv (scalarAnsatz T θ p H t) r = scalarAnsatz T θ (p - b θ) (deriv H) t r := by
  rw [(scalarAnsatz_radius_derivative hH).deriv, scalarAnsatz, show p - b θ = p + (-b θ) by ring,
    Real.rpow_add (sub_pos.mpr ht)]
  ring

theorem deriv_scalarAnsatz_radius_eventually_eq {T θ p t r : ℝ} {H : ℝ → ℝ} (ht : t < T)
    (hH : ∀ᶠ ξ in 𝓝 (similarityCoordinate T θ t r), DifferentiableAt ℝ H ξ) :
    deriv (scalarAnsatz T θ p H t) =ᶠ[𝓝 r] scalarAnsatz T θ (p - b θ) (deriv H) t := by
  have hc : Continuous (similarityCoordinate T θ t) := continuous_id.mul continuous_const
  exact (hc.continuousAt.tendsto.eventually hH).mono fun _ hu => deriv_scalarAnsatz_radius ht hu

theorem deriv2_scalarAnsatz_radius {T θ p t r : ℝ} {H : ℝ → ℝ} (ht : t < T)
    (hH : ∀ᶠ ξ in 𝓝 (similarityCoordinate T θ t r), DifferentiableAt ℝ H ξ)
    (hH' : DifferentiableAt ℝ (deriv H) (similarityCoordinate T θ t r)) :
    deriv (deriv (scalarAnsatz T θ p H t)) r =
      scalarAnsatz T θ (p - b θ - b θ) (deriv (deriv H)) t r := by
  rw [(deriv_scalarAnsatz_radius_eventually_eq (p := p) ht hH).deriv_eq,
    deriv_scalarAnsatz_radius ht hH']

private theorem divide_similarity_radius {τ B r : ℝ} (hτ : 0 < τ) (hr : 0 < r) (j : ℕ) (p c : ℝ) :
    τ ^ p * c / r ^ j = τ ^ (p - B * (j : ℝ)) * c / (r * τ ^ (-B)) ^ j := by
  rw [Real.rpow_sub hτ, mul_pow, ← Real.rpow_mul_natCast hτ.le, neg_mul, Real.rpow_neg hτ.le]
  field_simp [(Real.rpow_pos_of_pos hτ (B * (j : ℝ))).ne', pow_ne_zero j hr.ne']

/-- Exact factor relating the physical mass equation and the profile ODE. -/
theorem radialMassResidual_similarity {T θ t r : ℝ} {R V : ℝ → ℝ}
    (ht : t < T) (hr : 0 < r)
    (hR : DifferentiableAt ℝ R (similarityCoordinate T θ t r))
    (hV : DifferentiableAt ℝ V (similarityCoordinate T θ t r)) :
    radialMassResidual (scalarAnsatz T θ (-a θ) R) (scalarAnsatz T θ (b θ - 1) V) t r =
      (T - t) ^ (-a θ - 1) * normalizedMassResidual θ R V (similarityCoordinate T θ t r) := by
  let τ := T - t
  let ξ := similarityCoordinate T θ t r
  have hτ : 0 < τ := sub_pos.mpr ht
  have hratio : τ ^ (b θ - 1) * V ξ / r = τ ^ (-1 : ℝ) * V ξ / ξ := by
    have hh := divide_similarity_radius (B := b θ) hτ hr 1 (b θ - 1) (V ξ)
    simpa only [Nat.cast_one, pow_one, mul_one, show b θ - 1 - b θ = -1 by ring, ξ,
      similarityCoordinate, τ] using hh
  have hsum : (b θ - 1) + (-a θ - b θ) = -a θ - 1 := by ring
  have hvexp : b θ - 1 - b θ = -1 := by ring
  unfold radialMassResidual normalizedMassResidual
  rw [(scalarAnsatz_time_derivative ht hR).deriv, deriv_scalarAnsatz_radius ht hR,
    deriv_scalarAnsatz_radius ht hV, hvexp]
  change τ ^ (-a θ - 1) * (_ * R ξ + b θ * ξ * deriv R ξ) +
    (τ ^ (b θ - 1) * V ξ) * (τ ^ (-a θ - b θ) * deriv R ξ) +
    (τ ^ (-a θ) * R ξ) * (τ ^ (-1 : ℝ) * deriv V ξ + 2 * (τ ^ (b θ - 1) * V ξ) / r) = _
  rw [mul_div_assoc 2 (τ ^ (b θ - 1) * V ξ) r, hratio]
  have hprod₁ : τ ^ (b θ - 1) * τ ^ (-a θ - b θ) = τ ^ (-a θ - 1) := by
    rw [← Real.rpow_add hτ, hsum]
  have hprod₂ : τ ^ (-a θ) * τ ^ (-1 : ℝ) = τ ^ (-a θ - 1) := by
    rw [← Real.rpow_add hτ, sub_eq_add_neg]
  calc
    _ = τ ^ (-a θ - 1) * (a θ * R ξ + b θ * ξ * deriv R ξ) +
        (τ ^ (b θ - 1) * τ ^ (-a θ - b θ)) * (V ξ * deriv R ξ) +
        (τ ^ (-a θ) * τ ^ (-1 : ℝ)) * (R ξ * (deriv V ξ + 2 * (V ξ / ξ))) := by ring
    _ = _ := by
      rw [hprod₁, hprod₂]
      ring

private theorem similarity_pressure_term {T θ t r : ℝ} {R : ℝ → ℝ}
    (hθ : θ ∈ parameterInterval) (ht : t < T)
    (hR : DifferentiableAt ℝ R (similarityCoordinate T θ t r))
    (hpos : 0 < R (similarityCoordinate T θ t r)) :
    let ρ := scalarAnsatz T θ (-a θ) R
    (ρ t r) ^ (gamma - 2) * deriv (ρ t) r =
      (T - t) ^ (b θ - 2) *
        (R (similarityCoordinate T θ t r) ^ (gamma - 2) * deriv R (similarityCoordinate T θ t r)) := by
  dsimp only
  rw [deriv_scalarAnsatz_radius ht hR]
  let τ := T - t
  let ξ := similarityCoordinate T θ t r
  have hτ : 0 < τ := sub_pos.mpr ht
  change (τ ^ (-a θ) * R ξ) ^ (gamma - 2) * (τ ^ (-a θ - b θ) * deriv R ξ) = _
  rw [Real.mul_rpow (Real.rpow_nonneg hτ.le _) hpos.le, ← Real.rpow_mul hτ.le]
  have he : -a θ * (gamma - 2) + (-a θ - b θ) = b θ - 2 := by
    linarith [(acceleration_exponents hθ).1]
  calc
    _ = (τ ^ (-a θ * (gamma - 2)) * τ ^ (-a θ - b θ)) *
        (R ξ ^ (gamma - 2) * deriv R ξ) := by ring
    _ = _ := by rw [← Real.rpow_add hτ, he]

/-- The full shear term, including the derivative of the viscosity,
scales with the same exponent as inertia. -/
theorem similarity_viscous_term {T θ t r : ℝ} {R V : ℝ → ℝ}
    (hθ : θ ∈ parameterInterval) (ht : t < T) (hr : 0 < r)
    (hR : DifferentiableAt ℝ R (similarityCoordinate T θ t r))
    (hpos : 0 < R (similarityCoordinate T θ t r))
    (hV : ∀ᶠ ξ in 𝓝 (similarityCoordinate T θ t r), DifferentiableAt ℝ V ξ)
    (hV' : DifferentiableAt ℝ (deriv V) (similarityCoordinate T θ t r)) :
    profileViscosity θ (scalarAnsatz T θ (-a θ) R t) (scalarAnsatz T θ (b θ - 1) V t) r =
      (T - t) ^ (b θ - 2) * profileViscosity θ R V (similarityCoordinate T θ t r) := by
  let τ := T - t
  let ξ := similarityCoordinate T θ t r
  let ρ := scalarAnsatz T θ (-a θ) R t
  let v := scalarAnsatz T θ (b θ - 1) V t
  let L := deriv (deriv V) ξ + 2 * deriv V ξ / ξ - 2 * V ξ / ξ ^ 2 +
    θ * deriv R ξ / R ξ * deriv V ξ
  have hτ : 0 < τ := sub_pos.mpr ht
  have hv₁ : deriv v r = τ ^ (-1 : ℝ) * deriv V ξ := by
    change deriv (scalarAnsatz T θ (b θ - 1) V t) r = _
    rw [deriv_scalarAnsatz_radius ht hV.self_of_nhds]
    change τ ^ (b θ - 1 - b θ) * _ = _
    rw [show b θ - 1 - b θ = -1 by ring]
  have hv₂ : deriv (deriv v) r = τ ^ (-b θ - 1) * deriv (deriv V) ξ := by
    change deriv (deriv (scalarAnsatz T θ (b θ - 1) V t)) r = _
    rw [deriv2_scalarAnsatz_radius ht hV hV']
    change τ ^ (b θ - 1 - b θ - b θ) * _ = _
    rw [show b θ - 1 - b θ - b θ = -b θ - 1 by ring]
  have hρr : deriv ρ r / ρ r = τ ^ (-b θ) * deriv R ξ / R ξ := by
    change deriv (scalarAnsatz T θ (-a θ) R t) r / ρ r = _
    rw [deriv_scalarAnsatz_radius ht hR]
    change τ ^ (-a θ - b θ) * deriv R ξ / (τ ^ (-a θ) * R ξ) = _
    rw [show -a θ - b θ = -a θ + (-b θ) by ring, Real.rpow_add hτ]
    field_simp [(Real.rpow_pos_of_pos hτ (-a θ)).ne', hpos.ne']
  have hvr : deriv v r / r = τ ^ (-b θ - 1) * deriv V ξ / ξ := by
    rw [hv₁]
    have hh := divide_similarity_radius (B := b θ) hτ hr 1 (-1) (deriv V ξ)
    simpa only [Nat.cast_one, pow_one, mul_one, show -1 - b θ = -b θ - 1 by ring,
      ξ, τ, similarityCoordinate] using hh
  have hvr₂ : v r / r ^ 2 = τ ^ (-b θ - 1) * V ξ / ξ ^ 2 := by
    change τ ^ (b θ - 1) * V ξ / r ^ 2 = _
    have hh := divide_similarity_radius (B := b θ) hτ hr 2 (b θ - 1) (V ξ)
    simpa only [Nat.cast_ofNat, show b θ - 1 - b θ * (2 : ℝ) = -b θ - 1 by ring,
      ξ, τ, similarityCoordinate] using hh
  have hinner : deriv (deriv v) r + 2 * deriv v r / r - 2 * v r / r ^ 2 +
      θ * deriv ρ r / ρ r * deriv v r = τ ^ (-b θ - 1) * L := by
    rw [hv₂, mul_div_assoc 2 (deriv v r) r, hvr, mul_div_assoc 2 (v r) (r ^ 2), hvr₂,
      mul_div_assoc θ (deriv ρ r) (ρ r), hρr, hv₁]
    calc
      _ = τ ^ (-b θ - 1) * (deriv (deriv V) ξ + 2 * deriv V ξ / ξ - 2 * V ξ / ξ ^ 2) +
            (τ ^ (-b θ) * τ ^ (-1 : ℝ)) * (θ * deriv R ξ / R ξ * deriv V ξ) := by ring
      _ = _ := by
        rw [← Real.rpow_add hτ, ← sub_eq_add_neg]
        dsimp only [L]
        ring
  change profileViscosity θ ρ v r = _
  unfold profileViscosity
  rw [hinner]
  change 2 * (τ ^ (-a θ) * R ξ) ^ (θ - 1) * (τ ^ (-b θ - 1) * L) =
    τ ^ (b θ - 2) * (2 * R ξ ^ (θ - 1) * L)
  rw [Real.mul_rpow (Real.rpow_nonneg hτ.le _) hpos.le, ← Real.rpow_mul hτ.le]
  have he : -a θ * (θ - 1) + (-b θ - 1) = b θ - 2 := by
    linarith [(acceleration_exponents hθ).2]
  calc
    _ = (τ ^ (-a θ * (θ - 1)) * τ ^ (-b θ - 1)) * (2 * R ξ ^ (θ - 1) * L) := by ring
    _ = _ := by rw [← Real.rpow_add hτ, he]

theorem radialMomentumResidual_similarity {T θ t r : ℝ} {R V : ℝ → ℝ}
    (hθ : θ ∈ parameterInterval) (ht : t < T) (hr : 0 < r)
    (hR : DifferentiableAt ℝ R (similarityCoordinate T θ t r))
    (hpos : 0 < R (similarityCoordinate T θ t r))
    (hV : ∀ᶠ ξ in 𝓝 (similarityCoordinate T θ t r), DifferentiableAt ℝ V ξ)
    (hV' : DifferentiableAt ℝ (deriv V) (similarityCoordinate T θ t r)) :
    radialMomentumResidual θ (scalarAnsatz T θ (-a θ) R) (scalarAnsatz T θ (b θ - 1) V) t r =
      (T - t) ^ (b θ - 2) * physicalProfileMomentum θ R V (similarityCoordinate T θ t r) := by
  let τ := T - t
  let ξ := similarityCoordinate T θ t r
  have hτ : 0 < τ := sub_pos.mpr ht
  unfold radialMomentumResidual
  rw [similarity_pressure_term hθ ht hR hpos, similarity_viscous_term hθ ht hr hR hpos hV hV',
    (scalarAnsatz_time_derivative ht hV.self_of_nhds).deriv,
    deriv_scalarAnsatz_radius ht hV.self_of_nhds]
  change τ ^ (b θ - 1 - 1) * (-(b θ - 1) * V ξ + b θ * ξ * deriv V ξ) +
    (τ ^ (b θ - 1) * V ξ) * (τ ^ (b θ - 1 - b θ) * deriv V ξ) +
    τ ^ (b θ - 2) * (R ξ ^ (gamma - 2) * deriv R ξ) -
    τ ^ (b θ - 2) * profileViscosity θ R V ξ = τ ^ (b θ - 2) * physicalProfileMomentum θ R V ξ
  rw [show b θ - 1 - 1 = b θ - 2 by ring, show b θ - 1 - b θ = -1 by ring]
  have hprod : τ ^ (b θ - 1) * τ ^ (-1 : ℝ) = τ ^ (b θ - 2) := by
    rw [← Real.rpow_add hτ, show b θ - 1 + (-1 : ℝ) = b θ - 2 by ring]
  calc
    _ = τ ^ (b θ - 2) * (-(b θ - 1) * V ξ + b θ * ξ * deriv V ξ) +
      (τ ^ (b θ - 1) * τ ^ (-1 : ℝ)) * (V ξ * deriv V ξ) +
      τ ^ (b θ - 2) * (R ξ ^ (gamma - 2) * deriv R ξ) -
      τ ^ (b θ - 2) * profileViscosity θ R V ξ := by ring
    _ = _ := by rw [hprod]; unfold physicalProfileMomentum; ring

end

end RadialImplosion
