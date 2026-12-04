module

public import RadialImplosion.RadialMomentum
import Mathlib.Tactic

@[expose] public section

open Filter Finset Set
open scoped Topology

namespace RadialImplosion

noncomputable section

def radialMassResidual (ρ v : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  deriv (fun s => ρ s r) t + v t r * deriv (ρ t) r +
    ρ t r * (deriv (v t) r + 2 * v t r / r)

def radialMomentumResidual (θ : ℝ) (ρ v : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  deriv (fun s => v s r) t + v t r * deriv (v t) r +
    (ρ t r) ^ (gamma - 2) * deriv (ρ t) r - profileViscosity θ (ρ t) (v t) r

theorem weighted_mass_of_radial_residual {ρ v : ℝ → ℝ → ℝ} {t r : ℝ}
    (hr : 0 < r) (hρ : DifferentiableAt ℝ (ρ t) r)
    (hv : DifferentiableAt ℝ (v t) r) (hm : radialMassResidual ρ v t r = 0) :
    r ^ 2 * deriv (fun s => ρ s r) t + deriv (fun y => y ^ 2 * (ρ t y * v t y)) r = 0 := by
  have hp : HasDerivAt (fun y => y ^ 2 * (ρ t y * v t y))
      (2 * r * (ρ t r * v t r) + r ^ 2 *
        (deriv (ρ t) r * v t r + ρ t r * deriv (v t) r)) r := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (hasDerivAt_pow 2 r).fun_mul (hρ.hasDerivAt.fun_mul hv.hasDerivAt)
  rw [hp.deriv]
  calc
    _ = r ^ 2 * radialMassResidual ρ v t r := by
      unfold radialMassResidual
      field_simp [hr.ne']
      ring
    _ = 0 := by rw [hm, mul_zero]

theorem cartesian_mass_of_radial_residual {ρ v : ℝ → ℝ → ℝ} {t : ℝ} {x : Point}
    (hx : 0 < radius x) (hρ : DifferentiableAt ℝ (ρ t) (radius x))
    (hv : DifferentiableAt ℝ (v t) (radius x)) (hm : radialMassResidual ρ v t (radius x) = 0) :
    timeDeriv (fun z => ρ z.1 (radius z.2)) (t, x) +
      ∑ j, spaceDeriv j
        (fun z => ρ z.1 (radius z.2) * (v z.1 (radius z.2) / radius z.2 * z.2 j)) (t, x) = 0 :=
  cartesian_mass_of_weighted_mass hx (hρ.mul hv) (weighted_mass_of_radial_residual hx hρ hv hm)

private theorem speed_ratio_derivative {v : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hv : DifferentiableAt ℝ v r) :
    HasDerivAt (fun y => v y / y) ((deriv v r * r - v r) / r ^ 2) r := by
  simpa only [id_eq, mul_one] using hv.hasDerivAt.fun_div (hasDerivAt_id r) hr

private theorem radial_stress_coefficients {θ : ℝ} {ρ v : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hρ : DifferentiableAt ℝ ρ r) (hpos : 0 < ρ r)
    (hv : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ v y) (hvv : DifferentiableAt ℝ (deriv v) r) :
    let A := fun y => 2 * (ρ y) ^ θ * (v y / y)
    let B := fun y => 2 * (ρ y) ^ θ * deriv (fun z => v z / z) y / y
    DifferentiableAt ℝ A r ∧ DifferentiableAt ℝ B r ∧
      deriv A r / r + r * deriv B r + 4 * B r = ρ r * profileViscosity θ ρ v r / r := by
  dsimp only
  let μ (y : ℝ) := (ρ y) ^ θ
  let μr := deriv ρ r * θ * (ρ r) ^ (θ - 1)
  let q (y : ℝ) := deriv v y * y - v y
  have hμ : HasDerivAt μ μr r := hρ.hasDerivAt.rpow_const (Or.inl hpos.ne')
  have hq : HasDerivAt q (deriv (deriv v) r * r) r := by
    simpa only [q, id_eq, mul_one, add_sub_cancel_right] using
      (hvv.hasDerivAt.fun_mul (hasDerivAt_id r)).fun_sub hv.self_of_nhds.hasDerivAt
  have ha : HasDerivAt (fun y => 2 * μ y * (v y / y))
      (2 * μr * (v r / r) + 2 * μ r * (q r / r ^ 2)) r :=
    (hμ.const_mul 2).mul (speed_ratio_derivative hr.ne' hv.self_of_nhds)
  have hb₀ : HasDerivAt (fun y => (2 * μ y * q y) / y ^ 3)
      (((2 * μr * q r + 2 * μ r * (deriv (deriv v) r * r)) * r ^ 3 -
        (2 * μ r * q r) * (3 * r ^ 2)) / (r ^ 3) ^ 2) r := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub] using
      ((hμ.const_mul 2).fun_mul hq).fun_div (hasDerivAt_pow 3 r) (pow_ne_zero 3 hr.ne')
  have hBeq : (fun y => 2 * μ y * deriv (fun z => v z / z) y / y) =ᶠ[𝓝 r]
      (fun y => (2 * μ y * q y) / y ^ 3) := by
    filter_upwards [eventually_gt_nhds hr, hv] with y hy h
    rw [(speed_ratio_derivative hy.ne' h).deriv]
    dsimp only [q]
    field_simp
  have hb := hb₀.congr_of_eventuallyEq hBeq
  refine ⟨ha.differentiableAt, hb.differentiableAt, ?_⟩
  rw [ha.deriv, hb.deriv, (speed_ratio_derivative hr.ne' hv.self_of_nhds).deriv]
  have hpow : μ r = ρ r * (ρ r) ^ (θ - 1) := by
    change (ρ r) ^ θ = ρ r * (ρ r) ^ (θ - 1)
    rw [Real.rpow_sub_one hpos.ne' θ, ← mul_div_assoc, mul_div_cancel_left₀ _ hpos.ne']
  change _ + _ + 4 * (2 * μ r * (q r / r ^ 2) / r) = _
  rw [hpow]
  unfold profileViscosity
  simp only [q, μr, Real.rpow_eq_pow]
  field_simp [hr.ne', hpos.ne']
  ring

/-- At a positive radius the stress divergence is the radial viscous
acceleration times the density and the radial unit vector. -/
theorem divergence_stress_radial_speed {θ t : ℝ} {x : Point} {ρ v : ℝ → ℝ → ℝ}
    (hx : 0 < radius x) (hρ : DifferentiableAt ℝ (ρ t) (radius x))
    (hpos : 0 < ρ t (radius x))
    (hv : ∀ᶠ r in 𝓝 (radius x), DifferentiableAt ℝ (v t) r)
    (hvv : DifferentiableAt ℝ (deriv (v t)) (radius x)) (i : Fin 3) :
    (∑ j, spaceDeriv j (stress θ (fun z => ρ z.1 (radius z.2))
      (fun z l => v z.1 (radius z.2) / radius z.2 * z.2 l) i j) (t, x)) =
      (ρ t (radius x) * profileViscosity θ (ρ t) (v t) (radius x) / radius x) * x i := by
  have hk : ∀ᶠ r in 𝓝 (radius x), DifferentiableAt ℝ (fun y => v t y / y) r := by
    filter_upwards [eventually_gt_nhds hx, hv] with r hr h
    exact (speed_ratio_derivative hr.ne' h).differentiableAt
  obtain ⟨hA, hB, hStress⟩ := radial_stress_coefficients (θ := θ) hx hρ hpos hv hvv
  have hdiv := divergence_stress_radial (θ := θ) (t := t) (ρ := ρ)
    (k := fun s y => v s y / y) hx hk rfl rfl hA hB i
  exact hdiv.trans (congrArg (fun c : ℝ => c * x i) hStress)

/-- At a positive radius, the compressible radial speed equation is the
Cartesian momentum equation with the same density-dependent stress. -/
theorem momentumForce_radial_speed {θ t : ℝ} {x : Point} {ρ v : ℝ → ℝ → ℝ}
    (hx : 0 < radius x) (hρ : DifferentiableAt ℝ (ρ t) (radius x))
    (hpos : 0 < ρ t (radius x)) (hv : ∀ᶠ r in 𝓝 (radius x), DifferentiableAt ℝ (v t) r)
    (hvv : DifferentiableAt ℝ (deriv (v t)) (radius x))
    (htv : DifferentiableAt ℝ (fun s => v s (radius x)) t) (i : Fin 3) :
    momentumForce θ (fun z => ρ z.1 (radius z.2))
      (fun z => fun j => v z.1 (radius z.2) / radius z.2 * z.2 j) (t, x) i =
      radialMomentumResidual θ ρ v t (radius x) / radius x * x i := by
  let r := radius x
  let k (s y : ℝ) := v s y / y
  let A (y : ℝ) := 2 * (ρ t y) ^ θ * k t y
  let B (y : ℝ) := 2 * (ρ t y) ^ θ * deriv (k t) y / y
  have hr : r ≠ 0 := hx.ne'
  have hd : ρ t r ≠ 0 := hpos.ne'
  have hk : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ (k t) y := by
    filter_upwards [eventually_gt_nhds hx, hv] with y hy h
    exact (speed_ratio_derivative hy.ne' h).differentiableAt
  have hkt : HasDerivAt (fun s => k s r) (deriv (fun s => v s r) t / r) t := htv.hasDerivAt.div_const r
  have hg : gamma ≠ 0 := by norm_num [gamma]
  have hp' : HasDerivAt (fun y => pressure (ρ t y))
      (deriv (ρ t) r * (ρ t r) ^ (gamma - 1)) r := by
    apply ((hρ.hasDerivAt.rpow_const (p := gamma) (Or.inl hpos.ne')).div_const gamma).congr_deriv
    field_simp [hg]
    ring
  have hp : (ρ t r) ^ (gamma - 1) = ρ t r * (ρ t r) ^ (gamma - 2) := by
    rw [show gamma - 2 = (gamma - 1) - 1 by ring, Real.rpow_sub_one hd (gamma - 1),
      ← mul_div_assoc, mul_div_cancel_left₀ _ hd]
  obtain ⟨hA, hB, hStress⟩ := radial_stress_coefficients (θ := θ) hx hρ hpos hv hvv
  change DifferentiableAt ℝ A r at hA
  change DifferentiableAt ℝ B r at hB
  change deriv A r / r + r * deriv B r + 4 * B r = _ at hStress
  have hkr := (speed_ratio_derivative hx.ne' hv.self_of_nhds).deriv
  change deriv (k t) r = _ at hkr
  change momentumForce θ (fun z => ρ z.1 (radius z.2))
    (fun z j => k z.1 (radius z.2) * z.2 j) (t, x) i = radialMomentumResidual θ ρ v t r / r * x i
  rw [momentumForce_radial hx hk hkt.differentiableAt hp'.differentiableAt rfl rfl hA hB i]
  change ((_ * (deriv (fun s => k s r) t + k t r * (r * deriv (k t) r + k t r)) +
    deriv (fun s => pressure (ρ t s)) r / r - (deriv A r / r + r * deriv B r + 4 * B r)) /
    ρ t r) * x i = _
  rw [hkt.deriv, hp'.deriv, hStress, hp, hkr]
  unfold radialMomentumResidual
  dsimp only [k]
  field_simp [hd, hr]
  ring

end

end RadialImplosion
