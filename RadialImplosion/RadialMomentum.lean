module

public import RadialImplosion.RadialStress
public import RadialImplosion.AnnularForce
import Mathlib.Tactic

@[expose] public section

open Filter Finset Set
open scoped Topology

namespace RadialImplosion

noncomputable section

theorem spaceDeriv_radial_scalar {x : Point} {A : ℝ → ℝ} (hx : 0 < radius x)
    (hA : DifferentiableAt ℝ A (radius x)) (t : ℝ) (i : Fin 3) :
    spaceDeriv i (fun z => A (radius z.2)) (t, x) = deriv A (radius x) * (x i / radius x) := by
  have ha : HasDerivAt A (deriv A (radius x)) (radius (x + (0 : ℝ) • axis i)) := by
    simpa only [zero_smul, add_zero] using hA.hasDerivAt
  exact (ha.comp 0 (radius_along_axis hx i)).deriv

/-- Divergence of the actual Cartesian stress, using its radial coefficients. -/
theorem divergence_stress_radial {θ t : ℝ} {x : Point} {ρ k : ℝ → ℝ → ℝ}
    (hx : 0 < radius x) (hk : ∀ᶠ r in 𝓝 (radius x), DifferentiableAt ℝ (k t) r)
    {A B : ℝ → ℝ} (hAeq : A = fun r => 2 * (ρ t r) ^ θ * k t r)
    (hBeq : B = fun r => 2 * (ρ t r) ^ θ * deriv (k t) r / r)
    (hA : DifferentiableAt ℝ A (radius x)) (hB : DifferentiableAt ℝ B (radius x)) (i : Fin 3) :
    (∑ j, spaceDeriv j (stress θ (fun z => ρ z.1 (radius z.2))
      (fun z => fun l => k z.1 (radius z.2) * z.2 l) i j) (t, x)) =
        (deriv A (radius x) / radius x + radius x * deriv B (radius x) + 4 * B (radius x)) * x i := by
  rw [← divergence_radial_tensor hx hA hB i]
  apply sum_congr rfl
  intro j _
  apply Filter.EventuallyEq.deriv_eq
  have hh : Continuous (fun h : ℝ => radius (x + h • axis j)) :=
    continuous_radius.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hlim : Tendsto (fun h : ℝ => radius (x + h • axis j)) (𝓝 0) (𝓝 (radius x)) := by
    simpa only [zero_smul, add_zero] using (hh.continuousAt (x := 0)).tendsto
  filter_upwards [hlim.eventually (eventually_gt_nhds hx), hlim.eventually hk] with h hh hkh
  rw [hAeq, hBeq]
  exact stress_radial_velocity (ρ := ρ t) (θ := θ) (t := 0) hh hkh i j

theorem radial_advection {t : ℝ} {x : Point} {k : ℝ → ℝ}
    (hx : 0 < radius x) (hk : DifferentiableAt ℝ k (radius x)) (i : Fin 3) :
    (∑ j, (k (radius x) * x j) * spaceDeriv j
      (fun z => k (radius z.2) * z.2 i) (t, x)) =
      k (radius x) * (radius x * deriv k (radius x) + k (radius x)) * x i := by
  simp only [spaceDeriv_radial_component hx hk]
  have hdiag : (∑ j : Fin 3, if i = j then k (radius x) ^ 2 * x j else 0) =
      k (radius x) ^ 2 * x i := by simp
  calc
    _ = ∑ j : Fin 3, ((k (radius x) * deriv k (radius x) / radius x * x i) * (x j) ^ 2 +
        (if i = j then k (radius x) ^ 2 * x j else 0)) := by
      apply sum_congr rfl
      intro j _
      split_ifs <;> ring
    _ = _ := by
      rw [sum_add_distrib, hdiag, ← mul_sum, ← radius_sq]
      field_simp

/-- At positive radius the momentum residual per unit mass is a single
scalar times the position vector. -/
theorem momentumForce_radial {θ t : ℝ} {x : Point} {ρ k : ℝ → ℝ → ℝ}
    (hx : 0 < radius x) (hk : ∀ᶠ r in 𝓝 (radius x), DifferentiableAt ℝ (k t) r)
    (htk : DifferentiableAt ℝ (fun s => k s (radius x)) t)
    (hp : DifferentiableAt ℝ (fun r => pressure (ρ t r)) (radius x))
    {A B : ℝ → ℝ} (hAeq : A = fun r => 2 * (ρ t r) ^ θ * k t r)
    (hBeq : B = fun r => 2 * (ρ t r) ^ θ * deriv (k t) r / r)
    (hA : DifferentiableAt ℝ A (radius x)) (hB : DifferentiableAt ℝ B (radius x)) (i : Fin 3) :
    let r := radius x
    momentumForce θ (fun z => ρ z.1 (radius z.2)) (fun z => fun l => k z.1 (radius z.2) * z.2 l)
      (t, x) i =
    ((ρ t r * (deriv (fun s => k s r) t + k t r * (r * deriv (k t) r + k t r)) +
        deriv (fun s => pressure (ρ t s)) r / r - (deriv A r / r + r * deriv B r + 4 * B r)) /
      ρ t r) * x i := by
  dsimp only [momentumForce]
  have ht : timeDeriv (fun z => k z.1 (radius z.2) * z.2 i) (t, x) =
      deriv (fun s => k s (radius x)) t * x i := (htk.hasDerivAt.mul_const _).deriv
  have hadv : (∑ j, k t (radius x) * x j * spaceDeriv j
      (fun z => k z.1 (radius z.2) * z.2 i) (t, x)) =
      k t (radius x) * (radius x * deriv (k t) (radius x) + k t (radius x)) * x i :=
    radial_advection hx hk.self_of_nhds i
  have hpres : spaceDeriv i (fun z => pressure (ρ z.1 (radius z.2))) (t, x) =
      deriv (fun s => pressure (ρ t s)) (radius x) * (x i / radius x) :=
    spaceDeriv_radial_scalar hx hp t i
  rw [ht, hadv, hpres, divergence_stress_radial hx hk hAeq hBeq hA hB i]
  ring

end

end RadialImplosion
