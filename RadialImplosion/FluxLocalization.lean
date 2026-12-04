module

public import RadialImplosion.CoreTail
public import RadialImplosion.MassFlux
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace RadialImplosion

noncomputable section

def densityWithCutoff (ρInf : ℝ) (χ : ℝ → ℝ) (ρ P : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  ρInf + χ r * (ρ t r - ρInf) + deriv χ r * P t r

def speedWithCutoff (ρInf : ℝ) (χ : ℝ → ℝ) (ρ v P : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  χ r * (ρ t r * v t r) / densityWithCutoff ρInf χ ρ P t r

/-- Cutting off the flux introduces a single source in the continuity
equation. The time derivative of the density correction cancels it. -/
theorem cartesian_mass_of_cutoff_flux {ρInf t : ℝ} {χ : ℝ → ℝ} {ρ v P : ℝ → ℝ → ℝ} {x : Point}
    (hx : 0 < radius x)
    (hχ : DifferentiableAt ℝ χ (radius x))
    (hρt : DifferentiableAt ℝ (fun s => ρ s (radius x)) t)
    (hflux : DifferentiableAt ℝ (fun r => ρ t r * v t r) (radius x))
    (hcorrection : HasDerivAt (fun s => deriv χ (radius x) * P s (radius x))
      (-(deriv χ (radius x) * (ρ t (radius x) * v t (radius x)))) t)
    (hpos : ∀ᶠ r in 𝓝 (radius x), densityWithCutoff ρInf χ ρ P t r ≠ 0)
    (hmass : radius x ^ 2 * deriv (fun s => ρ s (radius x)) t +
      deriv (fun r => r ^ 2 * (ρ t r * v t r)) (radius x) = 0) :
    cartesianMassResidual
      (fun z => densityWithCutoff ρInf χ ρ P z.1 (radius z.2))
      (fun z i => speedWithCutoff ρInf χ ρ v P z.1 (radius z.2) / radius z.2 * z.2 i)
      (t, x) = 0 := by
  let r := radius x
  let flux (s : ℝ) := ρ t s * v t s
  let D := densityWithCutoff ρInf χ ρ P
  let W := speedWithCutoff ρInf χ ρ v P
  have heq : (fun s => D t s * W t s) =ᶠ[𝓝 r] fun s => χ s * flux s := by
    filter_upwards [hpos] with s hs
    change D t s * (χ s * flux s / D t s) = _
    rw [← mul_div_assoc, mul_comm (D t s), mul_div_cancel_right₀ _ hs]
  have hd := (((hρt.hasDerivAt.sub_const ρInf).const_mul (χ r)).const_add ρInf).fun_add hcorrection
  have ht : HasDerivAt (fun s => D s r)
      (χ r * deriv (fun s => ρ s r) t - deriv χ r * flux r) t := by
    simpa only [D, densityWithCutoff, sub_eq_add_neg, flux] using hd
  have hweighted : DifferentiableAt ℝ (fun s => s ^ 2 * flux s) r :=
    (differentiableAt_id.pow 2).mul hflux
  have hw := hχ.hasDerivAt.mul hweighted.hasDerivAt
  have heqWeighted :
      (fun s => χ s * (s ^ 2 * flux s)) =ᶠ[𝓝 r] fun s => s ^ 2 * (D t s * W t s) := by
    filter_upwards [heq] with s hs
    rw [hs]
    ring
  have hdFlux : DifferentiableAt ℝ (fun s => D t s * W t s) r :=
    (hχ.mul hflux).congr_of_eventuallyEq heq
  apply cartesian_mass_of_weighted_mass hx hdFlux
  rw [ht.deriv, (hw.congr_of_eventuallyEq heqWeighted.symm).deriv]
  change r ^ 2 * (χ r * deriv (fun s => ρ s r) t - deriv χ r * flux r) +
    (deriv χ r * (r ^ 2 * flux r) + χ r * deriv (fun s => s ^ 2 * flux s) r) = 0
  linear_combination χ r * hmass

variable [ProfileNormalization]

/-- The tail written in the physical radius and time. -/
def tailDensity (T θ : ℝ) (φ : ℝ → ℝ) (t r : ℝ) : ℝ :=
  densityScale θ * (r / radiusScale θ) ^ (-beta θ) * φ (coreTailCoordinate T θ t r)

def physicalTailSpeed (T θ : ℝ) (ψ : ℝ → ℝ) (t r : ℝ) : ℝ :=
  radiusScale θ * (r / radiusScale θ) ^ (-sigma θ) * ψ (coreTailCoordinate T θ t r)

def tailFluxScale (θ r : ℝ) : ℝ :=
  (densityScale θ * (r / radiusScale θ) ^ (-beta θ)) *
    (radiusScale θ * (r / radiusScale θ) ^ (-sigma θ)) /
      (r / radiusScale θ) ^ (-(b θ)⁻¹)

/-- A time primitive of minus the flux, expressed using a scalar primitive
in the compactified coordinate. No integral reaches the singular center. -/
def tailFluxPrimitive (T θ : ℝ) (φ ψ : ℝ → ℝ) (t r : ℝ) : ℝ :=
  tailFluxScale θ r * (-massCorrection (fun s => φ s * ψ s) 0 (coreTailCoordinate T θ t r))

theorem tailFluxPrimitive_at_collapse (T θ : ℝ) (φ ψ : ℝ → ℝ) (r : ℝ) :
    tailFluxPrimitive T θ φ ψ T r = 0 := by
  simp [tailFluxPrimitive, coreTailCoordinate, massCorrection]

theorem tailFluxPrimitive_hasDerivAt {T θ t r : ℝ} {φ ψ : ℝ → ℝ}
    (hr : 0 < r) (hφ : Continuous φ) (hψ : Continuous ψ) :
    HasDerivAt (fun s => tailFluxPrimitive T θ φ ψ s r)
      (-(tailDensity T θ φ t r * physicalTailSpeed T θ ψ t r)) t := by
  let c := (r / radiusScale θ) ^ (-(b θ)⁻¹)
  have hc : c ≠ 0 := (Real.rpow_pos_of_pos (div_pos hr (radiusScale_pos θ)) _).ne'
  have ht : HasDerivAt (fun s => coreTailCoordinate T θ s r) (-c) t := by
    simpa only [coreTailCoordinate, c, mul_neg, mul_one, id_eq] using
      (((hasDerivAt_id t).const_sub T).const_mul c)
  have hp := (massCorrection_hasDerivAt (rate := fun s => φ s * ψ s)
    (T := 0) (t := coreTailCoordinate T θ t r)
    (hφ.mul hψ)).fun_neg.comp t ht
  have hp' : HasDerivAt (fun s => tailFluxPrimitive T θ φ ψ s r)
      (tailFluxScale θ r *
        (φ (coreTailCoordinate T θ t r) * ψ (coreTailCoordinate T θ t r) * -c)) t := by
    simpa only [tailFluxPrimitive, Function.comp_apply, Pi.mul_apply, neg_neg] using
      hp.const_mul (tailFluxScale θ r)
  apply hp'.congr_deriv
  unfold tailFluxScale tailDensity physicalTailSpeed
  change _ / c * (_ * -c) = _
  field_simp [hc]

theorem tailFluxPrimitive_contDiffAt {T θ : ℝ} {φ ψ : ℝ → ℝ} {z : ℝ × ℝ}
    (hr : 0 < z.2) (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => tailFluxPrimitive T θ φ ψ y.1 y.2) z := by
  have hqr : 0 < z.2 / radiusScale θ := div_pos hr (radiusScale_pos θ)
  have hq : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => y.2 / radiusScale θ) z :=
    contDiff_snd.contDiffAt.div_const _
  have hs := hq.rpow_const_of_ne (p := -(b θ)⁻¹) hqr.ne'
  have hc : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => coreTailCoordinate T θ y.1 y.2) z :=
    hs.mul (contDiffAt_const.sub contDiff_fst.contDiffAt)
  have hscale : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => tailFluxScale θ y.2) z := by
    apply ContDiffAt.div _ hs (Real.rpow_pos_of_pos hqr _).ne'
    exact ((contDiffAt_const (c := densityScale θ)).mul
      (hq.rpow_const_of_ne hqr.ne')).mul ((contDiffAt_const (c := radiusScale θ)).mul
        (hq.rpow_const_of_ne hqr.ne'))
  have hp : ContDiff ℝ ∞ (massCorrection (fun s => φ s * ψ s) 0) :=
    contDiffOn_univ.mp (massCorrection_contDiffOn isOpen_univ (hφ.continuous.mul hψ.continuous)
      (hφ.mul hψ).contDiffOn)
  simpa only [tailFluxPrimitive, Function.comp_apply] using hscale.mul (hp.neg.contDiffAt.comp z hc)

end

end RadialImplosion
