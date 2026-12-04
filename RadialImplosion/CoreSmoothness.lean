module

public import RadialImplosion.CoreEquations
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace RadialImplosion

noncomputable section

private theorem contDiff_radius_sq : ContDiff ℝ ∞ (fun x : Point => radius x ^ 2) := by
  simp only [radius_sq]
  fun_prop

theorem contDiffAt_radius {x : Point} (hx : 0 < radius x) : ContDiffAt ℝ ∞ radius x := by
  have h : ContDiffAt ℝ ∞ (fun x : Point => ∑ i, (x i) ^ 2) x := by fun_prop
  exact h.sqrt (by rw [← radius_sq]; exact pow_ne_zero 2 hx.ne')

variable [ProfileNormalization]

private def normalizedCoreRadius (T θ : ℝ) (z : SpaceTime) : ℝ :=
  similarityCoordinate T θ z.1 (radius z.2) / radiusScale θ

private theorem core_time_contDiffAt {T : ℝ} {z : SpaceTime} (ht : z.1 < T) (p : ℝ) :
    ContDiffAt ℝ ∞ (fun w : SpaceTime => (T - w.1) ^ p) z :=
  (contDiffAt_const.sub contDiff_fst.contDiffAt).rpow_const_of_ne (sub_pos.mpr ht).ne'

/-- The even density profile and the odd radial speed profile give smooth
Cartesian fields at the center as well as at positive radius. -/
theorem core_smooth_of_center {T θ η : ℝ} {R V R₀ V₀ : ℝ → ℝ}
    (hη : 0 < η) (hR : ContDiffOn ℝ ∞ R (Ioi 0)) (hV : ContDiffOn ℝ ∞ V (Ioi 0))
    (hR₀ : ContDiffAt ℝ ∞ R₀ 0) (hV₀ : ContDiffAt ℝ ∞ V₀ 0)
    (hReven : ∀ r ∈ Ico (0 : ℝ) η, R r = R₀ (r ^ 2))
    (hVodd : ∀ r ∈ Ico (0 : ℝ) η, V r = r * V₀ (r ^ 2)) :
    ContDiffOn ℝ ∞ (coreDensity T θ R) (Iio T ×ˢ (univ : Set Point)) ∧
      ContDiffOn ℝ ∞ (coreVelocity T θ V) (Iio T ×ˢ (univ : Set Point)) := by
  suffices h : ∀ z : SpaceTime, z.1 < T →
      ContDiffAt ℝ ∞ (coreDensity T θ R) z ∧ ContDiffAt ℝ ∞ (coreVelocity T θ V) z from
    ⟨fun z hz => (h z hz.1).1.contDiffWithinAt, fun z hz => (h z hz.1).2.contDiffWithinAt⟩
  intro z ht
  let ξ := normalizedCoreRadius T θ
  have ht₁ := core_time_contDiffAt ht (-a θ)
  have ht₂ := core_time_contDiffAt ht (b θ - 1)
  have ht₃ := core_time_contDiffAt ht (-b θ)
  have hk := radiusScale_pos θ
  by_cases hr : 0 < radius z.2
  · have hrad : ContDiffAt ℝ ∞ (fun w : SpaceTime => radius w.2) z :=
      (contDiffAt_radius hr).comp z contDiff_snd.contDiffAt
    have hξ : ContDiffAt ℝ ∞ ξ z := (hrad.mul ht₃).div_const _
    have hξpos : 0 < ξ z := div_pos (similarityCoordinate_pos ht hr) hk
    have hrc := (hR (ξ z) hξpos).contDiffAt (isOpen_Ioi.mem_nhds hξpos)
    have hvc := (hV (ξ z) hξpos).contDiffAt (isOpen_Ioi.mem_nhds hξpos)
    refine ⟨ht₁.mul ((contDiffAt_const (c := densityScale θ)).mul (hrc.comp z hξ)), ?_⟩
    apply contDiffAt_pi.mpr
    intro i
    let π : Point →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hp : ContDiffAt ℝ ∞ (fun w : SpaceTime => w.2 i) z :=
      π.contDiff.contDiffAt.comp z contDiff_snd.contDiffAt
    exact ((ht₂.mul ((contDiffAt_const (c := radiusScale θ)).mul (hvc.comp z hξ))).div hrad hr.ne').mul hp
  · have hrz : radius z.2 = 0 := le_antisymm (le_of_not_gt hr) (radius_nonneg _)
    have hξz : ξ z = 0 := by simp [ξ, normalizedCoreRadius, similarityCoordinate, hrz]
    have hradc : Continuous (fun w : SpaceTime => radius w.2) := continuous_radius.comp continuous_snd
    have hξc : ContinuousAt ξ z := (hradc.continuousAt.mul ht₃.continuousAt).div_const _
    have hξnear : ∀ᶠ w in 𝓝 z, ξ w ∈ Ico (0 : ℝ) η := by
      have hsmall : ξ z < η := by rwa [hξz]
      filter_upwards [continuous_fst.continuousAt.eventually (eventually_lt_nhds ht),
        hξc.eventually (eventually_lt_nhds hsmall)] with w hw hs
      exact ⟨div_nonneg (mul_nonneg (radius_nonneg _) (Real.rpow_nonneg (sub_nonneg.mpr hw.le) _))
        hk.le, hs⟩
    let q (w : SpaceTime) := (ξ w) ^ 2
    have hq₀ : q z = 0 := by simp [q, hξz]
    have hq : ContDiffAt ℝ ∞ q z := by
      have he : q = fun w : SpaceTime => radius w.2 ^ 2 * (((T - w.1) ^ (-b θ)) / radiusScale θ) ^ 2 := by
        funext w
        unfold q ξ normalizedCoreRadius similarityCoordinate
        ring
      rw [he]
      exact (contDiff_radius_sq.contDiffAt.comp z contDiff_snd.contDiffAt).mul ((ht₃.div_const _).pow 2)
    have hRc : ContDiffAt ℝ ∞ (fun w => R₀ (q w)) z := by
      have h := hR₀
      rw [← hq₀] at h
      exact h.comp z hq
    have hVc : ContDiffAt ℝ ∞ (fun w => V₀ (q w)) z := by
      have h := hV₀
      rw [← hq₀] at h
      exact h.comp z hq
    refine ⟨(ht₁.mul ((contDiffAt_const (c := densityScale θ)).mul hRc)).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [hξnear] with w hw
      change (T - w.1) ^ (-a θ) * (densityScale θ * R (ξ w)) = _
      rw [hReven _ hw]
    · apply contDiffAt_pi.mpr
      intro i
      let π : Point →L[ℝ] ℝ := ContinuousLinearMap.proj i
      have hp : ContDiffAt ℝ ∞ (fun w : SpaceTime => w.2 i) z :=
        π.contDiff.contDiffAt.comp z contDiff_snd.contDiffAt
      apply (((ht₂.mul ht₃).mul hVc).mul hp).congr_of_eventuallyEq
      filter_upwards [hξnear] with w hw
      change (T - w.1) ^ (b θ - 1) * (radiusScale θ * V (ξ w)) / radius w.2 * w.2 i =
        ((T - w.1) ^ (b θ - 1) * (T - w.1) ^ (-b θ) * V₀ (q w)) * w.2 i
      by_cases hwz : radius w.2 = 0
      · have hw' : w.2 = 0 := norm_eq_zero.mp <| le_antisymm
          ((norm_le_radius _).trans hwz.le) (norm_nonneg _)
        simp [hw']
      · rw [hVodd _ hw]
        have hscale : radiusScale θ * ξ w = radius w.2 * (T - w.1) ^ (-b θ) := by
          dsimp only [ξ, normalizedCoreRadius, similarityCoordinate]
          rw [mul_comm, div_mul_cancel₀ _ hk.ne']
        rw [← mul_assoc (radiusScale θ), hscale]
        field_simp [hwz]
        ring

/-- A positive normalized profile with the regular center of §2 produces
an exact solution of both unforced equations up to the collapse time. -/
theorem core_solves_of_regular_center {T θ η : ℝ} {R V R₀ V₀ : ℝ → ℝ}
    (hθ : θ ∈ parameterInterval) (hη : 0 < η)
    (hR : ContDiffOn ℝ ∞ R (Ioi 0)) (hV : ContDiffOn ℝ ∞ V (Ioi 0))
    (hR₀ : ContDiffAt ℝ ∞ R₀ 0) (hV₀ : ContDiffAt ℝ ∞ V₀ 0)
    (hReven : ∀ r ∈ Ico (0 : ℝ) η, R r = R₀ (r ^ 2))
    (hVodd : ∀ r ∈ Ico (0 : ℝ) η, V r = r * V₀ (r ^ 2))
    (hpos : ∀ ξ ≥ 0, 0 < R ξ)
    (hMass : ∀ ξ > 0, normalizedMassResidual θ R V ξ = 0)
    (hMomentum : ∀ ξ > 0, normalizedMomentumResidual θ R V ξ = 0) :
    solvesMass T (coreDensity T θ R) (coreVelocity T θ V) ∧
      solvesMomentum T θ (coreDensity T θ R) (coreVelocity T θ V) (fun _ => 0) := by
  obtain ⟨hρ, hu⟩ := core_smooth_of_center (T := T) (θ := θ) hη hR hV hR₀ hV₀ hReven hVodd
  exact core_solves_from_profile hθ hR hV hpos hMass hMomentum hρ hu

end

end RadialImplosion
