module

public import RadialImplosion.CoreSmoothness
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace RadialImplosion

variable [ProfileNormalization]

noncomputable section

/-- The tail parameter in physical coordinates. At fixed positive radius
it is a smooth multiple of the remaining time. -/
def coreTailCoordinate (T θ t r : ℝ) : ℝ :=
  (r / radiusScale θ) ^ (-(b θ)⁻¹) * (T - t)

theorem coreTailCoordinate_eq {T θ t r : ℝ} (hθ : θ ∈ parameterInterval)
    (ht : t < T) (hr : 0 < r) :
    (similarityCoordinate T θ t r / radiusScale θ) ^ (-(b θ)⁻¹) = coreTailCoordinate T θ t r := by
  have hk := radiusScale_pos θ
  have hτ := sub_pos.mpr ht
  have hb : b θ ≠ 0 := by linarith [(scale_bounds hθ).2.2.1]
  rw [similarityCoordinate, mul_comm r, mul_div_assoc, mul_comm ((T - t) ^ (-b θ)),
    Real.mul_rpow (div_nonneg hr.le hk.le) (Real.rpow_nonneg hτ.le _), ← Real.rpow_mul hτ.le,
    show (-b θ) * (-(b θ)⁻¹) = 1 by simp [hb], Real.rpow_one]
  rfl

private theorem coreTail_power_factor {τ c B : ℝ} (hτ : 0 < τ) (hc : 0 < c) (p : ℝ) :
    τ ^ (-B * p) * (c * τ ^ (-B)) ^ (-p) = c ^ (-p) := by
  rw [Real.mul_rpow hc.le (Real.rpow_nonneg hτ.le _), ← Real.rpow_mul hτ.le]
  calc
    _ = c ^ (-p) * (τ ^ (-B * p) * τ ^ ((-B) * (-p))) := by ring
    _ = _ := by rw [← Real.rpow_add hτ, show -B * p + (-B) * (-p) = 0 by ring, Real.rpow_zero, mul_one]

theorem coreDensity_tail_value {T θ t : ℝ} {x : Point} {R φ : ℝ → ℝ}
    (hθ : θ ∈ parameterInterval) (ht : t < T) (hx : 0 < radius x)
    (hR : let z := similarityCoordinate T θ t (radius x) / radiusScale θ
          R z = z ^ (-beta θ) * φ (z ^ (-(b θ)⁻¹))) :
    coreDensity T θ R (t, x) = densityScale θ * (radius x / radiusScale θ) ^ (-beta θ) *
      φ (coreTailCoordinate T θ t (radius x)) := by
  let r := radius x
  let τ := T - t
  let c := r / radiusScale θ
  let z := similarityCoordinate T θ t r / radiusScale θ
  have hz : z = c * τ ^ (-b θ) := by dsimp [z, c, τ, similarityCoordinate]; ring
  have hb : b θ ≠ 0 := by linarith [(scale_bounds hθ).2.2.1]
  have ha : -a θ = -b θ * beta θ := by unfold beta; field_simp
  have hφ : z ^ (-(b θ)⁻¹) = coreTailCoordinate T θ t r := coreTailCoordinate_eq hθ ht hx
  change R z = _ at hR
  change τ ^ (-a θ) * (densityScale θ * R z) = _
  rw [hR, hφ, ha]
  calc
    _ = densityScale θ * (τ ^ (-b θ * beta θ) * z ^ (-beta θ)) * φ (coreTailCoordinate T θ t r) := by ring
    _ = _ := by rw [hz, coreTail_power_factor (sub_pos.mpr ht) (div_pos hx (radiusScale_pos θ))]

theorem coreVelocity_tail_value {T θ t : ℝ} {x : Point} {V ψ : ℝ → ℝ}
    (hθ : θ ∈ parameterInterval) (ht : t < T) (hx : 0 < radius x)
    (hV : let z := similarityCoordinate T θ t (radius x) / radiusScale θ
          V z = z ^ (-sigma θ) * ψ (z ^ (-(b θ)⁻¹))) (i : Fin 3) :
    coreVelocity T θ V (t, x) i = radiusScale θ * (radius x / radiusScale θ) ^ (-sigma θ) *
      ψ (coreTailCoordinate T θ t (radius x)) / radius x * x i := by
  let r := radius x
  let τ := T - t
  let c := r / radiusScale θ
  let z := similarityCoordinate T θ t r / radiusScale θ
  have hz : z = c * τ ^ (-b θ) := by dsimp [z, c, τ, similarityCoordinate]; ring
  have hb : b θ ≠ 0 := by linarith [(scale_bounds hθ).2.2.1]
  have ha : b θ - 1 = -b θ * sigma θ := by unfold sigma; field_simp; ring
  have hψ : z ^ (-(b θ)⁻¹) = coreTailCoordinate T θ t r := coreTailCoordinate_eq hθ ht hx
  change V z = _ at hV
  change τ ^ (b θ - 1) * (radiusScale θ * V z) / r * x i = _
  rw [hV, hψ, ha]
  calc
    _ = radiusScale θ * (τ ^ (-b θ * sigma θ) * z ^ (-sigma θ)) *
        ψ (coreTailCoordinate T θ t r) / r * x i := by ring
    _ = _ := by rw [hz, coreTail_power_factor (sub_pos.mpr ht) (div_pos hx (radiusScale_pos θ))]

/-- Smooth extensions of the two scalar tail functions induce smooth
physical extensions through collapse at every fixed positive radius. -/
theorem core_extends_of_smooth_tail {T θ cutoff : ℝ} {R V φ ψ : ℝ → ℝ} {I : Set ℝ}
    (hθ : θ ∈ parameterInterval) (hc : 0 < cutoff) (hI : IsOpen I) (h0 : 0 ∈ I)
    (hφ : ContDiffOn ℝ ∞ φ I) (hψ : ContDiffOn ℝ ∞ ψ I)
    (hR : ∀ z > cutoff, R z = z ^ (-beta θ) * φ (z ^ (-(b θ)⁻¹)))
    (hV : ∀ z > cutoff, V z = z ^ (-sigma θ) * ψ (z ^ (-(b θ)⁻¹)))
    {x : Point} (hx : x ≠ 0) :
    ∃ U : Set SpaceTime, IsOpen U ∧ (T, x) ∈ U ∧ ∃ ρ : ScalarField, ∃ u : VectorField,
      ContDiffOn ℝ ∞ ρ U ∧ ContDiffOn ℝ ∞ u U ∧
      ∀ z ∈ U, z.1 < T → ρ z = coreDensity T θ R z ∧ u z = coreVelocity T θ V z := by
  let r (z : SpaceTime) := radius z.2
  let q (z : SpaceTime) := r z / radiusScale θ
  let s (z : SpaceTime) := coreTailCoordinate T θ z.1 (r z)
  let p := -(b θ)⁻¹
  let U : Set SpaceTime := {z | 0 < r z ∧ s z ∈ I ∧ s z < cutoff ^ p}
  let ρ : ScalarField := fun z => densityScale θ * q z ^ (-beta θ) * φ (s z)
  let u : VectorField := fun z => (radiusScale θ * q z ^ (-sigma θ) * ψ (s z) / r z) • z.2
  have hk := radiusScale_pos θ
  have hq (z : SpaceTime) (hz : 0 < r z) : 0 < q z := div_pos hz hk
  have hrDiff (z : SpaceTime) (hz : 0 < r z) : ContDiffAt ℝ ∞ r z :=
    (contDiffAt_radius hz).comp z contDiff_snd.contDiffAt
  have hqDiff (z : SpaceTime) (hz : 0 < r z) : ContDiffAt ℝ ∞ q z := (hrDiff z hz).div_const _
  have hsDiff (z : SpaceTime) (hz : 0 < r z) : ContDiffAt ℝ ∞ s z :=
    ((hqDiff z hz).rpow_const_of_ne (p := p) (hq z hz).ne').mul (contDiffAt_const.sub contDiff_fst.contDiffAt)
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hr := (hrDiff z hz.1).continuousAt
    have hs := (hsDiff z hz.1).continuousAt
    filter_upwards [hr.eventually (eventually_gt_nhds hz.1), hs.eventually (hI.mem_nhds hz.2.1),
      hs.eventually (eventually_lt_nhds hz.2.2)] with w hw hI' hs'
    exact ⟨hw, hI', hs'⟩
  have hs0 : s (T, x) = 0 := by simp [s, coreTailCoordinate]
  have hx0 : (T, x) ∈ U := ⟨(norm_pos_iff.mpr hx).trans_le (norm_le_radius x),
    hs0 ▸ h0, hs0 ▸ Real.rpow_pos_of_pos hc p⟩
  refine ⟨U, hU, hx0, ρ, u, ?_, ?_, ?_⟩
  · intro z hz
    apply ContDiffAt.contDiffWithinAt
    have hcomp := ((hφ (s z) hz.2.1).contDiffAt (hI.mem_nhds hz.2.1)).comp z (hsDiff z hz.1)
    exact ((contDiffAt_const (c := densityScale θ)).mul
      ((hqDiff z hz.1).rpow_const_of_ne (hq z hz.1).ne')).mul hcomp
  · intro z hz
    apply ContDiffAt.contDiffWithinAt
    have hcomp := ((hψ (s z) hz.2.1).contDiffAt (hI.mem_nhds hz.2.1)).comp z (hsDiff z hz.1)
    have hscalar := ((contDiffAt_const (c := radiusScale θ)).mul
      ((hqDiff z hz.1).rpow_const_of_ne (p := -sigma θ) (hq z hz.1).ne')).mul hcomp
    exact (hscalar.div (hrDiff z hz.1) hz.1.ne').smul contDiff_snd.contDiffAt
  · rintro ⟨t, y⟩ hz ht
    let a := similarityCoordinate T θ t (radius y) / radiusScale θ
    have ha : 0 < a := div_pos (similarityCoordinate_pos ht hz.1) hk
    have hb : 0 < b θ := by linarith [(scale_bounds hθ).2.2.1]
    have hp : p < 0 := neg_lt_zero.mpr (inv_pos.mpr hb)
    have hs : a ^ p = s (t, y) := coreTailCoordinate_eq hθ ht hz.1
    have hc' := (Real.rpow_lt_rpow_iff_of_neg ha hc hp).mp (hs ▸ hz.2.2 : a ^ p < cutoff ^ p)
    refine ⟨(coreDensity_tail_value hθ ht hz.1 (hR a hc')).symm, ?_⟩
    funext i
    exact (coreVelocity_tail_value hθ ht hz.1 (hV a hc') i).symm

private theorem exists_profile_power_bound {cutoff p q : ℝ} {H h : ℝ → ℝ}
    (hc : 0 < cutoff) (hp : 0 ≤ p) (hq : q < 0)
    (hH : ContinuousOn H (Icc 0 cutoff)) (hh : ContinuousOn h (Icc 0 (cutoff ^ q)))
    (htail : ∀ z > cutoff, H z = z ^ (-p) * h (z ^ q)) :
    ∃ C ≥ 0, ∀ z > 0, |H z| ≤ C * z ^ (-p) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  have hB₀ := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hc.le⟩)
  let C := max (B * cutoff ^ p) D
  have hC : 0 ≤ C := (mul_nonneg hB₀ (Real.rpow_nonneg hc.le _)).trans (le_max_left _ _)
  refine ⟨C, hC, fun z hz => ?_⟩
  by_cases hzc : z ≤ cutoff
  · rw [Real.rpow_neg hz.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hz _)]
    have h := hB z ⟨hz.le, hzc⟩
    rw [Real.norm_eq_abs] at h
    exact (mul_le_mul h (Real.rpow_le_rpow hz.le hzc hp) (Real.rpow_nonneg hz.le _) hB₀).trans
      (le_max_left _ _)
  · have hzc' : cutoff < z := lt_of_not_ge hzc
    have harg : z ^ q ∈ Icc 0 (cutoff ^ q) := ⟨Real.rpow_nonneg hz.le _,
      (Real.rpow_le_rpow_iff_of_neg hz hc hq).mpr hzc'.le⟩
    rw [htail z hzc', abs_mul, abs_of_nonneg (Real.rpow_nonneg hz.le _), mul_comm C]
    have h := hD _ harg
    rw [Real.norm_eq_abs] at h
    exact mul_le_mul_of_nonneg_left (h.trans (le_max_right _ _)) (Real.rpow_nonneg hz.le _)

private theorem coreRadius_power {T θ t r p : ℝ} (ht : t < T) (hr : 0 < r) :
    (T - t) ^ (-b θ * p) * (similarityCoordinate T θ t r / radiusScale θ) ^ (-p) =
      radiusScale θ ^ p * r ^ (-p) := by
  have hk := radiusScale_pos θ
  have harg : similarityCoordinate T θ t r / radiusScale θ = r / radiusScale θ * (T - t) ^ (-b θ) := by
    unfold similarityCoordinate
    ring
  rw [harg, coreTail_power_factor (sub_pos.mpr ht) (div_pos hr hk), Real.div_rpow hr.le hk.le,
    Real.rpow_neg hk.le, div_inv_eq_mul, mul_comm]

/-- Uniform power bounds needed by the energy estimate. Continuity on the
two compact profile intervals and the tail identities give the constants. -/
theorem exists_core_power_bounds {T θ cutoff : ℝ} {R V φ ψ : ℝ → ℝ}
    (hθ : θ ∈ parameterInterval) (hc : 0 < cutoff)
    (hR : ContinuousOn R (Icc 0 cutoff)) (hV : ContinuousOn V (Icc 0 cutoff))
    (hφ : ContinuousOn φ (Icc 0 (cutoff ^ (-(b θ)⁻¹))))
    (hψ : ContinuousOn ψ (Icc 0 (cutoff ^ (-(b θ)⁻¹))))
    (hRtail : ∀ z > cutoff, R z = z ^ (-beta θ) * φ (z ^ (-(b θ)⁻¹)))
    (hVtail : ∀ z > cutoff, V z = z ^ (-sigma θ) * ψ (z ^ (-(b θ)⁻¹))) :
    ∃ Cρ ≥ 0, ∃ Cu ≥ 0, ∀ t < T, ∀ x : Point, 0 < radius x →
      coreDensity T θ R (t, x) ≤ Cρ * radius x ^ (-beta θ) ∧
      radius (coreVelocity T θ V (t, x)) ≤ Cu * radius x ^ (-sigma θ) := by
  obtain ⟨ha, _, hb, hb'⟩ := scale_bounds hθ
  have hb₀ : 0 < b θ := by linarith
  have hp : -(b θ)⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hb₀)
  have hβ : 0 ≤ beta θ := div_nonneg ha.le hb₀.le
  have hσ : 0 ≤ sigma θ := div_nonneg (sub_nonneg.mpr hb'.le) hb₀.le
  obtain ⟨A, hA, hAr⟩ := exists_profile_power_bound hc hβ hp hR hφ hRtail
  obtain ⟨B, hB, hBr⟩ := exists_profile_power_bound hc hσ hp hV hψ hVtail
  let k := radiusScale θ
  let c := densityScale θ
  have hk : 0 < k := radiusScale_pos θ
  have hd : 0 < c := densityScale_pos θ
  refine ⟨c * A * k ^ (beta θ), by positivity, k * B * k ^ (sigma θ), by positivity, ?_⟩
  intro t ht x hx
  let τ := T - t
  let r := radius x
  let z := similarityCoordinate T θ t r / k
  have hτ : 0 < τ := sub_pos.mpr ht
  have hz : 0 < z := div_pos (similarityCoordinate_pos ht hx) hk
  have hRbound : R z ≤ A * z ^ (-beta θ) := (le_abs_self _).trans (hAr z hz)
  have hbd : -a θ = -b θ * beta θ := by unfold beta; field_simp
  have hbs : b θ - 1 = -b θ * sigma θ := by unfold sigma; field_simp; ring
  constructor
  · change τ ^ (-a θ) * (c * R z) ≤ _
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRbound hd.le)
      (Real.rpow_nonneg hτ.le _)).trans_eq
    calc
      _ = c * A * (τ ^ (-b θ * beta θ) * z ^ (-beta θ)) := by rw [hbd]; ring
      _ = _ := by
        rw [coreRadius_power ht hx] <;> ring
  · have hu : coreVelocity T θ V (t, x) = (τ ^ (b θ - 1) * (k * V z) / r) • x := rfl
    rw [hu, radius_smul, abs_div, abs_of_pos hx, div_mul_cancel₀ _ hx.ne', abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hτ.le _), abs_of_pos hk]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBr z hz) hk.le)
      (Real.rpow_nonneg hτ.le _)).trans_eq
    calc
      _ = k * B * (τ ^ (-b θ * sigma θ) * z ^ (-sigma θ)) := by rw [hbs]; ring
      _ = _ := by
        rw [coreRadius_power ht hx] <;> ring

end

end RadialImplosion
