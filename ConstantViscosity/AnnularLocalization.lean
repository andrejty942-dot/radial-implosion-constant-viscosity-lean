import RadialImplosion.GeneralLocalization
import RadialImplosion.RadialSpeedEquation

open Filter RadialImplosion Set
open scoped ContDiff Topology

namespace ConstantViscosity

noncomputable section

private theorem force_radial_on_annulus {T δ θ r₁ : ℝ} {D v : ℝ → ℝ → ℝ}
    {f : VectorField} (hr₁ : 0 < r₁)
    (hD : ContDiffOn ℝ ∞ (radialDensityField D) (Ioo (T - δ) T ×ˢ univ))
    (hv : ContDiffOn ℝ ∞ (radialSpeedField v) (Ioo (T - δ) T ×ˢ univ))
    (hpos : ∀ z ∈ Ioo (T - δ) T ×ˢ univ, 0 < radialDensityField D z)
    (hf : ∀ z ∈ Ioo (T - δ) T ×ˢ univ,
      f z = momentumForce θ (radialDensityField D) (radialSpeedField v) z)
    (hzero : ∀ z ∈ Ioo (T - δ) T ×ˢ univ, radius z.2 < r₁ → f z = 0) :
    ∃ G : ℝ → ℝ → ℝ, ∀ z ∈ Ioo (T - δ) T ×ˢ univ, f z = G z.1 (radius z.2) • z.2 := by
  let U := Ioo (T - δ) T ×ˢ Ioi (0 : ℝ)
  let P (w : ℝ × ℝ) : SpaceTime := (w.1, w.2 • axis 0)
  have hP : ContDiff ℝ ∞ P := by unfold P; fun_prop
  have hPU : MapsTo P U (Ioo (T - δ) T ×ˢ univ) := fun _ hz => ⟨hz.1, mem_univ _⟩
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioi
  have hray {r : ℝ} (hr : 0 < r) : radius (r • axis 0) = r := by
    rw [radius_smul, radius_axis_zero, abs_of_pos hr, mul_one]
  have hd : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ => D w.1 w.2) U := by
    apply (hD.comp hP.contDiffOn hPU).congr
    intro w hw
    change D w.1 w.2 = D w.1 (radius (w.2 • axis 0))
    rw [hray hw.2]
  have hV : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ => v w.1 w.2) U := by
    apply ((contDiffOn_pi.mp hv 0).comp hP.contDiffOn hPU).congr
    intro w hw
    have hr : 0 < w.2 := hw.2
    change v w.1 w.2 = (v w.1 (radius (w.2 • axis 0)) / radius (w.2 • axis 0)) * (w.2 * axis 0 0)
    rw [hray hr]
    simp [axis, div_mul_cancel₀ _ hr.ne']
  have hs {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ => g w.1 w.2) U)
      {t r : ℝ} (ht : t ∈ Ioo (T - δ) T) (hr : 0 < r) : ContDiffAt ℝ ∞ (g t) r := by
    have hc : ContDiff ℝ ∞ (fun s : ℝ => (t, s)) := by fun_prop
    have hp : (t, r) ∈ U := ⟨ht, hr⟩
    exact ((hg _ hp).contDiffAt (hU.mem_nhds hp)).comp r hc.contDiffAt
  refine ⟨fun t r => radialMomentumResidual θ D v t r / r, fun ⟨t, x⟩ hz => ?_⟩
  by_cases hx : 0 < radius x
  · have hdx := (hs hd hz.1 hx).differentiableAt (by simp)
    have hvx : ∀ᶠ r in 𝓝 (radius x), DifferentiableAt ℝ (v t) r :=
      (eventually_gt_nhds hx).mono fun _ hz' => (hs hV hz.1 hz').differentiableAt (by simp)
    have hvvx : DifferentiableAt ℝ (deriv (v t)) (radius x) := by
      have h₂ : ContDiffAt ℝ 2 (v t) (radius x) := (hs hV hz.1 hx).of_le (by simp)
      have h₁ : ContDiffAt ℝ 1 (deriv (v t)) (radius x) := h₂.derivWithin (by norm_num)
      exact h₁.differentiableAt (by simp)
    have htV : DifferentiableAt ℝ (fun s => v s (radius x)) t := by
      have hp : (t, radius x) ∈ U := ⟨hz.1, hx⟩
      have hc : DifferentiableAt ℝ (fun s : ℝ => (s, radius x)) t := by fun_prop
      exact (((hV _ hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).comp t hc
    rw [hf _ hz]
    funext j
    exact momentumForce_radial_speed hx hdx (hpos _ hz) hvx hvvx htV j
  · have hR : radius x = 0 := le_antisymm (le_of_not_gt hx) (radius_nonneg _)
    change f (t, x) = (radialMomentumResidual θ D v t (radius x) / radius x) • x
    rw [hzero _ hz (hR ▸ hr₁), hR, div_zero, zero_smul]

private theorem radial_extension {T δ r₁ r₂ : ℝ} {f : VectorField} (hr₁ : 0 < r₁)
    (hf : ContDiffOn ℝ ∞ f (Ioo (T - δ) (T + δ) ×ˢ univ))
    (hzero : ∀ z : SpaceTime, z.1 ∈ Ioo (T - δ) (T + δ) →
      radius z.2 < r₁ ∨ r₂ < radius z.2 → f z = 0)
    (hrad : ∃ G : ℝ → ℝ → ℝ, ∀ z ∈ Ioo (T - δ) T ×ˢ univ, f z = G z.1 (radius z.2) • z.2) :
    ∃ F : ℝ → ℝ → ℝ,
      let g : VectorField := fun z => F z.1 (radius z.2) • z.2
      EqOn g f (Ioo (T - δ) T ×ˢ univ) ∧
      ContDiffOn ℝ ∞ g (Ioo (T - δ) (T + δ) ×ˢ univ) ∧
      (∀ z : SpaceTime, z.1 ∈ Ioo (T - δ) (T + δ) →
        radius z.2 < r₁ ∨ r₂ < radius z.2 → g z = 0) := by
  let B := Ioo (T - δ) (T + δ) ×ˢ (univ : Set Point)
  let R (z : SpaceTime) : SpaceTime := (z.1, radius z.2 • axis 0)
  let g (z : SpaceTime) : Point := (f (R z) 0 / radius z.2) • z.2
  have hB : IsOpen B := isOpen_Ioo.prod isOpen_univ
  have hR (z : SpaceTime) : radius (R z).2 = radius z.2 := by
    simp [R, radius_smul, radius_axis_zero, abs_of_nonneg (radius_nonneg _)]
  have hz0 (z : SpaceTime) (hz : z ∈ B) (hr : radius z.2 < r₁ ∨ r₂ < radius z.2) :
      g z = 0 := by
    change (f (R z) 0 / radius z.2) • z.2 = 0
    rw [hzero (R z) hz.1 (by rwa [hR])]
    simp
  refine ⟨fun t r => f (t, r • axis 0) 0 / r, ?_, ?_, fun z hz => hz0 z ⟨hz, mem_univ _⟩⟩
  · obtain ⟨G, hG⟩ := hrad
    intro z hz
    change g z = f z
    by_cases hr : radius z.2 = 0
    · have hx : z.2 = 0 := norm_eq_zero.mp
        (le_antisymm ((norm_le_radius z.2).trans_eq hr) (norm_nonneg _))
      rw [hG z hz]
      simp [g, hx]
    · rw [hG z hz]
      change (f (R z) 0 / radius z.2) • z.2 = _
      rw [hG (R z) ⟨hz.1, mem_univ _⟩, hR z]
      simp [R, Pi.smul_apply, axis, hr]
  · show ContDiffOn ℝ ∞ g B
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hr : 0 < radius z.2
    · have hradR : ContDiffAt ℝ ∞ (fun w : SpaceTime => radius w.2) z :=
        (contDiffAt_radius hr).comp z contDiff_snd.contDiffAt
      have hline : ContDiffAt ℝ ∞ R z :=
        contDiff_fst.contDiffAt.prodMk (hradR.smul contDiffAt_const)
      have hp : R z ∈ B := ⟨hz.1, mem_univ _⟩
      have hcomp := ((hf (R z) hp).contDiffAt (hB.mem_nhds hp)).comp z hline
      have hproj : ContDiff ℝ ∞ (fun x : Point => x 0) := by fun_prop
      exact ((hproj.contDiffAt.comp z hcomp).div hradR hr.ne').smul contDiff_snd.contDiffAt
    · have hnear : ∀ᶠ w : SpaceTime in 𝓝 z, radius w.2 < r₁ :=
        (continuous_radius.comp continuous_snd).continuousAt.eventually_lt continuous_const.continuousAt
          ((le_of_not_gt hr).trans_lt hr₁)
      apply (contDiffAt_const (c := (0 : Point))).congr_of_eventuallyEq
      filter_upwards [hB.mem_nhds hz, hnear] with w hw hrw
      exact hz0 w hw (Or.inl hrw)

/-- Lemma 5 for arbitrary inner and outer radii. The scalar force factor is
radial on the two-sided interval, and its vector field equals the momentum
residual divided by density throughout the solution interval. -/
theorem annular_localization {T d a r₁ r₂ : ℝ} {ρc : ScalarField} {uc : VectorField}
    (hd : 0 < d) (ha : 0 < a) (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂)
    (hρ : ContDiffOn ℝ ∞ ρc (Ioo (T - d) T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ uc (Ioo (T - d) T ×ˢ univ))
    (hρT : ContDiffOn ℝ ∞ ρc (Ioc (T - d) T ×ˢ {x | x ≠ 0}))
    (huT : ContDiffOn ℝ ∞ uc (Ioc (T - d) T ×ˢ {x | x ≠ 0}))
    (hpos : ∀ z ∈ Ioo (T - d) T ×ˢ univ, 0 < ρc z)
    (hposT : ∀ x : Point, x ≠ 0 → 0 < ρc (T, x))
    (hrad : ∀ z ∈ Ioo (T - d) T ×ˢ univ,
      ρc z = ρc (z.1, radius z.2 • axis 0) ∧
      uc z = (uc (z.1, radius z.2 • axis 0) 0 / radius z.2) • z.2)
    (hmass : ∀ z ∈ Ioo (T - d) T ×ˢ univ, cartesianMassResidual ρc uc z = 0)
    (hmom : ∀ z ∈ Ioo (T - d) T ×ˢ univ, momentumForce 0 ρc uc z = 0) :
    ∃ δ > 0, δ ≤ d ∧ ∃ D v F : ℝ → ℝ → ℝ,
      let ρ := radialDensityField D
      let u := radialSpeedField v
      let f : VectorField := fun z => F z.1 (radius z.2) • z.2
      let Past : Set SpaceTime := Ioo (T - δ) T ×ˢ univ
      let Closed : Set SpaceTime := Ioc (T - δ) T ×ˢ {x | x ≠ 0}
      ContDiffOn ℝ ∞ ρ Past ∧ ContDiffOn ℝ ∞ u Past ∧
      ContDiffOn ℝ ∞ ρ Closed ∧ ContDiffOn ℝ ∞ u Closed ∧
      ContDiffOn ℝ ∞ f (Ioo (T - δ) (T + δ) ×ˢ univ) ∧
      (∀ z ∈ Past, 0 < ρ z) ∧
      (∀ z ∈ Past, radius z.2 ≤ r₁ → ρ z = ρc z ∧ u z = uc z) ∧
      (∀ z ∈ Past, r₂ ≤ radius z.2 → ρ z = a ∧ u z = 0) ∧
      (∀ z ∈ Past, cartesianMassResidual ρ u z = 0) ∧
      (∀ z ∈ Past, f z = momentumForce 0 ρ u z) ∧
      (∀ z : SpaceTime, z.1 ∈ Ioo (T - δ) (T + δ) →
        radius z.2 < r₁ ∨ r₂ < radius z.2 → f z = 0) := by
  obtain ⟨δ, hδ, hδd, D, v, f, _, hD, hV, hDT, hVT, hf, hP, hcore, hext, hm, hF, hz, _⟩ :=
    exists_annular_localization_of_radial_core hd ha hr₁ hr₂ hρ hu hρT huT hpos hposT hrad hmass hmom
  have hz' (z : SpaceTime) (ht : z.1 ∈ Ioo (T - δ) (T + δ)) (hr : radius z.2 < r₁ ∨ r₂ < radius z.2) :
      f z = 0 := hz z ((lt_or_ge z.1 T).imp (fun h => ⟨ht.1, h⟩) id) hr
  have hFrad := force_radial_on_annulus hr₁ hD hV hP hF
    (fun z hz' h => hz z (Or.inl hz'.1) (Or.inl h))
  obtain ⟨F, he, hs, hFzero⟩ := radial_extension hr₁ hf hz' hFrad
  exact ⟨δ, hδ, hδd, D, v, F, hD, hV, hDT, hVT, hs, hP, hcore, hext, hm,
    fun z hz => (he hz).trans (hF z hz), hFzero⟩

end

end ConstantViscosity
