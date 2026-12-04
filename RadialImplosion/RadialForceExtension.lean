import RadialImplosion.CoreSmoothness
import RadialImplosion.LocalizedImplosion
import RadialImplosion.PreprintConsequences

open Filter Set
open scoped ContDiff Topology

namespace RadialImplosion

/-- The force remains smooth, radial and supported in the annulus on a
two-sided time neighborhood of the singular time. -/
def Implosion.HasRadialForceExtension {θ ρInfinity : ℝ} (S : Implosion θ ρInfinity) : Prop :=
  ∃ δ > 0,
    ContDiffOn ℝ ∞ S.f (Ioo (S.T - δ) (S.T + δ) ×ˢ (univ : Set Point)) ∧
    (∀ z : SpaceTime, z.1 ∈ Ioo (S.T - δ) (S.T + δ) →
      (radius z.2 ≤ S.rInner ∨ S.rOuter ≤ radius z.2) → S.f z = 0) ∧
    ∃ G : ℝ → ℝ → ℝ, ∀ z : SpaceTime, z.1 ∈ Ioo (S.T - δ) (S.T + δ) →
      S.f z = G z.1 (radius z.2) • z.2

private noncomputable def radialForceFactor (f : VectorField) (t r : ℝ) : ℝ :=
  f (t, r • axis 0) 0 / r

/-- Radialize the smooth extension by evaluating on a fixed ray. The force
on the solution strip is unchanged, as are the density and velocity. -/
theorem Implosion.exists_radial_force_extension_preserving_support {θ ρInfinity : ℝ} (S : Implosion θ ρInfinity) :
    ∃ A : Implosion θ ρInfinity, A.HasRadialForceExtension ∧
      A.T = S.T ∧ A.ρ = S.ρ ∧ A.u = S.u ∧ A.R = S.R ∧ A.V = S.V ∧
      A.excessMass = S.excessMass ∧ A.rInner = S.rInner ∧ A.rOuter = S.rOuter ∧
      EqOn A.f S.f (timeStrip S.T) ∧
      ∀ r₁ r₂, S.ForceSupportedIn r₁ r₂ → A.ForceSupportedIn r₁ r₂ := by
  let P (z : SpaceTime) : SpaceTime := (z.1, radius z.2 • axis 0)
  let f (z : SpaceTime) : Point := radialForceFactor S.f z.1 (radius z.2) • z.2
  have hrad (z : SpaceTime) : radius (P z).2 = radius z.2 := by
    simp [P, radius_smul, radius_axis_zero, abs_of_nonneg (radius_nonneg _)]
  obtain ⟨G, hG⟩ := S.force_radial
  have he (z : SpaceTime) (hz : z ∈ timeStrip S.T) : f z = S.f z := by
    by_cases hr : radius z.2 = 0
    · rw [S.force_support z hz (Or.inl (hr ▸ S.inner_pos.le))]
      simp [f, radialForceFactor, hr]
    · have h := hG (P z) ⟨hz.1, mem_univ _⟩
      change f z = _
      rw [hG z hz]
      change (S.f (P z) 0 / radius z.2) • z.2 = _
      rw [h, hrad z]
      simp [P, Pi.smul_apply, axis, hr]
  obtain ⟨δ, hδ, hS, hSzero⟩ := S.force_extension
  let B := Ioo (S.T - δ) (S.T + δ)
  have hOpen : IsOpen (B ×ˢ (univ : Set Point)) := isOpen_Ioo.prod isOpen_univ
  have hzero (z : SpaceTime) (hz : z.1 ∈ B)
      (hr : radius z.2 ≤ S.rInner ∨ S.rOuter ≤ radius z.2) : f z = 0 := by
    change (S.f (P z) 0 / radius z.2) • z.2 = 0
    have hz' : (P z).1 ∈ B := hz
    rw [hSzero (P z) hz' (by rwa [hrad])]
    simp
  have hf : ContDiffOn ℝ ∞ f (B ×ˢ (univ : Set Point)) := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hr : 0 < radius z.2
    · have hR : ContDiffAt ℝ ∞ (fun w : SpaceTime => radius w.2) z :=
        (contDiffAt_radius hr).comp z contDiff_snd.contDiffAt
      have hP : ContDiffAt ℝ ∞ P z :=
        contDiff_fst.contDiffAt.prodMk (hR.smul contDiffAt_const)
      have hp : P z ∈ B ×ˢ (univ : Set Point) := ⟨hz.1, mem_univ _⟩
      have hFP := ((hS (P z) hp).contDiffAt
        (hOpen.mem_nhds hp)).comp z hP
      have hproj : ContDiff ℝ ∞ (fun v : Point => v 0) := by fun_prop
      have hcomp : ContDiffAt ℝ ∞ (fun w => S.f (P w) 0) z := hproj.contDiffAt.comp z hFP
      exact (hcomp.div hR hr.ne').smul contDiff_snd.contDiffAt
    · have hR : radius z.2 < S.rInner := (le_of_not_gt hr).trans_lt S.inner_pos
      have hNear : ∀ᶠ w : SpaceTime in 𝓝 z, radius w.2 < S.rInner :=
        (continuous_radius.comp continuous_snd).continuousAt.eventually_lt
          continuous_const.continuousAt hR
      apply (contDiffAt_const (c := (0 : Point))).congr_of_eventuallyEq
      filter_upwards [hOpen.mem_nhds hz, hNear] with w hw hrw
      exact hzero w hw.1 (Or.inl hrw.le)
  let A : Implosion θ ρInfinity :=
    { S with
      f := f
      smooth_force := S.smooth_force.congr he
      force_radial := ⟨radialForceFactor S.f, fun _ _ => rfl⟩
      momentum := fun z hz i => by rw [he z hz]; exact S.momentum z hz i
      force_support := fun z hz hr => (he z hz).trans (S.force_support z hz hr)
      force_extension := ⟨δ, hδ, hf, hzero⟩ }
  refine ⟨A, ⟨δ, hδ, hf, hzero, radialForceFactor S.f, fun _ _ => rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, he, ?_⟩
  intro r₁ r₂ hs z ht hr
  change (S.f (P z) 0 / radius z.2) • z.2 = 0
  have ht' : 0 ≤ (P z).1 := ht
  rw [hs (P z) ht' (by rwa [hrad])]
  simp

theorem Implosion.exists_radial_force_extension {θ ρInfinity : ℝ} (S : Implosion θ ρInfinity) :
    ∃ A : Implosion θ ρInfinity, A.HasRadialForceExtension ∧
      A.T = S.T ∧ A.ρ = S.ρ ∧ A.u = S.u ∧ A.R = S.R ∧ A.V = S.V ∧
      A.excessMass = S.excessMass := by
  obtain ⟨A, hForce, hT, hρ, hu, hR, hV, hMass, _⟩ := S.exists_radial_force_extension_preserving_support
  exact ⟨A, hForce, hT, hρ, hu, hR, hV, hMass⟩

end RadialImplosion
