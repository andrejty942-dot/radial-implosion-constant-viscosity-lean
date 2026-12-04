module

public import RadialImplosion.AnnularForce
public import RadialImplosion.CenterGradient
public import RadialImplosion.RelativeEnergy
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace RadialImplosion

/-- Spatial support of the force, including its continuation after collapse. -/
def Implosion.ForceSupportedIn {θ ρInfinity : ℝ} (S : Implosion θ ρInfinity)
    (r₁ r₂ : ℝ) : Prop :=
  ∀ z : SpaceTime, 0 ≤ z.1 →
    (radius z.2 < r₁ ∨ r₂ < radius z.2) → S.f z = 0

theorem exists_annular_time_neighborhood {U : Set SpaceTime} {T r₀ r₃ : ℝ}
    (hU : IsOpen U) (h₀ : 0 < r₀) (hatT : ∀ x : Point, x ≠ 0 → (T, x) ∈ U) :
    ∃ δ > 0, Ioo (T - δ) (T + δ) ×ˢ {x : Point | r₀ ≤ radius x ∧ radius x ≤ r₃} ⊆ U := by
  let K : Set Point := {x | r₀ ≤ radius x ∧ radius x ≤ r₃}
  have hclosed : IsClosed K := (isClosed_le continuous_const continuous_radius).inter
    (isClosed_le continuous_radius continuous_const)
  have hcompact : IsCompact K := (isCompact_closedBall (0 : Point) r₃).of_isClosed_subset hclosed (by
    intro x hx
    apply Metric.mem_closedBall.mpr
    simpa only [dist_eq_norm, sub_zero] using (norm_le_radius x).trans hx.2)
  have hslice : ({T} : Set ℝ) ×ˢ K ⊆ U := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have he : t = T := ht
    subst t
    apply hatT x
    intro e
    subst x
    exact (not_le_of_gt h₀) (by simpa only [radius_zero] using hx.1)
  obtain ⟨V, W, hV, _, hTV, hKW, hVW⟩ := generalized_tube_lemma isCompact_singleton hcompact hU hslice
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hTV (mem_singleton T)))
  refine ⟨δ, hδ, fun z hz => hVW ⟨hsmall ?_, hKW hz.2⟩⟩
  have htime : T - δ < z.1 ∧ z.1 < T + δ := hz.1
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [htime.1], by linarith [htime.2]⟩

theorem nonzero_velocity_of_active_viscosity {θ : ℝ} {R V : ℝ → ℝ}
    (h : ∃ ξ > 0, profileViscosity θ R V ξ ≠ 0) : ∃ ξ > 0, V ξ ≠ 0 := by
  by_contra! hz
  obtain ⟨ξ, hξ, hn⟩ := h
  have hderiv (r : ℝ) (hr : 0 < r) : deriv V r = 0 := by
    have he : V =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := (eventually_gt_nhds hr).mono hz
    rw [he.deriv_eq, deriv_const]
  have he : deriv V =ᶠ[𝓝 ξ] (fun _ => (0 : ℝ)) := (eventually_gt_nhds hξ).mono hderiv
  apply hn
  simp only [profileViscosity, hderiv ξ hξ, he.deriv_eq, deriv_const, hz ξ hξ,
    mul_zero, zero_div, zero_add, sub_zero]

/-- Assembly of the physical theorem from localized fields. The force is
constructed, the energy is bounded by the profile exponents, and both
blow-up limits follow from the similarity law. -/
theorem exists_implosion_with_localized_fields_and_support {T θ ρInfinity r₀ r₁ r₂ r₃ Cρ Cu : ℝ}
    {ρ : ScalarField} {u : VectorField} {R V : ℝ → ℝ} {U : Set SpaceTime}
    (hθ : θ ∈ parameterInterval) (hInf : 0 < ρInfinity) (hT : 0 < T)
    (h₀ : 0 < r₀) (h₁ : r₀ < r₁) (h₂ : r₁ ≤ r₂) (h₃ : r₂ < r₃)
    (hU : IsOpen U) (hpre : timeStrip T ⊆ U)
    (hatT : ∀ x : Point, x ≠ 0 → (T, x) ∈ U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hu : ContDiffOn ℝ ∞ u U) (hpos : ∀ z ∈ U, 0 < ρ z)
    (hρrad : scalarRadial T ρ) (hurad : vectorRadial T u) (hmass : solvesMass T ρ u)
    (hout : ∀ z ∈ timeStrip T, r₃ ≤ radius z.2 → ρ z = ρInfinity ∧ u z = 0)
    (hzero : ∀ z ∈ timeStrip T, radius z.2 < r₁ ∨ r₂ < radius z.2 → momentumForce θ ρ u z = 0)
    (hrad : vectorRadial T (momentumForce θ ρ u)) (hshape : similarityOn T θ r₀ ρ u R V)
    (hvis : ∃ ξ > 0, profileViscosity θ R V ξ ≠ 0)
    (hCρ : 0 ≤ Cρ) (hCu : 0 ≤ Cu)
    (hdecay : ∀ t ∈ Ico 0 T, ∀ x : Point, x ≠ 0 → radius x < r₃ →
      ρ (t, x) ≤ Cρ * radius x ^ (-beta θ) ∧ radius (u (t, x)) ≤ Cu * radius x ^ (-sigma θ)) :
    ∃ S : Implosion θ ρInfinity, S.T = T ∧ S.ρ = ρ ∧ S.R = R ∧ S.V = V ∧ S.rOuter = r₃ ∧
      S.rInner = r₀ ∧ S.u = u ∧ S.ForceSupportedIn r₁ r₂ := by
  obtain ⟨δ, hδ, hband⟩ := exists_annular_time_neighborhood hU (r₃ := r₃) h₀ hatT
  obtain ⟨f, hM, hfRad, hfPre, hfPost, hfsupp⟩ := exists_annular_momentum_force
    hT hδ h₀ h₁ h₂ h₃ hU hpre hρ hu hpos hband hzero hrad
  let ε : ℝ := min δ T / 4
  have hε : 0 < ε := div_pos (lt_min hδ hT) (by norm_num)
  have hεT : ε ≤ T := by
    dsimp [ε]
    linarith [min_le_right δ T]
  have hfzero (z : SpaceTime) (ht : z.1 ∈ Ico 0 T ∨ T ≤ z.1)
      (hr : radius z.2 ≤ r₀ ∨ r₃ ≤ radius z.2) : f z = 0 :=
    hfsupp z ht (hr.imp (fun h => h.trans_lt h₁) (fun h => h₃.trans_le h))
  have hρpre (z : SpaceTime) (hz : z ∈ timeStrip T) : 0 < ρ z := hpos z (hpre hz)
  have hmeas (t : ℝ) (ht : t ∈ Ico 0 T) :
      Measurable (fun x => ρ (t, x)) ∧ Measurable (fun x => u (t, x)) := by
    have hcont : Continuous (fun x : Point => (t, x)) := continuous_const.prodMk continuous_id
    have hmaps : MapsTo (fun x : Point => (t, x)) univ U := fun _ _ => hpre ⟨ht, mem_univ _⟩
    exact ⟨(continuousOn_univ.mp (hρ.continuousOn.comp hcont.continuousOn hmaps)).measurable,
      (continuousOn_univ.mp (hu.continuousOn.comp hcont.continuousOn hmaps)).measurable⟩
  have henergy := uniformlyFiniteEnergy_of_radial_bounds hθ hInf hCρ hCu hmeas hρpre
    (fun t ht x hx => hout (t, x) ⟨ht, mem_univ x⟩ hx) hdecay
  have htime : ((0 : ℝ), (0 : Point)) ∈ timeStrip T := ⟨⟨le_rfl, hT⟩, mem_univ 0⟩
  have hvalue := (hshape (0, 0) htime (by simpa only [radius_zero] using h₀)).1
  have hvalue' : ρ (0, 0) = T ^ (-a θ) * R 0 := by simpa [radius_zero] using hvalue
  have hR : 0 < R 0 := by
    have hp := hρpre _ htime
    rw [hvalue'] at hp
    exact (mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos hT _)).mp hp
  obtain ⟨ξ, hξ, hV⟩ := nonzero_velocity_of_active_viscosity hvis
  exact ⟨{
    T := T, rInner := r₀, rOuter := r₃, ρ := ρ, u := u, f := f, R := R, V := V
    time_pos := hT, inner_pos := h₀, inner_lt_outer := h₁.trans (h₂.trans_lt h₃)
    smooth_density := hρ.mono hpre, smooth_velocity := hu.mono hpre, smooth_force := hfPre
    density_radial := hρrad, velocity_radial := hurad, force_radial := hfRad, density_pos := hρpre
    mass := hmass, momentum := hM, exterior_constant := hout
    force_support := fun z hz => hfzero z (Or.inl hz.1)
    force_extension := ⟨ε, hε, hfPost, fun z hz => hfzero z (by
      by_cases ht : T ≤ z.1
      · exact Or.inr ht
      · exact Or.inl ⟨by linarith [hz.1], lt_of_not_ge ht⟩)⟩
    exact_similarity := hshape, active_viscosity := hvis, energy := henergy
    density_singular := density_blowup_of_similarity hT h₀ hθ hshape hR
    center_gradient := center_gradient_of_smooth_mass hU hpre hρ hu hρpre hurad hmass h₀ hshape
    speed_singular := speed_blowup_of_similarity hT h₀ hθ hshape ξ hξ hV
    smooth_away := fun x hx => ⟨U, hU, hatT x hx, hρ, hu⟩ },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun z ht hr => hfsupp z ((lt_or_ge z.1 T).imp (fun h => ⟨ht, h⟩) id) hr⟩

theorem exists_implosion_with_localized_fields {T θ ρInfinity r₀ r₁ r₂ r₃ Cρ Cu : ℝ}
    {ρ : ScalarField} {u : VectorField} {R V : ℝ → ℝ} {U : Set SpaceTime}
    (hθ : θ ∈ parameterInterval) (hInf : 0 < ρInfinity) (hT : 0 < T)
    (h₀ : 0 < r₀) (h₁ : r₀ < r₁) (h₂ : r₁ ≤ r₂) (h₃ : r₂ < r₃)
    (hU : IsOpen U) (hpre : timeStrip T ⊆ U)
    (hatT : ∀ x : Point, x ≠ 0 → (T, x) ∈ U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hu : ContDiffOn ℝ ∞ u U) (hpos : ∀ z ∈ U, 0 < ρ z)
    (hρrad : scalarRadial T ρ) (hurad : vectorRadial T u) (hmass : solvesMass T ρ u)
    (hout : ∀ z ∈ timeStrip T, r₃ ≤ radius z.2 → ρ z = ρInfinity ∧ u z = 0)
    (hzero : ∀ z ∈ timeStrip T, radius z.2 < r₁ ∨ r₂ < radius z.2 → momentumForce θ ρ u z = 0)
    (hrad : vectorRadial T (momentumForce θ ρ u)) (hshape : similarityOn T θ r₀ ρ u R V)
    (hvis : ∃ ξ > 0, profileViscosity θ R V ξ ≠ 0)
    (hCρ : 0 ≤ Cρ) (hCu : 0 ≤ Cu)
    (hdecay : ∀ t ∈ Ico 0 T, ∀ x : Point, x ≠ 0 → radius x < r₃ →
      ρ (t, x) ≤ Cρ * radius x ^ (-beta θ) ∧ radius (u (t, x)) ≤ Cu * radius x ^ (-sigma θ)) :
    ∃ S : Implosion θ ρInfinity, S.T = T ∧ S.ρ = ρ ∧ S.R = R ∧ S.V = V ∧ S.rOuter = r₃ := by
  obtain ⟨S, htime, hD, hR, hV, hOuter, _⟩ := exists_implosion_with_localized_fields_and_support
    hθ hInf hT h₀ h₁ h₂ h₃ hU hpre hatT hρ hu hpos hρrad hurad hmass hout hzero hrad hshape
    hvis hCρ hCu hdecay
  exact ⟨S, htime, hD, hR, hV, hOuter⟩

theorem exists_implosion_of_localized_fields {T θ ρInfinity r₀ r₁ r₂ r₃ Cρ Cu : ℝ}
    {ρ : ScalarField} {u : VectorField} {R V : ℝ → ℝ} {U : Set SpaceTime}
    (hθ : θ ∈ parameterInterval) (hInf : 0 < ρInfinity) (hT : 0 < T)
    (h₀ : 0 < r₀) (h₁ : r₀ < r₁) (h₂ : r₁ ≤ r₂) (h₃ : r₂ < r₃)
    (hU : IsOpen U) (hpre : timeStrip T ⊆ U)
    (hatT : ∀ x : Point, x ≠ 0 → (T, x) ∈ U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hu : ContDiffOn ℝ ∞ u U) (hpos : ∀ z ∈ U, 0 < ρ z)
    (hρrad : scalarRadial T ρ) (hurad : vectorRadial T u) (hmass : solvesMass T ρ u)
    (hout : ∀ z ∈ timeStrip T, r₃ ≤ radius z.2 → ρ z = ρInfinity ∧ u z = 0)
    (hzero : ∀ z ∈ timeStrip T, radius z.2 < r₁ ∨ r₂ < radius z.2 → momentumForce θ ρ u z = 0)
    (hrad : vectorRadial T (momentumForce θ ρ u)) (hshape : similarityOn T θ r₀ ρ u R V)
    (hvis : ∃ ξ > 0, profileViscosity θ R V ξ ≠ 0)
    (hCρ : 0 ≤ Cρ) (hCu : 0 ≤ Cu)
    (hdecay : ∀ t ∈ Ico 0 T, ∀ x : Point, x ≠ 0 → radius x < r₃ →
      ρ (t, x) ≤ Cρ * radius x ^ (-beta θ) ∧ radius (u (t, x)) ≤ Cu * radius x ^ (-sigma θ)) :
    Nonempty (Implosion θ ρInfinity) := by
  obtain ⟨S, _⟩ := exists_implosion_with_localized_fields hθ hInf hT h₀ h₁ h₂ h₃
    hU hpre hatT hρ hu hpos hρrad hurad hmass hout hzero hrad hshape hvis hCρ hCu hdecay
  exact ⟨S⟩

end RadialImplosion
