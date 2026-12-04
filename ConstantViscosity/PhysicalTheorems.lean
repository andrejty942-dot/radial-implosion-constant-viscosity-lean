import ConstantViscosity.Theorem2
import ConstantViscosity.PhysicalEnergy
import ConstantViscosity.RadialConstantStress

open Filter MeasureTheory RadialImplosion Set
open scoped ContDiff Topology

namespace ConstantViscosity

noncomputable section

def physicalStressDivergence (μ lam : ℝ) (u : VectorField) : VectorField :=
  fun z i => ∑ j, spaceDeriv j (lameStress μ lam u i j) z

private theorem mapsTo_dilate_strip (T β : ℝ) :
    MapsTo (dilateSpace β) (timeStrip T) (timeStrip T) :=
  fun _ hz => ⟨hz.1, mem_univ _⟩

private theorem mapsTo_dilate_punctured (T : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    MapsTo (dilateSpace β) (Icc 0 T ×ˢ {x : Point | x ≠ 0})
      (Icc 0 T ×ˢ {x : Point | x ≠ 0}) :=
  fun _ hz => ⟨hz.1, smul_ne_zero hβ hz.2⟩

private theorem smooth_dilateScalar {S : Set SpaceTime} {α β : ℝ} {D : ScalarField}
    (hD : ContDiffOn ℝ ∞ D S) (hS : MapsTo (dilateSpace β) S S) :
    ContDiffOn ℝ ∞ (dilateScalar α β D) S :=
  contDiffOn_const.mul (hD.comp (dilateSpace_smooth β).contDiffOn hS)

private theorem smooth_dilateVector {S : Set SpaceTime} {β : ℝ} {u : VectorField}
    (hu : ContDiffOn ℝ ∞ u S) (hS : MapsTo (dilateSpace β) S S) :
    ContDiffOn ℝ ∞ (dilateVector β u) S := by
  have hl : ContDiff ℝ ∞ (fun w : Point => β⁻¹ • w) := by fun_prop
  exact hl.comp_contDiffOn (hu.comp (dilateSpace_smooth β).contDiffOn hS)

private theorem radial_dilateScalar {T α β : ℝ} {D : ScalarField}
    (hβ : 0 ≤ β) (hD : scalarRadial T D) : scalarRadial T (dilateScalar α β D) := by
  obtain ⟨d, hd⟩ := hD
  refine ⟨fun t r => α * d t (β * r), fun z hz => ?_⟩
  rw [dilateScalar, hd _ (mapsTo_dilate_strip T β hz)]
  simp only [dilateSpace, radius_dilate hβ]

private theorem radial_dilateVector {T β : ℝ} {u : VectorField}
    (hβ : 0 < β) (hu : vectorRadial T u) : vectorRadial T (dilateVector β u) := by
  obtain ⟨v, hv⟩ := hu
  refine ⟨fun t r => v t (β * r), fun z hz => ?_⟩
  rw [dilateVector, hv _ (mapsTo_dilate_strip T β hz)]
  simp only [dilateSpace, radius_dilate hβ.le, smul_smul]
  congr 1
  field_simp

private theorem dilate_speed_lub {β R M : ℝ} {u : VectorField} {t : ℝ} (hβ : 0 < β)
    (h : IsLUB {y | ∃ x : Point, radius x < β * R ∧ y = radius (u (t, x))} M) :
    IsLUB {y | ∃ x : Point, radius x < R ∧ y = radius (dilateVector β u (t, x))} (β⁻¹ * M) := by
  let e := OrderIso.mulLeft₀ β⁻¹ (inv_pos.mpr hβ)
  have he : e '' {y | ∃ x : Point, radius x < β * R ∧ y = radius (u (t, x))} =
      {y | ∃ x : Point, radius x < R ∧ y = radius (dilateVector β u (t, x))} := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨β⁻¹ • x, ?_, ?_⟩
      · rw [radius_dilate (inv_nonneg.mpr hβ.le)]
        exact (inv_mul_lt_iff₀ hβ).2 hx
      · change β⁻¹ * radius (u (t, x)) = radius (β⁻¹ • u (t, β • (β⁻¹ • x)))
        rw [smul_smul, mul_inv_cancel₀ hβ.ne', one_smul, radius_dilate (inv_nonneg.mpr hβ.le)]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨radius (u (t, β • x)), ⟨β • x, ?_, rfl⟩, ?_⟩
      · rw [radius_dilate hβ.le]
        exact mul_lt_mul_of_pos_left hx hβ
      · exact (radius_dilate (inv_nonneg.mpr hβ.le) _).symm
  rw [← he]
  exact e.isLUB_image'.mpr h

private theorem dilate_radial_limit {β a m C : ℝ} {g : ℝ → ℝ} (hβ : 0 < β)
    (h : Tendsto (fun r : ℝ => r ^ m * g r) atTop (𝓝 C)) :
    Tendsto (fun r : ℝ => r ^ m * (a * g (β * r))) atTop (𝓝 ((a / β ^ m) * C)) := by
  have hb : Tendsto (fun r : ℝ => β * r) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hβ).2 tendsto_id
  apply ((h.comp hb).const_mul (a / β ^ m)).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  simp only [Function.comp_apply, Real.mul_rpow hβ.le hr]
  field_simp [Real.rpow_pos_of_pos hβ m |>.ne']

/-- The conclusions of Theorem 1 under the change of units in the scaling remark.
The dimensionless profile and the bound on its parameter belong to `G`. -/
structure PhysicalGlobalLaws (K μ lam α β : ℝ) {T : ℝ} (G : GlobalImplosion T) : Prop where
  smooth_density : ContDiffOn ℝ ∞ (dilateScalar α β G.ρ) (timeStrip T)
  smooth_velocity : ContDiffOn ℝ ∞ (dilateVector β G.u) (timeStrip T)
  positive_density : ∀ z ∈ timeStrip T, 0 < dilateScalar α β G.ρ z
  radial_density : scalarRadial T (dilateScalar α β G.ρ)
  radial_velocity : vectorRadial T (dilateVector β G.u)
  mass : solvesMass T (dilateScalar α β G.ρ) (dilateVector β G.u)
  momentum : solvesPhysicalMomentum T K μ lam (dilateScalar α β G.ρ) (dilateVector β G.u) (fun _ => 0)
  similarity : ∀ t ∈ Ico 0 T, ∀ x : Point, 0 < radius x →
    let τ := T - t
    let R₀ := G.ε ^ (-(3 / 5) : ℝ)
    let k := R₀ ^ (1 / 3 : ℝ) / β
    let ξ := radius x / (k * τ ^ (4 / 5 : ℝ))
    dilateScalar α β G.ρ (t, x) = (α * R₀) * τ ^ (-(3 / 5) : ℝ) * G.R ξ ∧
      dilateVector β G.u (t, x) = (k * τ ^ (-(1 / 5) : ℝ) * G.V ξ / radius x) • x
  center_velocity : ∀ t ∈ Ico 0 T, dilateVector β G.u (t, 0) = 0
  center_density : ∀ t ∈ Ico 0 T, dilateScalar α β G.ρ (t, 0) =
    (α * G.ε ^ (-(3 / 5) : ℝ)) * (T - t) ^ (-(3 / 5) : ℝ)
  center_gradient : ∀ t ∈ Ico 0 T, ∀ i j : Fin 3,
    spaceDeriv j (fun z => dilateVector β G.u z i) (t, 0) = -(1 / (5 * (T - t))) * axis j i
  nonzero_stress : ∀ t ∈ Ico 0 T, ∃ r₀ > 0, ∀ x : Point, 0 < radius x → radius x < r₀ →
    physicalStressDivergence μ lam (dilateVector β G.u) (t, x) ≠ 0
  speed : ∃ C > 0, ∀ r > 0, ∀ᶠ t in 𝓝[<] T,
    IsLUB {y | ∃ x : Point, radius x < r ∧ y = radius (dilateVector β G.u (t, x))}
      (C * (T - t) ^ (-(1 / 5) : ℝ))
  smooth_extension : ∃ ρExt : ScalarField, ∃ uExt : VectorField,
    ContDiffOn ℝ ∞ ρExt (Icc 0 T ×ˢ {x : Point | x ≠ 0}) ∧
    ContDiffOn ℝ ∞ uExt (Icc 0 T ×ˢ {x : Point | x ≠ 0}) ∧
    ∀ t ∈ Ico 0 T, ∀ x : Point, x ≠ 0 →
      ρExt (t, x) = dilateScalar α β G.ρ (t, x) ∧ uExt (t, x) = dilateVector β G.u (t, x)
  far_field : ∃ Cρ > 0, ∃ Cu > 0, ∀ t ∈ Ico 0 T,
    Tendsto (fun r : ℝ => r ^ (3 / 4 : ℝ) * dilateScalar α β G.ρ (t, r • axis 0)) atTop (𝓝 Cρ) ∧
    Tendsto (fun r : ℝ => r ^ (1 / 4 : ℝ) * radius (dilateVector β G.u (t, r • axis 0))) atTop (𝓝 Cu)
  local_energy : ∀ R > 0, ∃ C : ℝ, ∀ t ∈ Ico 0 T,
    IntegrableOn (physicalEnergyDensity K 0 (dilateScalar α β G.ρ) (dilateVector β G.u) t)
      (spatialBall R) ∧
    (∫ x in spatialBall R, physicalEnergyDensity K 0 (dilateScalar α β G.ρ) (dilateVector β G.u) t x) ≤ C

theorem GlobalImplosion.rescale {T K μ lam : ℝ} (G : GlobalImplosion T)
    (hK : 0 < K) (hν : 0 < 2 * μ + lam) :
    PhysicalGlobalLaws K μ lam (physicalDensityScale K (2 * μ + lam))
      (physicalSpaceScale K (2 * μ + lam)) G := by
  let α := physicalDensityScale K (2 * μ + lam)
  let β := physicalSpaceScale K (2 * μ + lam)
  change PhysicalGlobalLaws K μ lam α β G
  have hs : 0 < α ∧ 0 < β ∧ gamma * K * α ^ (gamma - 1) * β ^ 2 = 1 ∧
      (2 * μ + lam) * β ^ 2 = 2 * α := physical_scales hK hν
  obtain ⟨hα, hβ, hk, hv⟩ := hs
  have hu := smooth_dilateVector G.smooth_velocity (mapsTo_dilate_strip T β)
  have hrad := radial_dilateVector hβ G.radial_velocity
  have hm := dilate_momentum hα hβ hk hv G.positive_density G.momentum
  have hf : dilateVector β (fun _ => 0) = (fun _ => 0) := by funext z; simp [dilateVector]
  rw [hf] at hm
  refine {
    smooth_density := smooth_dilateScalar G.smooth_density (mapsTo_dilate_strip T β)
    smooth_velocity := hu
    positive_density := fun z hz => mul_pos hα (G.positive_density _ (mapsTo_dilate_strip T β hz))
    radial_density := radial_dilateScalar hβ.le G.radial_density
    radial_velocity := hrad
    mass := dilate_mass hβ G.mass
    momentum := (solvesPhysicalMomentum_iff_radial hu hrad).2 hm
    similarity := ?_
    center_velocity := ?_
    center_density := ?_
    center_gradient := ?_
    nonzero_stress := ?_
    speed := ?_
    smooth_extension := ?_
    far_field := ?_
    local_energy := dilate_localEnergy hα hβ hk G.positive_density G.local_energy
  }
  · intro t ht x hx
    let R₀ := G.ε ^ (-(3 / 5) : ℝ)
    let l := R₀ ^ (1 / 3 : ℝ)
    let τ := T - t
    have hξ : radius x / (l / β * τ ^ (4 / 5 : ℝ)) =
        β * radius x / (l * τ ^ (4 / 5 : ℝ)) := by
      rw [div_mul_eq_mul_div, div_div_eq_mul_div]
      ring
    obtain ⟨hD, hV⟩ := G.similarity t ht (β • x)
      (by rw [radius_dilate hβ.le]; exact mul_pos hβ hx)
    change G.ρ (t, β • x) = R₀ * τ ^ (-(3 / 5) : ℝ) *
      G.R (radius (β • x) / (l * τ ^ (4 / 5 : ℝ))) at hD
    change G.u (t, β • x) = (l * τ ^ (-(1 / 5) : ℝ) *
      G.V (radius (β • x) / (l * τ ^ (4 / 5 : ℝ))) / radius (β • x)) • (β • x) at hV
    simp only [dilateScalar, dilateVector, dilateSpace]
    rw [radius_dilate hβ.le] at hD hV
    change α * G.ρ (t, β • x) = (α * R₀) * τ ^ (-(3 / 5) : ℝ) *
        G.R (radius x / (l / β * τ ^ (4 / 5 : ℝ))) ∧ _
    rw [hξ, hD, hV]
    constructor
    · ring
    · simp only [smul_smul]
      congr 1
      field_simp
      ring
  · intro t ht
    simp [dilateVector, dilateSpace, G.center_velocity t ht]
  · intro t ht
    simp [dilateScalar, dilateSpace, G.center_density t ht, mul_assoc]
  · intro t ht i j
    change spaceDeriv j (dilateScalar β⁻¹ β (fun z => G.u z i)) (t, 0) = _
    rw [dilate_spaceDeriv, inv_mul_cancel₀ hβ.ne', one_mul]
    simpa [dilateSpace] using G.center_gradient t ht i j
  · intro t ht
    obtain ⟨r, hr, h⟩ := G.nonzero_stress t ht
    refine ⟨r / β, div_pos hr hβ, fun x hx hx' hzero => ?_⟩
    have hxβ : 0 < radius (β • x) := by rw [radius_dilate hβ.le]; positivity
    have hxβ' : radius (β • x) < r := by
      rw [radius_dilate hβ.le, mul_comm β]
      exact (lt_div_iff₀ hβ).1 hx'
    apply h (β • x) hxβ hxβ'
    funext i
    have hh := congrFun hzero i
    change (∑ j, spaceDeriv j (lameStress μ lam (dilateVector β G.u) i j) (t, x)) = 0 at hh
    have hform : (∑ j, spaceDeriv j (lameStress μ lam (dilateVector β G.u) i j) (t, x)) =
        ((2 * μ + lam) / 2) * ∑ j, spaceDeriv j (constantStress (dilateVector β G.u) i j) (t, x) := by
      rw [lameStress_divergence hu hrad ⟨ht, mem_univ x⟩,
        (radial_constant_stress hu hrad ⟨ht, mem_univ x⟩ i).2]
      ring
    rw [hform, dilate_stressDivergence hβ] at hh
    change ∑ j, spaceDeriv j (constantStress G.u i j) (dilateSpace β (t, x)) = 0
    have hn : (2 * μ + lam) / 2 ≠ 0 := (div_pos hν (by norm_num)).ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hn)).resolve_left hβ.ne'
  · obtain ⟨C, hC, hspeed⟩ := G.speed
    refine ⟨β⁻¹ * C, mul_pos (inv_pos.mpr hβ) hC, fun r hr => ?_⟩
    filter_upwards [hspeed (β * r) (mul_pos hβ hr)] with t ht
    simpa only [mul_assoc] using dilate_speed_lub hβ ht
  · obtain ⟨ρExt, uExt, hρExt, huExt, he⟩ := G.smooth_extension
    refine ⟨dilateScalar α β ρExt, dilateVector β uExt,
      smooth_dilateScalar hρExt (mapsTo_dilate_punctured T hβ.ne'),
      smooth_dilateVector huExt (mapsTo_dilate_punctured T hβ.ne'), fun t ht x hx => ?_⟩
    obtain ⟨hD, hV⟩ := he t ht (β • x) (smul_ne_zero hβ.ne' hx)
    exact ⟨by rw [dilateScalar]; exact congrArg (α * ·) hD,
      by rw [dilateVector]; exact congrArg (β⁻¹ • ·) hV⟩
  · obtain ⟨Cρ, hCρ, Cu, hCu, hlim⟩ := G.far_field
    have hρ' : 0 < (α / β ^ (3 / 4 : ℝ)) * Cρ := by positivity
    have hu' : 0 < (β⁻¹ / β ^ (1 / 4 : ℝ)) * Cu := by positivity
    refine ⟨_, hρ', _, hu', fun t ht => ?_⟩
    obtain ⟨hD, hV⟩ := hlim t ht
    exact ⟨by simpa only [dilateScalar, dilateSpace, smul_smul] using
        dilate_radial_limit hβ (a := α) hD,
      by simpa only [dilateVector, dilateSpace, smul_smul, radius_dilate (inv_nonneg.mpr hβ.le)] using
        dilate_radial_limit hβ (a := β⁻¹) hV⟩

/-- Theorem 1 with any positive pressure coefficient and radial viscosity. -/
theorem theorem1_physical {K μ lam : ℝ} (hK : 0 < K) (hν : 0 < 2 * μ + lam)
    {T : ℝ} (hT : 0 < T) :
    ∃ G : GlobalImplosion T, PhysicalGlobalLaws K μ lam (physicalDensityScale K (2 * μ + lam))
      (physicalSpaceScale K (2 * μ + lam)) G := by
  obtain ⟨G⟩ := theorem1 T hT
  exact ⟨G, G.rescale hK hν⟩

/-- The conclusions of Theorem 2 with the transformed radii and exterior density. -/
structure PhysicalLocalLaws (K μ lam α β a : ℝ) {T : ℝ} {G : GlobalImplosion T}
    {r₁ r₂ : ℝ} (S : LocalizedImplosion (a / α) G r₁ r₂)
    (inner : ℝ := r₁ / β) (outer : ℝ := r₂ / β) : Prop where
  smooth_density : ContDiffOn ℝ ∞ (dilateScalar α β S.ρ) (timeStrip T)
  smooth_velocity : ContDiffOn ℝ ∞ (dilateVector β S.u) (timeStrip T)
  smooth_force : ContDiffOn ℝ ∞ (dilateVector β S.f) (timeStrip T)
  radial_density : scalarRadial T (dilateScalar α β S.ρ)
  radial_velocity : vectorRadial T (dilateVector β S.u)
  radial_force : vectorRadial T (dilateVector β S.f)
  positive_density : ∀ z ∈ timeStrip T, 0 < dilateScalar α β S.ρ z
  mass : solvesMass T (dilateScalar α β S.ρ) (dilateVector β S.u)
  momentum : solvesPhysicalMomentum T K μ lam
    (dilateScalar α β S.ρ) (dilateVector β S.u) (dilateVector β S.f)
  core_agreement : ∀ z ∈ timeStrip T, radius z.2 ≤ inner →
    dilateScalar α β S.ρ z = dilateScalar α β G.ρ z ∧ dilateVector β S.u z = dilateVector β G.u z
  exterior_constant : ∀ z ∈ timeStrip T, outer ≤ radius z.2 →
    dilateScalar α β S.ρ z = a ∧ dilateVector β S.u z = 0
  force_support : ∀ z ∈ timeStrip T, radius z.2 < inner ∨ outer < radius z.2 →
    dilateVector β S.f z = 0
  force_extension : ∃ δ > 0,
    ContDiffOn ℝ ∞ (dilateVector β S.f) (Ioo (T - δ) (T + δ) ×ˢ (univ : Set Point)) ∧
    (∀ z : SpaceTime, z.1 ∈ Ioo (T - δ) (T + δ) →
      radius z.2 < inner ∨ outer < radius z.2 → dilateVector β S.f z = 0) ∧
    ∃ F : ℝ → ℝ → ℝ, ∀ z : SpaceTime, z.1 ∈ Ioo (T - δ) (T + δ) →
      dilateVector β S.f z = F z.1 (radius z.2) • z.2
  smooth_density_at_collapse :
    ContDiffOn ℝ ∞ (dilateScalar α β S.ρ) (Icc 0 T ×ˢ {x : Point | x ≠ 0})
  smooth_velocity_at_collapse :
    ContDiffOn ℝ ∞ (dilateVector β S.u) (Icc 0 T ×ˢ {x : Point | x ≠ 0})
  relative_energy : ∃ C : ℝ, ∀ t ∈ Ico 0 T,
    Integrable (physicalEnergyDensity K a (dilateScalar α β S.ρ) (dilateVector β S.u) t) ∧
    (∫ x, physicalEnergyDensity K a (dilateScalar α β S.ρ) (dilateVector β S.u) t x) ≤ C

theorem LocalizedImplosion.rescale {T K μ lam a r₁ r₂ : ℝ} {G : GlobalImplosion T}
    (hK : 0 < K) (hν : 0 < 2 * μ + lam) (ha : 0 < a)
    {S : LocalizedImplosion (a / physicalDensityScale K (2 * μ + lam)) G r₁ r₂} :
    PhysicalLocalLaws K μ lam (physicalDensityScale K (2 * μ + lam))
      (physicalSpaceScale K (2 * μ + lam)) a S := by
  let α := physicalDensityScale K (2 * μ + lam)
  let β := physicalSpaceScale K (2 * μ + lam)
  change PhysicalLocalLaws K μ lam α β a S
  have hs : 0 < α ∧ 0 < β ∧ gamma * K * α ^ (gamma - 1) * β ^ 2 = 1 ∧
      (2 * μ + lam) * β ^ 2 = 2 * α := physical_scales hK hν
  obtain ⟨hα, hβ, hk, hv⟩ := hs
  have hu := smooth_dilateVector S.smooth_velocity (mapsTo_dilate_strip T β)
  have hrad := radial_dilateVector hβ S.radial_velocity
  have href : α * (a / α) = a := by field_simp
  have hin (z : SpaceTime) (hr : radius z.2 < r₁ / β ∨ r₂ / β < radius z.2) :
      radius (dilateSpace β z).2 < r₁ ∨ r₂ < radius (dilateSpace β z).2 := by
    simp only [dilateSpace, radius_dilate hβ.le, mul_comm β]
    exact hr.imp (lt_div_iff₀ hβ).mp (div_lt_iff₀ hβ).mp
  refine {
    smooth_density := smooth_dilateScalar S.smooth_density (mapsTo_dilate_strip T β)
    smooth_velocity := hu
    smooth_force := smooth_dilateVector S.smooth_force (mapsTo_dilate_strip T β)
    radial_density := radial_dilateScalar hβ.le S.radial_density
    radial_velocity := hrad
    radial_force := radial_dilateVector hβ S.radial_force
    positive_density := fun z hz => mul_pos hα (S.positive_density _ (mapsTo_dilate_strip T β hz))
    mass := dilate_mass hβ S.mass
    momentum := (solvesPhysicalMomentum_iff_radial hu hrad).2
      (dilate_momentum hα hβ hk hv S.positive_density S.momentum)
    core_agreement := ?_
    exterior_constant := ?_
    force_support := ?_
    force_extension := ?_
    smooth_density_at_collapse := smooth_dilateScalar S.smooth_density_at_collapse
      (mapsTo_dilate_punctured T hβ.ne')
    smooth_velocity_at_collapse := smooth_dilateVector S.smooth_velocity_at_collapse
      (mapsTo_dilate_punctured T hβ.ne')
    relative_energy := ?_
  }
  · intro z hz hr
    have hr' : radius (dilateSpace β z).2 ≤ r₁ := by
      simpa only [dilateSpace, radius_dilate hβ.le, mul_comm β] using (le_div_iff₀ hβ).1 hr
    obtain ⟨hD, hV⟩ := S.core_agreement _ (mapsTo_dilate_strip T β hz) hr'
    exact ⟨congrArg (α * ·) hD, congrArg (β⁻¹ • ·) hV⟩
  · intro z hz hr
    have hr' : r₂ ≤ radius (dilateSpace β z).2 := by
      simpa only [dilateSpace, radius_dilate hβ.le, mul_comm β] using (div_le_iff₀ hβ).1 hr
    obtain ⟨hD, hV⟩ := S.exterior_constant _ (mapsTo_dilate_strip T β hz) hr'
    have hD' : S.ρ (dilateSpace β z) = a / α := hD
    exact ⟨by rw [dilateScalar, hD', href], by rw [dilateVector, hV, smul_zero]⟩
  · intro z hz hr
    simp [dilateVector, S.force_support _ (mapsTo_dilate_strip T β hz) (hin z hr)]
  · obtain ⟨δ, hδ, hf, hzero, F, hF⟩ := S.force_extension
    refine ⟨δ, hδ, smooth_dilateVector hf (fun z hz => ⟨hz.1, mem_univ _⟩),
      fun z hz hr => ?_, fun t r => F t (β * r), fun z hz => ?_⟩
    · simp [dilateVector, hzero (dilateSpace β z) hz (hin z hr)]
    · rw [dilateVector, hF (dilateSpace β z) hz]
      simp only [dilateSpace, radius_dilate hβ.le, smul_smul]
      congr 1
      field_simp
  · simpa only [href] using dilate_relativeEnergy hα hβ (div_pos ha hα).le hk S.positive_density S.relative_energy

/-- Theorem 2 for arbitrary physical constants and arbitrary positive exterior density. -/
theorem theorem2_physical {K μ lam a : ℝ} (hK : 0 < K) (hν : 0 < 2 * μ + lam) (ha : 0 < a) :
    let α := physicalDensityScale K (2 * μ + lam)
    let β := physicalSpaceScale K (2 * μ + lam)
    ∃ T > 0, ∃ G : GlobalImplosion T, ∃ S : LocalizedImplosion (a / α) G,
      PhysicalGlobalLaws K μ lam α β G ∧ PhysicalLocalLaws K μ lam α β a S := by
  have hα := (physical_scales hK hν).1
  obtain ⟨T, hT, G, ⟨S⟩⟩ := theorem2 _ (div_pos ha hα)
  exact ⟨T, hT, G, S, G.rescale hK hν, LocalizedImplosion.rescale (S := S) hK hν ha⟩

/-- Theorem 2 at prescribed physical radii, with the same rescaled core as Theorem 1. -/
theorem theorem2_physical_annulus {K μ lam a r₁ r₂ : ℝ}
    (hK : 0 < K) (hν : 0 < 2 * μ + lam) (ha : 0 < a) (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂) :
    let α := physicalDensityScale K (2 * μ + lam)
    let β := physicalSpaceScale K (2 * μ + lam)
    ∃ T > 0, ∃ G : GlobalImplosion T, ∃ S : LocalizedImplosion (a / α) G (β * r₁) (β * r₂),
      PhysicalGlobalLaws K μ lam α β G ∧ PhysicalLocalLaws K μ lam α β a S r₁ r₂ := by
  let α := physicalDensityScale K (2 * μ + lam)
  let β := physicalSpaceScale K (2 * μ + lam)
  obtain ⟨hα, hβ, _, _⟩ := physical_scales hK hν
  obtain ⟨T, hT, G, ⟨S⟩⟩ := theorem2_annulus (div_pos ha hα)
    (mul_pos hβ hr₁) (mul_lt_mul_of_pos_left hr₂ hβ)
  refine ⟨T, hT, G, S, G.rescale hK hν, ?_⟩
  have hr₁' : β * r₁ / β = r₁ := mul_div_cancel_left₀ _ hβ.ne'
  have hr₂' : β * r₂ / β = r₂ := mul_div_cancel_left₀ _ hβ.ne'
  have h : PhysicalLocalLaws K μ lam α β a S (β * r₁ / β) (β * r₂ / β) :=
    LocalizedImplosion.rescale (S := S) hK hν ha
  simpa only [hr₁', hr₂'] using h

theorem stokes_radial_viscosity_pos {μ : ℝ} (hμ : 0 < μ) : 0 < 2 * μ + (-(2 / 3) * μ) := by
  linarith

/-- A smooth extension away from the origin with a strictly positive density at collapse. -/
def HasPositiveSmoothExtension (T : ℝ) (ρ : ScalarField) (u : VectorField) : Prop :=
  ∃ ρExt : ScalarField, ∃ uExt : VectorField,
    ContDiffOn ℝ ∞ ρExt (Icc 0 T ×ˢ {x : Point | x ≠ 0}) ∧
    ContDiffOn ℝ ∞ uExt (Icc 0 T ×ˢ {x : Point | x ≠ 0}) ∧
    (∀ t ∈ Ico 0 T, ∀ x : Point, x ≠ 0 →
      ρExt (t, x) = ρ (t, x) ∧ uExt (t, x) = u (t, x)) ∧
    ∀ x : Point, x ≠ 0 → 0 < ρExt (T, x)

private theorem HasPositiveSmoothExtension.dilate {T α β : ℝ} {ρ : ScalarField} {u : VectorField}
    (h : HasPositiveSmoothExtension T ρ u) (hα : 0 < α) (hβ : β ≠ 0) :
    HasPositiveSmoothExtension T (dilateScalar α β ρ) (dilateVector β u) := by
  obtain ⟨ρExt, uExt, hρExt, huExt, he, hpos⟩ := h
  have hmap := mapsTo_dilate_punctured T hβ
  refine ⟨dilateScalar α β ρExt, dilateVector β uExt,
    smooth_dilateScalar hρExt hmap, smooth_dilateVector huExt hmap, ?_, ?_⟩
  · intro t ht x hx
    obtain ⟨hρ, hu⟩ := he t ht (β • x) (smul_ne_zero hβ hx)
    exact ⟨congrArg (α * ·) hρ, congrArg (β⁻¹ • ·) hu⟩
  · intro x hx
    exact mul_pos hα (hpos (β • x) (smul_ne_zero hβ hx))

/-- The certified solution of Theorem 1 has a positive density trace off the origin. -/
theorem theorem1_with_positive_trace (T : ℝ) (hT : 0 < T) :
    ∃ G : GlobalImplosion T, HasPositiveSmoothExtension T G.ρ G.u := by
  obtain ⟨ν, ⟨p⟩⟩ := exists_certified_matched_input
  obtain ⟨G, hGρ, hGu⟩ := p.exists_global_implosion hT
  obtain ⟨ρExt, uExt, hρExt, huExt, he, hpos⟩ := p.positive_smooth_extension T
  refine ⟨G, ρExt, uExt, hρExt, huExt, ?_, hpos⟩
  intro t ht x _
  simpa only [hGρ, hGu] using he (t, x) ht.2

/-- The positive density trace for arbitrary physical pressure and radial viscosity. -/
theorem theorem1_physical_with_positive_trace {K μ lam : ℝ}
    (hK : 0 < K) (hν : 0 < 2 * μ + lam) {T : ℝ} (hT : 0 < T) :
    let α := physicalDensityScale K (2 * μ + lam)
    let β := physicalSpaceScale K (2 * μ + lam)
    ∃ G : GlobalImplosion T, PhysicalGlobalLaws K μ lam α β G ∧
      HasPositiveSmoothExtension T (dilateScalar α β G.ρ) (dilateVector β G.u) := by
  obtain ⟨G, h⟩ := theorem1_with_positive_trace T hT
  obtain ⟨hα, hβ, _, _⟩ := physical_scales hK hν
  exact ⟨G, G.rescale hK hν, h.dilate hα hβ.ne'⟩

end

end ConstantViscosity
