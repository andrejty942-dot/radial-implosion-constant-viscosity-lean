import ConstantViscosity.CertifiedLocalization
import ConstantViscosity.AnnularLocalization
import Mathlib.Analysis.Calculus.Deriv.Shift

open Filter RadialImplosion Set
open scoped BigOperators ContDiff Topology

namespace ConstantViscosity

/-- The fields in Theorem 2 of the constant-viscosity v2 preprint.
The core is an unforced solution of Theorem 1 at the same singular time. -/
structure LocalizedImplosion (ρInfinity : ℝ) {T : ℝ} (core : GlobalImplosion T)
    (r₁ : ℝ := 1) (r₂ : ℝ := 2) where
  ρ : ScalarField
  u : VectorField
  f : VectorField
  smooth_density : ContDiffOn ℝ ∞ ρ (timeStrip T)
  smooth_velocity : ContDiffOn ℝ ∞ u (timeStrip T)
  smooth_force : ContDiffOn ℝ ∞ f (timeStrip T)
  radial_density : scalarRadial T ρ
  radial_velocity : vectorRadial T u
  radial_force : vectorRadial T f
  positive_density : ∀ z ∈ timeStrip T, 0 < ρ z
  mass : solvesMass T ρ u
  momentum : solvesConstantMomentum T ρ u f
  core_agreement : ∀ z ∈ timeStrip T, radius z.2 ≤ r₁ →
    ρ z = core.ρ z ∧ u z = core.u z
  exterior_constant : ∀ z ∈ timeStrip T, r₂ ≤ radius z.2 → ρ z = ρInfinity ∧ u z = 0
  force_support : ∀ z ∈ timeStrip T, radius z.2 < r₁ ∨ r₂ < radius z.2 → f z = 0
  force_extension : ∃ δ > 0,
    ContDiffOn ℝ ∞ f (Ioo (T - δ) (T + δ) ×ˢ (univ : Set Point)) ∧
    (∀ z : SpaceTime, z.1 ∈ Ioo (T - δ) (T + δ) →
      radius z.2 < r₁ ∨ r₂ < radius z.2 → f z = 0) ∧
    ∃ F : ℝ → ℝ → ℝ, ∀ z : SpaceTime, z.1 ∈ Ioo (T - δ) (T + δ) →
      f z = F z.1 (radius z.2) • z.2
  smooth_density_at_collapse : ContDiffOn ℝ ∞ ρ (Icc 0 T ×ˢ {x : Point | x ≠ 0})
  smooth_velocity_at_collapse : ContDiffOn ℝ ∞ u (Icc 0 T ×ˢ {x : Point | x ≠ 0})
  relative_energy : uniformlyFiniteEnergy T ρInfinity ρ u

def theorem2Statement : Prop :=
  ∀ ρInfinity > 0, ∃ T > 0, ∃ core : GlobalImplosion T, Nonempty (LocalizedImplosion ρInfinity core)

noncomputable section

private def shiftTime (c : ℝ) (z : SpaceTime) : SpaceTime := (z.1 + c, z.2)

private theorem timeDeriv_shiftTime (c : ℝ) (g : ScalarField) (z : SpaceTime) :
    timeDeriv (g ∘ shiftTime c) z = timeDeriv g (shiftTime c z) :=
  deriv_comp_add_const (fun t => g (t, z.2)) c z.1

private theorem spaceDeriv_shiftTime (c : ℝ) (g : ScalarField) (z : SpaceTime) (j : Fin 3) :
    spaceDeriv j (g ∘ shiftTime c) z = spaceDeriv j g (shiftTime c z) := rfl

private theorem mass_shiftTime (c : ℝ) (ρ : ScalarField) (u : VectorField) (z : SpaceTime) :
    cartesianMassResidual (ρ ∘ shiftTime c) (u ∘ shiftTime c) z =
      cartesianMassResidual ρ u (shiftTime c z) := by
  change timeDeriv (ρ ∘ shiftTime c) z +
    ∑ j, spaceDeriv j ((fun w => ρ w * u w j) ∘ shiftTime c) z = _
  simp only [timeDeriv_shiftTime, spaceDeriv_shiftTime, cartesianMassResidual]

private theorem momentumForce_shiftTime (c : ℝ) (ρ : ScalarField) (u : VectorField) (z : SpaceTime) :
    momentumForce 0 (ρ ∘ shiftTime c) (u ∘ shiftTime c) z =
      momentumForce 0 ρ u (shiftTime c z) := by
  have hs (i j : Fin 3) :
      stress 0 (ρ ∘ shiftTime c) (u ∘ shiftTime c) i j = stress 0 ρ u i j ∘ shiftTime c := by
    simp only [stress_zero]
    funext w
    change spaceDeriv j ((fun v => u v i) ∘ shiftTime c) w +
      spaceDeriv i ((fun v => u v j) ∘ shiftTime c) w = _
    simp only [spaceDeriv_shiftTime, Function.comp_apply, constantStress]
  funext i
  simp only [momentumForce, hs]
  change ((ρ (shiftTime c z)) * (timeDeriv ((fun w => u w i) ∘ shiftTime c) z +
      ∑ j, u (shiftTime c z) j * spaceDeriv j ((fun w => u w i) ∘ shiftTime c) z) +
      spaceDeriv i ((fun w => pressure (ρ w)) ∘ shiftTime c) z -
      ∑ j, spaceDeriv j (stress 0 ρ u i j ∘ shiftTime c) z) / ρ (shiftTime c z) = _
  simp only [timeDeriv_shiftTime, spaceDeriv_shiftTime]

/-- The matched solution supplies all the core hypotheses of the localization lemma. -/
private theorem MatchedInput.annular_core [ν : ProfileNormalization] (p : MatchedInput ν) :
    ∃ ρ : ScalarField, ∃ u : VectorField,
      (∀ z : SpaceTime, z.1 < 1 → ρ z = p.density 1 z ∧ u z = p.velocity 1 z) ∧
      ContDiffOn ℝ ∞ ρ (Ioo (0 : ℝ) 1 ×ˢ univ) ∧
      ContDiffOn ℝ ∞ u (Ioo (0 : ℝ) 1 ×ˢ univ) ∧
      ContDiffOn ℝ ∞ ρ (Ioc (0 : ℝ) 1 ×ˢ {x | x ≠ 0}) ∧
      ContDiffOn ℝ ∞ u (Ioc (0 : ℝ) 1 ×ˢ {x | x ≠ 0}) ∧
      (∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ univ, 0 < ρ z) ∧
      (∀ x : Point, x ≠ 0 → 0 < ρ (1, x)) ∧
      (∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ univ,
        ρ z = ρ (z.1, radius z.2 • axis 0) ∧
        u z = (u (z.1, radius z.2 • axis 0) 0 / radius z.2) • z.2) ∧
      (∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ univ, cartesianMassResidual ρ u z = 0) ∧
      (∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ univ, momentumForce 0 ρ u z = 0) := by
  obtain ⟨ρ, u, hρT, huT, heq, hposT⟩ := p.positive_smooth_extension 1
  obtain ⟨hρ, hu⟩ := p.smooth_before 1
  obtain ⟨hmass, hmom⟩ := p.unforced_equations 1
  let Past : Set SpaceTime := Ioo (0 : ℝ) 1 ×ˢ univ
  have hIio : Past ⊆ Iio 1 ×ˢ (univ : Set Point) := fun _ hz => ⟨hz.1.2, hz.2⟩
  have hClosed : Ioc (0 : ℝ) 1 ×ˢ {x : Point | x ≠ 0} ⊆
      Icc (0 : ℝ) 1 ×ˢ {x : Point | x ≠ 0} := prod_mono Ioc_subset_Icc_self Subset.rfl
  have hstrip : Past ⊆ timeStrip 1 := fun _ hz => ⟨⟨hz.1.1.le, hz.1.2⟩, hz.2⟩
  have hnear (z : SpaceTime) (ht : z.1 < 1) :
      ∀ᶠ w in 𝓝 z, ρ w = p.density 1 w ∧ u w = p.velocity 1 w :=
    (continuous_fst.continuousAt.eventually (eventually_lt_nhds ht)).mono fun w hw => heq w hw
  refine ⟨ρ, u, heq, (hρ.mono hIio).congr (fun z hz => (heq z hz.1.2).1),
    (hu.mono hIio).congr (fun z hz => (heq z hz.1.2).2), hρT.mono hClosed, huT.mono hClosed,
    (fun z hz => by rw [(heq z hz.1.2).1]; exact p.density_positive hz.1.2 z.2), hposT, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨D, hD⟩ := (p.radial 1).1
    obtain ⟨V, hV⟩ := (p.radial 1).2
    let x := radius z.2 • axis 0
    have hrx : radius x = radius z.2 := by simp [x, radius_smul, radius_axis_zero, abs_of_nonneg (radius_nonneg _)]
    have hx0 : x 0 = radius z.2 := by simp [x, axis]
    have hzx : (z.1, x) ∈ timeStrip 1 := ⟨(hstrip hz).1, mem_univ _⟩
    rw [(heq z hz.1.2).1, (heq z hz.1.2).2, (heq (z.1, x) hz.1.2).1,
      (heq (z.1, x) hz.1.2).2, hD z (hstrip hz), hD (z.1, x) hzx, hV z (hstrip hz),
      hV (z.1, x) hzx, hrx]
    refine ⟨rfl, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hx0]
    by_cases hr : radius z.2 = 0
    · have hzero : z.2 = 0 := norm_eq_zero.mp
        (le_antisymm ((norm_le_radius z.2).trans_eq hr) (norm_nonneg _))
      rw [hzero, smul_zero, smul_zero]
    · rw [mul_div_cancel_right₀ _ hr]
  · intro z hz
    have h := hnear z hz.1.2
    unfold cartesianMassResidual
    rw [timeDeriv_congr (h.mono fun _ hw => hw.1)]
    have hprod (j : Fin 3) : (fun w => ρ w * u w j) =ᶠ[𝓝 z]
        (fun w => p.density 1 w * p.velocity 1 w j) :=
      h.mono fun _ hw => congrArg₂ (· * ·) hw.1 (congrFun hw.2 j)
    simp_rw [spaceDeriv_congr _ (hprod _)]
    exact hmass z (hstrip hz)
  · intro z hz
    have h := hnear z hz.1.2
    rw [momentumForce_congr (h.mono fun _ hw => hw.1) (h.mono fun _ hw => hw.2)]
    funext i
    have hzero := solvesMomentum_zero_iff.mpr hmom z (hstrip hz) i
    simp only [Pi.zero_apply, mul_zero, add_zero] at hzero
    simp only [momentumForce, sub_eq_zero.mpr hzero, zero_div, Pi.zero_apply]

/-- Theorem 2 with arbitrary prescribed inner and outer radii in normalized units. -/
theorem theorem2_annulus {a r₁ r₂ : ℝ} (ha : 0 < a) (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂) :
    ∃ T > 0, ∃ core : GlobalImplosion T, Nonempty (LocalizedImplosion a core r₁ r₂) := by
  obtain ⟨ν, ⟨p⟩⟩ := exists_certified_matched_input
  obtain ⟨ρc, uc, heq, hρ, hu, hρT, huT, hpos, hposT, hrad, hmass, hmom⟩ := p.annular_core
  have hd : (0 : ℝ) < 1 := zero_lt_one
  have hsub : (1 : ℝ) - 1 = 0 := sub_self _
  obtain ⟨δ, hδ, _, D, v, F, hD, hV, hDT, hVT, hf, hP, hcore, hext, hm, hF, hzero⟩ :=
    annular_localization (T := 1) (d := 1) hd ha hr₁ hr₂
      (by simpa only [hsub] using hρ) (by simpa only [hsub] using hu)
      (by simpa only [hsub] using hρT) (by simpa only [hsub] using huT)
      (by simpa only [hsub] using hpos) hposT
      (by simpa only [hsub] using hrad)
      (by simpa only [hsub] using hmass) (by simpa only [hsub] using hmom)
  let T := δ / 2
  let c := 1 - T
  have hT : 0 < T := half_pos hδ
  let lift := shiftTime c
  have hlift : ContDiff ℝ ∞ lift := by
    change ContDiff ℝ ∞ (fun z : SpaceTime => (z.1 + c, z.2))
    fun_prop
  have hpast : MapsTo lift (timeStrip T) (Ioo (1 - δ) 1 ×ˢ univ) := by
    intro z hz
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · change 1 - δ < z.1 + c
      dsimp [c, T]
      linarith [hz.1.1]
    · change z.1 + (1 - T) < 1
      linarith [hz.1.2]
  have hclosed : MapsTo lift (Icc 0 T ×ˢ {x : Point | x ≠ 0})
      (Ioc (1 - δ) 1 ×ˢ {x : Point | x ≠ 0}) := by
    intro z hz
    refine ⟨⟨?_, ?_⟩, hz.2⟩
    · change 1 - δ < z.1 + c
      dsimp [c, T]
      linarith [hz.1.1]
    · change z.1 + (1 - T) ≤ 1
      linarith [hz.1.2]
  have hforceTime {t : ℝ} (ht : t ∈ Ioo (T - δ) (T + δ)) :
      t + c ∈ Ioo (1 - δ) (1 + δ) := ⟨by dsimp [c]; linarith [ht.1], by dsimp [c]; linarith [ht.2]⟩
  have hforceMap : MapsTo lift (Ioo (T - δ) (T + δ) ×ˢ univ) (Ioo (1 - δ) (1 + δ) ×ˢ univ) :=
    fun _ hz => ⟨hforceTime hz.1, hz.2⟩
  let ρ := radialDensityField D ∘ lift
  let u := radialSpeedField v ∘ lift
  let f₀ : VectorField := fun z => F z.1 (radius z.2) • z.2
  let f := f₀ ∘ lift
  have hρ' : ContDiffOn ℝ ∞ ρ (timeStrip T) := hD.comp hlift.contDiffOn hpast
  have hu' : ContDiffOn ℝ ∞ u (timeStrip T) := hV.comp hlift.contDiffOn hpast
  have hρT' : ContDiffOn ℝ ∞ ρ (Icc 0 T ×ˢ {x : Point | x ≠ 0}) := hDT.comp hlift.contDiffOn hclosed
  have huT' : ContDiffOn ℝ ∞ u (Icc 0 T ×ˢ {x : Point | x ≠ 0}) := hVT.comp hlift.contDiffOn hclosed
  have hf' : ContDiffOn ℝ ∞ f (Ioo (T - δ) (T + δ) ×ˢ univ) := hf.comp hlift.contDiffOn hforceMap
  have hP' : ∀ z ∈ timeStrip T, 0 < ρ z := fun z hz => hP _ (hpast hz)
  have hext' : ∀ z ∈ timeStrip T, r₂ ≤ radius z.2 → ρ z = a ∧ u z = 0 :=
    fun z hz hr => hext _ (hpast hz) hr
  have hcore' (z : SpaceTime) (hz : z ∈ timeStrip T) (hr : radius z.2 ≤ r₁) :
      ρ z = p.density T z ∧ u z = p.velocity T z := by
    have hp := hpast hz
    obtain ⟨h1, h2⟩ := hcore (lift z) hp hr
    obtain ⟨h3, h4⟩ := heq (lift z) hp.1.2
    have hτ : 1 - (z.1 + c) = T - z.1 := by dsimp [c]; ring
    exact ⟨h1.trans (h3.trans (by
      simp only [MatchedInput.density, coreDensity, scalarAnsatz, similarityCoordinate, lift, shiftTime, hτ])),
      h2.trans (h4.trans (by
        funext i
        simp only [MatchedInput.velocity, coreVelocity, scalarAnsatz, similarityCoordinate, lift, shiftTime, hτ]))⟩
  obtain ⟨G, hGρ, hGu⟩ := p.exists_global_implosion hT
  refine ⟨T, hT, G, ⟨{
    ρ := ρ
    u := u
    f := f
    smooth_density := hρ'
    smooth_velocity := hu'
    smooth_force := hf'.mono (fun z hz => ⟨⟨by dsimp [T]; linarith [hz.1.1],
      by linarith [hz.1.2]⟩, hz.2⟩)
    radial_density := ⟨fun t r => D (t + c) r, fun _ _ => rfl⟩
    radial_velocity := ⟨fun t r => v (t + c) r / r, fun _ _ => rfl⟩
    radial_force := ⟨fun t r => F (t + c) r, fun _ _ => rfl⟩
    positive_density := hP'
    mass := fun z hz => (mass_shiftTime c _ _ z).trans (hm _ (hpast hz))
    momentum := ?_
    core_agreement := fun z hz hr => by rw [hGρ, hGu]; exact hcore' z hz hr
    exterior_constant := hext'
    force_support := fun z hz hr => hzero (lift z)
      ⟨(hpast hz).1.1, (hpast hz).1.2.trans (lt_add_of_pos_right _ hδ)⟩ hr
    force_extension := ⟨δ, hδ, hf', fun z hz hr => hzero (lift z) (hforceTime hz) hr,
      fun t r => F (t + c) r, fun _ _ => rfl⟩
    smooth_density_at_collapse := hρT'
    smooth_velocity_at_collapse := huT'
    relative_energy := ?_
  }⟩⟩
  · apply solvesMomentum_zero_iff.mp
    intro z hz i
    have hfz : f z = momentumForce 0 ρ u z :=
      (hF (lift z) (hpast hz)).trans (momentumForce_shiftTime c _ _ z).symm
    rw [hfz]
    exact solvesMomentum_momentumForce hP' z hz i
  · obtain ⟨A, hA, B, hB, hpower⟩ := p.uniform_power_bounds T
    let K : Set Point := {x | r₁ ≤ radius x ∧ radius x ≤ r₂}
    have hK : IsCompact K := (isCompact_closedBall (0 : Point) r₂).of_isClosed_subset
      ((isClosed_le continuous_const continuous_radius).inter (isClosed_le continuous_radius continuous_const))
      (fun x hx => Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using (norm_le_radius x).trans hx.2))
    have hbox : IsCompact (Icc (0 : ℝ) T ×ˢ K) := isCompact_Icc.prod hK
    have hbox_sub : Icc 0 T ×ˢ K ⊆ Icc 0 T ×ˢ {x : Point | x ≠ 0} := by
      intro z hz
      refine ⟨hz.1, ?_⟩
      intro hx
      have hh := hz.2.1
      rw [hx, radius_zero] at hh
      exact hr₁.not_ge hh
    obtain ⟨C, hC⟩ := hbox.exists_bound_of_continuousOn (hρT'.continuousOn.mono hbox_sub)
    obtain ⟨E, hE⟩ := hbox.exists_bound_of_continuousOn
      ((continuous_radius.comp_continuousOn huT'.continuousOn).mono hbox_sub)
    let A' := max A (max C 0 / r₂ ^ (-beta 0))
    let B' := max B (max E 0 / r₂ ^ (-sigma 0))
    have hScale {q s e : ℝ} (he : e < 0) (hs : 0 < s) (h₂ : s ≤ r₂) :
        q ≤ (max q 0 / r₂ ^ e) * s ^ e := by
      have hp := Real.rpow_pos_of_pos (hr₁.trans hr₂) e
      calc
        q ≤ max q 0 := le_max_left _ _
        _ = (max q 0 / r₂ ^ e) * r₂ ^ e := (div_mul_cancel₀ _ hp.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow_iff_of_neg (hr₁.trans hr₂) hs he).2 h₂)
          (div_nonneg (le_max_right _ _) hp.le)
    refine uniformlyFiniteEnergy_of_radial_bounds (Cρ := A') (Cu := B')
      zero_mem_parameterInterval ha
      (hA.trans (le_max_left _ _)) (hB.trans (le_max_left _ _)) ?_ hP'
      (fun t ht x hr => hext' (t, x) ⟨ht, mem_univ _⟩ hr) ?_
    · intro t ht
      have hc : Continuous (fun x : Point => (t, x)) := continuous_const.prodMk continuous_id
      have hmap : MapsTo (fun x : Point => (t, x)) univ (timeStrip T) := fun _ _ => ⟨ht, mem_univ _⟩
      exact ⟨(continuousOn_univ.mp (hρ'.continuousOn.comp hc.continuousOn hmap)).measurable,
        (continuousOn_univ.mp (hu'.continuousOn.comp hc.continuousOn hmap)).measurable⟩
    · intro t ht x hx hr
      have hx' := (norm_pos_iff.mpr hx).trans_le (norm_le_radius x)
      have hp₁ := Real.rpow_nonneg hx'.le (-beta 0)
      have hp₂ := Real.rpow_nonneg hx'.le (-sigma 0)
      by_cases hin : radius x ≤ r₁
      · obtain ⟨hρx, hux⟩ := hcore' (t, x) ⟨ht, mem_univ _⟩ hin
        have ⟨h1, h2⟩ := hpower t ht.2 x hx'
        rw [← beta_zero] at h1
        rw [← sigma_zero] at h2
        rw [hρx, hux]
        exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp₁),
          h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp₂)⟩
      · have hb : (t, x) ∈ Icc 0 T ×ˢ K := ⟨⟨ht.1, ht.2.le⟩, ⟨le_of_not_ge hin, hr.le⟩⟩
        have h1 := (le_abs_self (ρ (t, x))).trans (by simpa only [Real.norm_eq_abs] using hC (t, x) hb)
        have h2 := (le_abs_self (radius (u (t, x)))).trans
          (by simpa only [Function.comp_apply, Real.norm_eq_abs] using hE (t, x) hb)
        exact ⟨h1.trans ((hScale (by norm_num [beta_zero]) hx' hr.le).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hp₁)),
          h2.trans ((hScale (by norm_num [sigma_zero]) hx' hr.le).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hp₂))⟩

end

/-- Theorem 2 of the constant-viscosity v2 preprint. -/
theorem theorem2 : theorem2Statement := by
  intro ρInfinity hInfinity
  exact theorem2_annulus hInfinity zero_lt_one (by norm_num)

end ConstantViscosity
