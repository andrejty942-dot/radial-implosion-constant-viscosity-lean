module

public import RadialImplosion.ProfileUnits
public import RadialImplosion.RelativeEnergy
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

@[expose] public section

open Filter Finset Set
open scoped ContDiff Topology

namespace RadialImplosion

variable [ProfileNormalization]

noncomputable section

def coreDensity (T θ : ℝ) (R : ℝ → ℝ) : ScalarField :=
  fun z => scalarAnsatz T θ (-a θ) (rescaleProfile (densityScale θ) (radiusScale θ) R) z.1 (radius z.2)

def coreVelocity (T θ : ℝ) (V : ℝ → ℝ) : VectorField :=
  fun z i => scalarAnsatz T θ (b θ - 1) (rescaleProfile (radiusScale θ) (radiusScale θ) V)
    z.1 (radius z.2) / radius z.2 * z.2 i

def cartesianMassResidual (ρ : ScalarField) (u : VectorField) (z : SpaceTime) : ℝ :=
  timeDeriv ρ z + ∑ j, spaceDeriv j (fun w => ρ w * u w j) z

omit [ProfileNormalization] in
theorem cartesianMassResidual_contDiffOn {ρ : ScalarField} {u : VectorField} {U : Set SpaceTime}
    (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ U) (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (cartesianMassResidual ρ u) U := by
  exact (contDiffOn_timeDeriv hU hρ).add <| ContDiffOn.sum fun i _ =>
    contDiffOn_spaceDeriv i hU (hρ.mul (contDiffOn_pi.mp hu i))

theorem coreDensity_pos {T θ t : ℝ} {R : ℝ → ℝ} {x : Point} (ht : t < T)
    (hR : ∀ ξ ≥ 0, 0 < R ξ) : 0 < coreDensity T θ R (t, x) :=
  mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht) _) <| mul_pos (densityScale_pos θ) <|
    hR _ (div_nonneg (mul_nonneg (radius_nonneg x) (Real.rpow_nonneg (sub_nonneg.mpr ht.le) _))
      (radiusScale_pos θ).le)

private theorem differentiableAt_on_positive {H : ℝ → ℝ} {x : ℝ}
    (h : ContDiffOn ℝ ∞ H (Ioi 0)) (hx : 0 < x) : DifferentiableAt ℝ H x :=
  (h.differentiableOn (by simp) x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)

/-- The normalized profile equations give the unforced Cartesian equations
at each point before collapse with a positive radius. -/
theorem core_equations_off_origin {T θ t : ℝ} {x : Point} {R V : ℝ → ℝ}
    (hθ : θ ∈ parameterInterval) (ht : t < T) (hx : 0 < radius x)
    (hR : ContDiffOn ℝ ∞ R (Ioi 0)) (hV : ContDiffOn ℝ ∞ V (Ioi 0))
    (hpos : ∀ ξ > 0, 0 < R ξ)
    (hMass : ∀ ξ > 0, normalizedMassResidual θ R V ξ = 0)
    (hMomentum : ∀ ξ > 0, normalizedMomentumResidual θ R V ξ = 0) :
    cartesianMassResidual (coreDensity T θ R) (coreVelocity T θ V) (t, x) = 0 ∧
      momentumForce θ (coreDensity T θ R) (coreVelocity T θ V) (t, x) = 0 := by
  let r := radius x
  let k := radiusScale θ
  let ξ := similarityCoordinate T θ t r
  let ℛ := rescaleProfile (densityScale θ) k R
  let 𝒱 := rescaleProfile k k V
  let ρ := scalarAnsatz T θ (-a θ) ℛ
  let v := scalarAnsatz T θ (b θ - 1) 𝒱
  have hk : 0 < k := radiusScale_pos θ
  have hξ : 0 < ξ := similarityCoordinate_pos ht hx
  have hz : 0 < ξ / k := div_pos hξ hk
  have hR' := differentiableAt_on_positive hR hz
  have hV' : ∀ᶠ z in 𝓝 (ξ / k), DifferentiableAt ℝ V z :=
    (eventually_gt_nhds hz).mono fun _ hz => differentiableAt_on_positive hV hz
  have hV'' := differentiableAt_on_positive (hV.deriv_of_isOpen isOpen_Ioi (by simp)) hz
  have hPhysR : DifferentiableAt ℝ ℛ ξ := (rescaleProfile_hasDerivAt hR').differentiableAt
  have hPhysPos : 0 < ℛ ξ := mul_pos (densityScale_pos θ) (hpos _ hz)
  have hPhysV : ∀ᶠ q in 𝓝 ξ, DifferentiableAt ℝ 𝒱 q := by
    have hc : Continuous (fun q : ℝ => q / k) := continuous_id.div_const k
    exact (hc.continuousAt.tendsto.eventually hV').mono fun _ hq =>
      (rescaleProfile_hasDerivAt hq).differentiableAt
  have hPhysV' : DifferentiableAt ℝ (deriv 𝒱) ξ :=
    (rescaleProfile_hasDerivAt (c := k / k) (k := k) hV'').differentiableAt.congr_of_eventuallyEq
      (rescaleProfile_deriv_eventually_eq (c := k) hV')
  have hm : radialMassResidual ρ v t r = 0 := by
    change radialMassResidual (scalarAnsatz T θ (-a θ) ℛ) (scalarAnsatz T θ (b θ - 1) 𝒱) t r = 0
    rw [radialMassResidual_similarity ht hx hPhysR hPhysV.self_of_nhds,
      massResidual_rescaleProfile hk hξ hR' hV'.self_of_nhds, hMass _ hz, mul_zero, mul_zero]
  have hp : radialMomentumResidual θ ρ v t r = 0 := by
    change radialMomentumResidual θ (scalarAnsatz T θ (-a θ) ℛ) (scalarAnsatz T θ (b θ - 1) 𝒱) t r = 0
    rw [radialMomentumResidual_similarity hθ ht hx hPhysR hPhysPos hPhysV hPhysV',
      physicalProfileMomentum_rescale hθ hξ hR' (hpos _ hz) hV' hV'',
      hMomentum _ hz, mul_zero, mul_zero]
  have hρr : DifferentiableAt ℝ (ρ t) r := (scalarAnsatz_radius_derivative hPhysR).differentiableAt
  have hv : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ (v t) s := by
    have hc : Continuous (similarityCoordinate T θ t) := continuous_id.mul continuous_const
    exact (hc.continuousAt.tendsto.eventually hPhysV).mono fun _ hs =>
      (scalarAnsatz_radius_derivative hs).differentiableAt
  have hvv : DifferentiableAt ℝ (deriv (v t)) r :=
    (scalarAnsatz_radius_derivative (κ := b θ - 1 - b θ) hPhysV').differentiableAt.congr_of_eventuallyEq
      (deriv_scalarAnsatz_radius_eventually_eq ht hPhysV)
  have hvt : DifferentiableAt ℝ (fun s => v s r) t :=
    (scalarAnsatz_time_derivative ht hPhysV.self_of_nhds).differentiableAt
  refine ⟨cartesian_mass_of_radial_residual hx hρr hv.self_of_nhds hm, ?_⟩
  funext j
  have hρp : 0 < ρ t r := mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht) _) hPhysPos
  change momentumForce θ (fun z => ρ z.1 (radius z.2))
    (fun z i => v z.1 (radius z.2) / radius z.2 * z.2 i) (t, x) j = 0
  rw [momentumForce_radial_speed hx hρr hρp hv hvv hvt j, hp, zero_div, zero_mul]

/-- The core solves both equations on the whole time strip once the
radial profiles induce smooth fields at the origin. -/
theorem core_solves_from_profile {T θ : ℝ} {R V : ℝ → ℝ}
    (hθ : θ ∈ parameterInterval)
    (hR : ContDiffOn ℝ ∞ R (Ioi 0)) (hV : ContDiffOn ℝ ∞ V (Ioi 0))
    (hpos : ∀ ξ ≥ 0, 0 < R ξ)
    (hMass : ∀ ξ > 0, normalizedMassResidual θ R V ξ = 0)
    (hMomentum : ∀ ξ > 0, normalizedMomentumResidual θ R V ξ = 0)
    (hρ : ContDiffOn ℝ ∞ (coreDensity T θ R) (Iio T ×ˢ (univ : Set Point)))
    (hu : ContDiffOn ℝ ∞ (coreVelocity T θ V) (Iio T ×ˢ (univ : Set Point))) :
    solvesMass T (coreDensity T θ R) (coreVelocity T θ V) ∧
      solvesMomentum T θ (coreDensity T θ R) (coreVelocity T θ V) (fun _ => 0) := by
  let ρ := coreDensity T θ R
  let u := coreVelocity T θ V
  let U : Set SpaceTime := Iio T ×ˢ univ
  have hU : IsOpen U := isOpen_Iio.prod isOpen_univ
  have hp (z : SpaceTime) (hz : z ∈ U) : 0 < ρ z :=
    coreDensity_pos hz.1 hpos
  have htc (t : ℝ) : Continuous (fun x : Point => (t, x)) := continuous_const.prodMk continuous_id
  have hmap (t : ℝ) (ht : t < T) : MapsTo (fun x : Point => (t, x)) univ U := fun _ _ => ⟨ht, mem_univ _⟩
  have hd : Dense ({(0 : Point)}ᶜ : Set Point) := dense_compl_singleton 0
  have hloc (t : ℝ) (ht : t < T) (x : Point) (hx : x ≠ 0) :=
    core_equations_off_origin hθ ht ((norm_pos_iff.mpr hx).trans_le (norm_le_radius x)) hR hV
      (fun ξ hξ => hpos ξ hξ.le) hMass hMomentum
  constructor
  · rintro ⟨t, x⟩ ht
    have hcont : Continuous (fun x => cartesianMassResidual ρ u (t, x)) :=
      continuousOn_univ.mp ((cartesianMassResidual_contDiffOn hU hρ hu).continuousOn.comp
        (htc t).continuousOn (hmap t ht.1.2))
    have heq := Continuous.ext_on hd hcont continuous_const
      (fun z hz => (hloc t ht.1.2 z (by simpa using hz)).1)
    exact congrFun heq x
  · have hforce := solvesMomentum_momentumForce (T := T) (θ := θ) (ρ := ρ) (u := u)
      (fun z hz => hp z ⟨hz.1.2, hz.2⟩)
    rintro ⟨t, x⟩ ht i
    have hcont : Continuous (fun x => momentumForce θ ρ u (t, x)) :=
      continuousOn_univ.mp ((momentumForce_contDiffOn hU hρ hu hp).continuousOn.comp
        (htc t).continuousOn (hmap t ht.1.2))
    have heq := Continuous.ext_on hd hcont continuous_const
      (fun z hz => (hloc t ht.1.2 z (by simpa using hz)).2)
    simpa only [congrFun heq x] using hforce (t, x) ht i

end

end RadialImplosion
