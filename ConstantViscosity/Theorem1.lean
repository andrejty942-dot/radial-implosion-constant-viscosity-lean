module

public import ConstantViscosity.Assembly
public import ConstantViscosity.Asymptotics
public import ConstantViscosity.LocalEnergy
public import RadialImplosion.ProfileGluing
import ConstantViscosity.CenterViscosity
import RadialImplosion.RadialSpeedEquation
import Mathlib.Topology.Order.Compact

@[expose] public section

open Asymptotics Filter MeasureTheory Metric Set RadialImplosion
open scoped BigOperators ContDiff Topology

namespace ConstantViscosity

noncomputable section

/-- Cartesian divergence of the constant stress, component by component. -/
def constantStressDivergence (u : VectorField) : VectorField :=
  fun z i => ∑ j, spaceDeriv j (constantStress u i j) z

variable [ν : ProfileNormalization]

private theorem profile_V_continuousOn (p : MatchedInput ν) :
    ContinuousOn p.profile.V (Ici 0) := by
  rw [← Icc_union_Ici_eq_Ici p.profile.L_pos.le]
  exact p.profile.V_cont.union_of_isClosed
    (p.profile.V_smooth.continuousOn.mono (fun _ hz => p.profile.L_pos.trans_le hz))
    isClosed_Icc isClosed_Ici

private theorem profile_V_tendsto_zero (p : MatchedInput ν) :
    Tendsto p.profile.V atTop (𝓝 0) := by
  have hb : 0 < b 0 := by rw [b_zero]; norm_num
  have hσ : 0 < sigma 0 := by rw [sigma_zero]; norm_num
  obtain ⟨g, hg, heq⟩ := exists_contDiff_extension_Icc_via_openai
    (Real.rpow_pos_of_pos p.profile.L_pos (-(b 0)⁻¹)) p.profile.ψ_smooth
  have htail :
      p.profile.V =ᶠ[atTop] fun r => r ^ (-sigma 0) * g (r ^ (-(b 0)⁻¹)) := by
    filter_upwards [eventually_gt_atTop p.profile.L] with r hr
    rw [p.profile.V_tail r hr, heq]
    exact ⟨Real.rpow_nonneg (p.profile.L_pos.trans hr).le _,
      (Real.rpow_le_rpow_iff_of_neg (p.profile.L_pos.trans hr) p.profile.L_pos
        (neg_lt_zero.mpr (inv_pos.mpr hb))).mpr hr.le⟩
  have hV := (tendsto_rpow_neg_atTop hσ).mul <|
    (hg.continuous.continuousAt (x := 0)).tendsto.comp
      (tendsto_rpow_neg_atTop (inv_pos.mpr hb))
  simpa only [zero_mul] using hV.congr' htail.symm

private theorem profile_V_global_max (p : MatchedInput ν) :
    ∃ ξv > 0, 0 < |p.profile.V ξv| ∧ ∀ ξ ≥ 0, |p.profile.V ξ| ≤ |p.profile.V ξv| := by
  obtain ⟨a, ha, hVa⟩ := p.velocity_profile_nonzero
  have hm : 0 < |p.profile.V a| := abs_pos.mpr hVa
  have hVlim := profile_V_tendsto_zero p
  have htail : ∀ᶠ x in atTop, |p.profile.V x| < |p.profile.V a| := by
    have h := (Metric.tendsto_nhds.1 hVlim.abs) |p.profile.V a| hm
    filter_upwards [h] with x hx
    simpa [dist_eq_norm] using hx
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp htail
  let L := max L₀ (a + 1)
  have hLa : a < L := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hLpos : 0 < L := lt_trans ha hLa
  have hcont : ContinuousOn (fun x => |p.profile.V x|) (Icc (0 : ℝ) L) :=
    (profile_V_continuousOn p).abs.mono Icc_subset_Ici_self
  obtain ⟨ξv, hξv, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, hLpos.le⟩⟩ hcont
  have hxa : |p.profile.V a| ≤ |p.profile.V ξv| := hmax ⟨ha.le, hLa.le⟩
  have hV0 : p.profile.V 0 = 0 := by
    simpa using p.profile.V_odd 0 ⟨le_rfl, p.profile.η_pos⟩
  have hξv0 : ξv ≠ 0 := by
    intro h0
    subst ξv
    rw [hV0, abs_zero] at hxa
    linarith
  have hξvpos : 0 < ξv := lt_of_le_of_ne hξv.1 (Ne.symm hξv0)
  refine ⟨ξv, hξvpos, lt_of_lt_of_le hm hxa, fun ξ hξ => ?_⟩
  by_cases hξL : ξ ≤ L
  · exact hmax ⟨hξ, hξL⟩
  · have hlt : |p.profile.V ξ| < |p.profile.V a| :=
      hL₀ ξ (le_trans (le_max_left _ _) (le_of_not_ge hξL))
    exact hlt.le.trans hxa

theorem MatchedInput.sup_velocity_rate (p : MatchedInput ν) {T : ℝ} (hT : 0 < T) :
    ∃ C_star > 0, ∀ r_star > 0, ∀ᶠ t in 𝓝[<] T,
      IsLUB {y | ∃ x : Point, radius x < r_star ∧ y = radius (p.velocity T (t, x))}
        (C_star * (T - t) ^ (-(1 / 5) : ℝ)) := by
  obtain ⟨ξv, hξv, hVpos, hVmax⟩ := profile_V_global_max p
  let k := radiusScale 0
  have hk : 0 < k := radiusScale_pos 0
  let C_star := k * |p.profile.V ξv|
  have hC : 0 < C_star := mul_pos hk hVpos
  refine ⟨C_star, hC, fun r_star hr_star => ?_⟩
  have hb : b 0 = 4 / 5 := b_zero
  have hb_pos : 0 < b 0 := by rw [hb]; norm_num
  have hb1 : b 0 - 1 = -(1 / 5 : ℝ) := by rw [hb]; norm_num
  let rPath (t : ℝ) := k * ξv * (T - t) ^ b 0
  have hτ := (remaining_time_tendsto T).mono_right nhdsWithin_le_nhds
  have hsmall : Tendsto rPath (𝓝[<] T) (𝓝 0) := by
    have hp := (Real.continuousAt_rpow_const 0 (b 0) (Or.inr hb_pos.le)).tendsto.comp hτ
    simpa [rPath, Real.zero_rpow hb_pos.ne'] using (tendsto_const_nhds (x := k * ξv)).mul hp
  filter_upwards [eventually_in_time T hT, hsmall.eventually (eventually_lt_nhds hr_star)] with t ht hrPath
  have hτpos : 0 < T - t := sub_pos.mpr ht.2
  have hbpow : 0 < (T - t) ^ b 0 := Real.rpow_pos_of_pos hτpos _
  have hvpow : 0 < (T - t) ^ (-(1 / 5) : ℝ) := Real.rpow_pos_of_pos hτpos _
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    by_cases hx0 : x = 0
    · subst x
      rw [p.center_velocity, radius_zero]
      exact mul_nonneg hC.le hvpow.le
    · have hrx : 0 < radius x := (norm_pos_iff.mpr hx0).trans_le (norm_le_radius x)
      have hsim := (p.similarity T (radius x + 1) (t, x) ⟨ht, mem_univ _⟩ (by linarith)).2
      dsimp only at hsim
      have hξnonneg : 0 ≤ radius x / (T - t) ^ b 0 / k := by positivity
      rw [hsim, radius_smul, abs_div, abs_of_pos hrx, div_mul_cancel₀ _ hrx.ne', abs_mul]
      change |(T - t) ^ (b 0 - 1)| * |k * p.profile.V (radius x / (T - t) ^ b 0 / k)| ≤ _
      rw [abs_of_pos (Real.rpow_pos_of_pos hτpos _), hb1, abs_mul, abs_of_pos hk]
      calc
        (T - t) ^ (-(1 / 5) : ℝ) * (k * |p.profile.V (radius x / (T - t) ^ b 0 / k)|)
            ≤ (T - t) ^ (-(1 / 5) : ℝ) * (k * |p.profile.V ξv|) := by
          apply mul_le_mul_of_nonneg_left _ hvpow.le
          exact mul_le_mul_of_nonneg_left (hVmax _ hξnonneg) hk.le
        _ = C_star * (T - t) ^ (-(1 / 5) : ℝ) := by dsimp [C_star]; ring
  · intro y hy
    have hrpos : 0 < rPath t := mul_pos (mul_pos hk hξv) hbpow
    let x : Point := rPath t • axis 0
    have hx : radius x = rPath t := by simp [x, radius_smul, radius_axis_zero, abs_of_pos hrpos]
    have hmem : radius (p.velocity T (t, x)) ∈
        {y | ∃ x : Point, radius x < r_star ∧ y = radius (p.velocity T (t, x))} :=
      ⟨x, hx.trans_lt hrPath, rfl⟩
    have heq : radius (p.velocity T (t, x)) = C_star * (T - t) ^ (-(1 / 5) : ℝ) := by
      have hsim := (p.similarity T (rPath t + 1) (t, x) ⟨ht, mem_univ _⟩ (by linarith)).2
      dsimp only at hsim
      have hcoord : radius x / (T - t) ^ b 0 / k = ξv := by
        rw [hx]
        dsimp [rPath]
        field_simp [hbpow.ne', hk.ne']
      rw [hsim, radius_smul, hx, abs_div, abs_of_pos hrpos, div_mul_cancel₀ _ hrpos.ne', abs_mul, ← hx]
      change |(T - t) ^ (b 0 - 1)| * |k * p.profile.V (radius x / (T - t) ^ b 0 / k)| = _
      rw [abs_of_pos (Real.rpow_pos_of_pos hτpos _), hb1, hcoord, abs_mul, abs_of_pos hk]
      dsimp [C_star]
      ring
    rw [← heq]
    exact hy hmem

theorem MatchedInput.uniform_asymptotics (p : MatchedInput ν) :
    ∃ Cρ > 0, ∃ Cu > 0, ∀ {t T : ℝ}, t < T →
      Tendsto (fun r : ℝ => r ^ (3 / 4 : ℝ) * p.density T (t, r • axis 0)) atTop (𝓝 Cρ) ∧
      Tendsto (fun r : ℝ => r ^ (1 / 4 : ℝ) * radius (p.velocity T (t, r • axis 0))) atTop (𝓝 Cu) := by
  let k := radiusScale 0
  let R₀ := densityScale 0
  have hk : 0 < k := radiusScale_pos 0
  have hR₀ : 0 < R₀ := densityScale_pos 0
  have hb : b 0 = 4 / 5 := b_zero
  have ha : a 0 = 3 / 5 := a_zero
  let Cρ := R₀ * k ^ (3 / 4 : ℝ) * p.profile.φ 0
  let Cu := k ^ (5 / 4 : ℝ) * |p.profile.ψ 0|
  have hCρ : 0 < Cρ := mul_pos (mul_pos hR₀ (Real.rpow_pos_of_pos hk _)) p.profile.φ_pos
  have hCu : 0 < Cu := mul_pos (Real.rpow_pos_of_pos hk _) (abs_pos.mpr p.inward_tail.ne)
  refine ⟨Cρ, hCρ, Cu, hCu, fun {t T} ht => ?_⟩
  have hτ : 0 < T - t := sub_pos.mpr ht
  let scale := k * (T - t) ^ b 0
  have hscale : 0 < scale := mul_pos hk (Real.rpow_pos_of_pos hτ _)
  constructor
  · have hlim := p.profile_limits.1.comp (tendsto_id.atTop_div_const hscale)
    have hconst := hlim.const_mul (R₀ * k ^ (3 / 4 : ℝ))
    refine hconst.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrx : radius (r • axis 0) = r := by simp [radius_smul, radius_axis_zero, abs_of_pos hr]
    change R₀ * k ^ (3 / 4 : ℝ) * ((r / scale) ^ (3 / 4 : ℝ) * p.profile.R (r / scale)) =
      r ^ (3 / 4 : ℝ) * p.density T (t, r • axis 0)
    have hD : p.density T (t, r • axis 0) = (T - t) ^ (-a 0) * (R₀ * p.profile.R (r / scale)) := by
      simp [MatchedInput.density, coreDensity, scalarAnsatz, rescaleProfile, similarityCoordinate,
        hrx, R₀, k, scale, div_eq_mul_inv, mul_assoc, Real.rpow_neg hτ.le]
    rw [hD, Real.div_rpow hr.le hscale.le, Real.mul_rpow hk.le (Real.rpow_nonneg hτ.le _),
      ← Real.rpow_mul hτ.le, hb, ha]
    have hτpow : (T - t) ^ ((4 / 5 : ℝ) * (3 / 4 : ℝ)) = ((T - t) ^ (-(3 / 5 : ℝ)))⁻¹ := by
      rw [show (4 / 5 : ℝ) * (3 / 4 : ℝ) = -(-(3 / 5 : ℝ)) by norm_num, Real.rpow_neg hτ.le]
    rw [hτpow]
    have hne1 : (T - t) ^ (-(3 / 5 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
    have hne2 : k ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
    field_simp [hne1, hne2]
  · have hlim := p.profile_limits.2.abs.comp (tendsto_id.atTop_div_const hscale)
    have hconst := hlim.const_mul (k ^ (5 / 4 : ℝ))
    refine hconst.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrx : radius (r • axis 0) = r := by simp [radius_smul, radius_axis_zero, abs_of_pos hr]
    change k ^ (5 / 4 : ℝ) * |(r / scale) ^ (1 / 4 : ℝ) * p.profile.V (r / scale)| =
      r ^ (1 / 4 : ℝ) * radius (p.velocity T (t, r • axis 0))
    have hV : radius (p.velocity T (t, r • axis 0)) =
        (T - t) ^ (-(1 / 5 : ℝ)) * (k * |p.profile.V (r / scale)|) := by
      have hvec : p.velocity T (t, r • axis 0) =
          ((T - t) ^ (b 0 - 1) * (k * p.profile.V (r / scale)) / r) • (r • axis 0) := by
        funext i
        simp [MatchedInput.velocity, coreVelocity, scalarAnsatz, rescaleProfile,
          similarityCoordinate, hrx, k, scale, div_eq_mul_inv, mul_assoc, Real.rpow_neg hτ.le]
      rw [hvec, radius_smul, hrx, abs_div, abs_of_pos hr, div_mul_cancel₀ _ hr.ne',
        abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ _), abs_mul, abs_of_pos hk, hb]
      norm_num
    rw [hV, abs_mul, abs_of_nonneg (Real.rpow_nonneg (div_nonneg hr.le hscale.le) _),
      Real.div_rpow hr.le hscale.le, Real.mul_rpow hk.le (Real.rpow_nonneg hτ.le _),
      ← Real.rpow_mul hτ.le, hb]
    have hτpow : (T - t) ^ ((4 / 5 : ℝ) * (1 / 4 : ℝ)) = ((T - t) ^ (-(1 / 5 : ℝ)))⁻¹ := by
      rw [show (4 / 5 : ℝ) * (1 / 4 : ℝ) = -(-(1 / 5 : ℝ)) by norm_num, Real.rpow_neg hτ.le]
    have hkpow : k ^ (5 / 4 : ℝ) = k * k ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_one_add' hk.le (by norm_num : (1 : ℝ) + 1 / 4 ≠ 0)]
      norm_num
    rw [hτpow, hkpow]
    have hne1 : (T - t) ^ (-(1 / 5 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
    have hne2 : k ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
    field_simp [hne1, hne2]

theorem MatchedInput.asymptotics (p : MatchedInput ν) {t T : ℝ} (ht : t < T) :
    ∃ Cρ > 0, ∃ Cu > 0,
      Tendsto (fun r : ℝ => r ^ (3 / 4 : ℝ) * p.density T (t, r • axis 0)) atTop (𝓝 Cρ) ∧
      Tendsto (fun r : ℝ => r ^ (1 / 4 : ℝ) * radius (p.velocity T (t, r • axis 0))) atTop (𝓝 Cu) := by
  obtain ⟨Cρ, hρ, Cu, hu, hlim⟩ := p.uniform_asymptotics
  exact ⟨Cρ, hρ, Cu, hu, hlim ht⟩

theorem MatchedInput.stress_near_center (p : MatchedInput ν) {T t : ℝ} (ht : t < T) :
    ∃ r₀ > 0, ∀ x : Point, 0 < radius x → radius x < r₀ →
      constantStressDivergence (p.velocity T) (t, x) ≠ 0 := by
  obtain ⟨η, hη, hcenter⟩ := p.viscosity_near_center
  let k := radiusScale 0
  have hk : 0 < k := radiusScale_pos 0
  have hτ : 0 < T - t := sub_pos.mpr ht
  have hτb : 0 < (T - t) ^ b 0 := Real.rpow_pos_of_pos hτ _
  refine ⟨η * k * (T - t) ^ b 0, mul_pos (mul_pos hη hk) hτb, fun x hr hrη => ?_⟩
  let r := radius x
  let ξ := similarityCoordinate T 0 t r
  let ℛ := p.physicalR
  let 𝒱 := p.physicalV
  let ρ := scalarAnsatz T 0 (-a 0) ℛ
  let v := scalarAnsatz T 0 (b 0 - 1) 𝒱
  have hξ : 0 < ξ := similarityCoordinate_pos ht hr
  have hz : 0 < ξ / k := div_pos hξ hk
  have hzη : ξ / k < η := by
    apply (div_lt_iff₀ hk).mpr
    dsimp [ξ, similarityCoordinate, r]
    rw [Real.rpow_neg hτ.le, ← div_eq_mul_inv, div_lt_iff₀ hτb]
    exact hrη
  have hR' : DifferentiableAt ℝ p.profile.R (ξ / k) :=
    (p.profile.R_smooth.contDiffAt (isOpen_Ioi.mem_nhds hz)).differentiableAt (by simp)
  have hV' : ∀ᶠ z in 𝓝 (ξ / k), DifferentiableAt ℝ p.profile.V z :=
    (eventually_gt_nhds hz).mono fun _ hz' =>
      (p.profile.V_smooth.contDiffAt (isOpen_Ioi.mem_nhds hz')).differentiableAt (by simp)
  have hV'' : DifferentiableAt ℝ (deriv p.profile.V) (ξ / k) :=
    ((p.profile.V_smooth.contDiffAt (isOpen_Ioi.mem_nhds hz)).derivWithin
      (m := 1) (by simp)).differentiableAt (by simp)
  have hPhysR : DifferentiableAt ℝ ℛ ξ := (rescaleProfile_hasDerivAt hR').differentiableAt
  have hPhysPos : 0 < ℛ ξ := mul_pos (densityScale_pos 0) (p.profile.R_pos _ hz.le)
  have hPhysV : ∀ᶠ q in 𝓝 ξ, DifferentiableAt ℝ 𝒱 q := by
    have hc : Continuous (fun q : ℝ => q / k) := continuous_id.div_const k
    exact (hc.continuousAt.tendsto.eventually hV').mono fun _ hq =>
      (rescaleProfile_hasDerivAt hq).differentiableAt
  have hPhysV' : DifferentiableAt ℝ (deriv 𝒱) ξ :=
    (rescaleProfile_hasDerivAt (c := k / k) hV'').differentiableAt.congr_of_eventuallyEq
      (rescaleProfile_deriv_eventually_eq (c := k) hV')
  have hρr : DifferentiableAt ℝ (ρ t) r := (scalarAnsatz_radius_derivative hPhysR).differentiableAt
  have hv : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ (v t) s := by
    have hc : Continuous (similarityCoordinate T 0 t) := continuous_id.mul continuous_const
    exact (hc.continuousAt.tendsto.eventually hPhysV).mono fun _ hs =>
      (scalarAnsatz_radius_derivative hs).differentiableAt
  have hvv : DifferentiableAt ℝ (deriv (v t)) r :=
    (scalarAnsatz_radius_derivative (κ := b 0 - 1 - b 0) hPhysV').differentiableAt.congr_of_eventuallyEq
      (deriv_scalarAnsatz_radius_eventually_eq ht hPhysV)
  have hvisc : profileViscosity 0 (ρ t) (v t) r ≠ 0 := by
    change profileViscosity 0 (scalarAnsatz T 0 (-a 0) ℛ t) (scalarAnsatz T 0 (b 0 - 1) 𝒱 t) r ≠ 0
    rw [similarity_viscous_term zero_mem_parameterInterval ht hr hPhysR hPhysPos hPhysV hPhysV']
    change _ * profileViscosity 0 (rescaleProfile (densityScale 0) k p.profile.R)
      (rescaleProfile k k p.profile.V) ξ ≠ 0
    rw [profileViscosity_rescaleProfile (densityScale_pos 0) hk hξ hR'
      (p.profile.R_pos _ hz.le) hV' hV'']
    exact mul_ne_zero (Real.rpow_pos_of_pos hτ _).ne' <|
      mul_ne_zero (div_pos (Real.rpow_pos_of_pos (densityScale_pos 0) _) hk).ne'
        (hcenter _ ⟨hz, hzη⟩).ne
  have hρpos : 0 < ρ t r := mul_pos (Real.rpow_pos_of_pos hτ _) hPhysPos
  have hx : ∃ i : Fin 3, x i ≠ 0 := by
    by_contra! h
    have hx0 : x = 0 := funext h
    simp [hx0, radius_zero] at hr
  obtain ⟨i, hi⟩ := hx
  have hdiv := divergence_stress_radial_speed (θ := 0) (t := t) (ρ := ρ) (v := v)
    hr hρr hρpos hv hvv i
  simp only [stress_zero] at hdiv
  change constantStressDivergence (p.velocity T) (t, x) i =
    ρ t r * profileViscosity 0 (ρ t) (v t) r / r * x i at hdiv
  intro hnz
  have hzero := congrFun hnz i
  rw [hdiv] at hzero
  exact (mul_ne_zero (div_ne_zero (mul_ne_zero hρpos.ne' hvisc) hr.ne') hi) hzero

/-- Extensions with positive limiting density, as needed for annular localization. -/
theorem MatchedInput.positive_smooth_extension (p : MatchedInput ν) (T : ℝ) :
    ∃ ρ : ScalarField, ∃ u : VectorField,
      ContDiffOn ℝ ∞ ρ (Icc 0 T ×ˢ {x : Point | x ≠ 0}) ∧
      ContDiffOn ℝ ∞ u (Icc 0 T ×ˢ {x : Point | x ≠ 0}) ∧
      (∀ z : SpaceTime, z.1 < T → ρ z = p.density T z ∧ u z = p.velocity T z) ∧
      (∀ x : Point, x ≠ 0 → 0 < ρ (T, x)) := by
  let k := radiusScale 0
  let q := -(b 0)⁻¹
  let L := p.profile.L
  have hk : 0 < k := radiusScale_pos 0
  have hb : 0 < b 0 := by rw [b_zero]; norm_num
  have hq : q < 0 := neg_lt_zero.mpr (inv_pos.mpr hb)
  have hL : 0 < L ^ q := Real.rpow_pos_of_pos p.profile.L_pos _
  obtain ⟨φ, hφ, hφeq⟩ := exists_contDiff_extension_Icc_via_openai hL p.profile.φ_smooth
  obtain ⟨ψ, hψ, hψeq⟩ := exists_contDiff_extension_Icc_via_openai hL p.profile.ψ_smooth
  let r (z : SpaceTime) := radius z.2
  let s (z : SpaceTime) := coreTailCoordinate T 0 z.1 (r z)
  let tailρ : ScalarField := fun z => densityScale 0 * (r z / k) ^ (-beta 0) * φ (s z)
  let tailu : VectorField := fun z => (k * (r z / k) ^ (-sigma 0) * ψ (s z) / r z) • z.2
  let ρExt : ScalarField := fun z => if z.1 < T then p.density T z else tailρ z
  let uExt : VectorField := fun z => if z.1 < T then p.velocity T z else tailu z
  have hsmooth (z : SpaceTime) (hr : 0 < r z) :
      ContDiffAt ℝ ∞ (fun w => r w / k) z ∧ ContDiffAt ℝ ∞ (r : SpaceTime → ℝ) z ∧
        ContDiffAt ℝ ∞ s z := by
    have hrDiff := (contDiffAt_radius hr).comp z contDiff_snd.contDiffAt
    have hrk := hrDiff.div_const k
    exact ⟨hrk, hrDiff, (hrk.rpow_const_of_ne (p := q) (div_pos hr hk).ne').mul
      (contDiffAt_const.sub contDiff_fst.contDiffAt)⟩
  have htailDiff (z : SpaceTime) (hr : 0 < r z) :
      ContDiffAt ℝ ∞ tailρ z ∧ ContDiffAt ℝ ∞ tailu z := by
    obtain ⟨hrk, hrDiff, hsDiff⟩ := hsmooth z hr
    have hpos := (div_pos hr hk).ne'
    have hρ := (contDiffAt_const (c := densityScale 0)).mul
      (hrk.rpow_const_of_ne (p := -beta 0) hpos)
    have hu := (contDiffAt_const (c := k)).mul (hrk.rpow_const_of_ne (p := -sigma 0) hpos)
    exact ⟨hρ.mul (hφ.contDiffAt.comp z hsDiff),
      ((hu.mul (hψ.contDiffAt.comp z hsDiff)).div hrDiff hr.ne').smul contDiff_snd.contDiffAt⟩
  have htailEq (z : SpaceTime) (hr : 0 < r z) (ht : z.1 < T) (hs : s z < L ^ q) :
      tailρ z = p.density T z ∧ tailu z = p.velocity T z := by
    let ξ := similarityCoordinate T 0 z.1 (r z) / k
    have hξ : 0 < ξ := div_pos (similarityCoordinate_pos ht hr) hk
    have hscoord : ξ ^ q = s z := coreTailCoordinate_eq zero_mem_parameterInterval ht hr
    have hξL : L < ξ :=
      (Real.rpow_lt_rpow_iff_of_neg hξ p.profile.L_pos hq).mp (hscoord ▸ hs : ξ ^ q < L ^ q)
    have hi : ξ ^ q ∈ Icc 0 (L ^ q) :=
      ⟨Real.rpow_nonneg hξ.le _, (hscoord ▸ hs : ξ ^ q < L ^ q).le⟩
    have heR : p.profile.R ξ = ξ ^ (-beta 0) * φ (ξ ^ q) := by
      rw [hφeq hi, p.profile.R_tail ξ hξL]
    have heV : p.profile.V ξ = ξ ^ (-sigma 0) * ψ (ξ ^ q) := by
      rw [hψeq hi, p.profile.V_tail ξ hξL]
    refine ⟨(coreDensity_tail_value zero_mem_parameterInterval ht hr heR).symm, ?_⟩
    funext i
    exact (coreVelocity_tail_value zero_mem_parameterInterval ht hr heV i).symm
  have hExt (z : SpaceTime) (ht : z.1 ≤ T) (hx : z.2 ≠ 0) :
      ContDiffAt ℝ ∞ ρExt z ∧ ContDiffAt ℝ ∞ uExt z := by
    rcases lt_or_eq_of_le ht with ht' | ht'
    · obtain ⟨hρ, hu⟩ := p.smooth_before T
      have hset : Iio T ×ˢ (univ : Set Point) ∈ 𝓝 z :=
        (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨ht', mem_univ _⟩
      have heq : ∀ᶠ w in 𝓝 z, ρExt w = p.density T w ∧ uExt w = p.velocity T w := by
        filter_upwards [hset] with w hw
        have hw' : w.1 < T := hw.1
        simp [ρExt, uExt, hw']
      exact ⟨(hρ.contDiffAt hset).congr_of_eventuallyEq (heq.mono fun _ h => h.1),
        (hu.contDiffAt hset).congr_of_eventuallyEq (heq.mono fun _ h => h.2)⟩
    · have hr : 0 < r z := (norm_pos_iff.mpr hx).trans_le (norm_le_radius z.2)
      have hs : s z < L ^ q := by simpa [s, coreTailCoordinate, ht'] using hL
      obtain ⟨_, hrDiff, hsDiff⟩ := hsmooth z hr
      obtain ⟨hρ, hu⟩ := htailDiff z hr
      have heq : ∀ᶠ w in 𝓝 z, ρExt w = tailρ w ∧ uExt w = tailu w := by
        filter_upwards [hrDiff.continuousAt.eventually (eventually_gt_nhds hr),
          hsDiff.continuousAt.eventually (eventually_lt_nhds hs)] with w hw hs'
        by_cases ht'' : w.1 < T
        · obtain ⟨heρ, heu⟩ := htailEq w hw ht'' hs'
          simp [ρExt, uExt, ht'', heρ, heu]
        · simp [ρExt, uExt, ht'']
      exact ⟨hρ.congr_of_eventuallyEq (heq.mono fun _ h => h.1),
        hu.congr_of_eventuallyEq (heq.mono fun _ h => h.2)⟩
  refine ⟨ρExt, uExt, fun z hz => (hExt z hz.1.2 hz.2).1.contDiffWithinAt,
    fun z hz => (hExt z hz.1.2 hz.2).2.contDiffWithinAt, ?_, ?_⟩
  · intro z hz
    simp [ρExt, uExt, hz]
  · intro x hx
    have hr : 0 < radius x := (norm_pos_iff.mpr hx).trans_le (norm_le_radius x)
    have hφ₀ : 0 < φ 0 := by
      rw [hφeq (show (0 : ℝ) ∈ Icc 0 (L ^ q) from ⟨le_rfl, hL.le⟩)]
      exact p.profile.φ_pos
    simpa [ρExt, tailρ, s, r, coreTailCoordinate] using
      mul_pos (mul_pos (densityScale_pos 0) (Real.rpow_pos_of_pos (div_pos hr hk) (-beta 0))) hφ₀

/-- Common extensions on the entire punctured closed time strip. -/
theorem MatchedInput.smooth_extension_away_origin (p : MatchedInput ν) (T : ℝ) :
    ∃ ρ : ScalarField, ∃ u : VectorField,
      ContDiffOn ℝ ∞ ρ (Icc 0 T ×ˢ {x : Point | x ≠ 0}) ∧
      ContDiffOn ℝ ∞ u (Icc 0 T ×ˢ {x : Point | x ≠ 0}) ∧
      ∀ t ∈ Ico 0 T, ∀ x : Point, x ≠ 0 →
        ρ (t, x) = p.density T (t, x) ∧ u (t, x) = p.velocity T (t, x) := by
  obtain ⟨ρ, u, hρ, hu, heq, _⟩ := p.positive_smooth_extension T
  exact ⟨ρ, u, hρ, hu, fun t ht x _ => heq (t, x) ht.2⟩

/-- Conclusions of Theorem 1 of the constant-viscosity preprint. -/
structure GlobalImplosion (T : ℝ) where
  ρ : ScalarField
  u : VectorField
  R : ℝ → ℝ
  V : ℝ → ℝ
  ε : ℝ
  epsilon_range : ε ∈ epsilonInterval
  R_zero : R 0 = 1
  V_zero : V 0 = 0
  smooth_density : ContDiffOn ℝ ∞ ρ (timeStrip T)
  smooth_velocity : ContDiffOn ℝ ∞ u (timeStrip T)
  positive_density : ∀ z ∈ timeStrip T, 0 < ρ z
  radial_density : scalarRadial T ρ
  radial_velocity : vectorRadial T u
  mass : solvesMass T ρ u
  momentum : solvesConstantMomentum T ρ u (fun _ => 0)
  similarity : ∀ t ∈ Ico 0 T, ∀ x : Point, 0 < radius x →
    let τ := T - t
    let R₀ := ε ^ (-(3 / 5) : ℝ)
    let k := R₀ ^ (1 / 3 : ℝ)
    let ξ := radius x / (k * τ ^ (4 / 5 : ℝ))
    ρ (t, x) = R₀ * τ ^ (-(3 / 5) : ℝ) * R ξ ∧
      u (t, x) = (k * τ ^ (-(1 / 5) : ℝ) * V ξ / radius x) • x
  center_velocity : ∀ t ∈ Ico 0 T, u (t, 0) = 0
  center_density : ∀ t ∈ Ico 0 T,
    ρ (t, 0) = ε ^ (-(3 / 5) : ℝ) * (T - t) ^ (-(3 / 5) : ℝ)
  center_gradient : ∀ t ∈ Ico 0 T, ∀ i j : Fin 3,
    spaceDeriv j (fun z => u z i) (t, 0) = -(1 / (5 * (T - t))) * axis j i
  nonzero_stress : ∀ t ∈ Ico 0 T, ∃ r₀ > 0, ∀ x : Point, 0 < radius x → radius x < r₀ →
    constantStressDivergence u (t, x) ≠ 0
  speed : ∃ C_star > 0, ∀ r_star > 0, ∀ᶠ t in 𝓝[<] T,
    IsLUB {y | ∃ x : Point, radius x < r_star ∧ y = radius (u (t, x))}
      (C_star * (T - t) ^ (-(1 / 5) : ℝ))
  smooth_extension : ∃ ρExt : ScalarField, ∃ uExt : VectorField,
    ContDiffOn ℝ ∞ ρExt (Icc 0 T ×ˢ {x : Point | x ≠ 0}) ∧
    ContDiffOn ℝ ∞ uExt (Icc 0 T ×ˢ {x : Point | x ≠ 0}) ∧
    ∀ t ∈ Ico 0 T, ∀ x : Point, x ≠ 0 → ρExt (t, x) = ρ (t, x) ∧ uExt (t, x) = u (t, x)
  far_field : ∃ Cρ > 0, ∃ Cu > 0, ∀ t ∈ Ico 0 T,
    Tendsto (fun r : ℝ => r ^ (3 / 4 : ℝ) * ρ (t, r • axis 0)) atTop (𝓝 Cρ) ∧
    Tendsto (fun r : ℝ => r ^ (1 / 4 : ℝ) * radius (u (t, r • axis 0))) atTop (𝓝 Cu)
  local_energy : uniformlyLocallyFiniteEnergy T ρ u

def theorem1Statement : Prop := ∀ T > 0, Nonempty (GlobalImplosion T)

/-- The unforced solution constructed from the matched profile. -/
theorem MatchedInput.exists_global_implosion (p : MatchedInput ν) {T : ℝ} (hT : 0 < T) :
    ∃ G : GlobalImplosion T, G.ρ = p.density T ∧ G.u = p.velocity T := by
  obtain ⟨hρ, hu⟩ := p.smooth_before T
  have hsubset : timeStrip T ⊆ Iio T ×ˢ (univ : Set Point) := fun _ hz => ⟨hz.1.2, hz.2⟩
  refine ⟨{
    ρ := p.density T
    u := p.velocity T
    R := p.profile.R
    V := p.profile.V
    ε := epsilon
    epsilon_range := p.normalized_viscosity
    R_zero := p.center_density
    V_zero := by simpa using p.profile.V_odd 0 ⟨le_rfl, p.profile.η_pos⟩
    smooth_density := hρ.mono hsubset
    smooth_velocity := hu.mono hsubset
    positive_density := fun z hz => p.density_positive hz.1.2 z.2
    radial_density := (p.radial T).1
    radial_velocity := (p.radial T).2
    mass := (p.unforced_equations T).1
    momentum := (p.unforced_equations T).2
    similarity := ?_
    center_velocity := fun t _ => p.center_velocity T t
    center_density := fun t _ => p.center_density_law T t
    center_gradient := fun _ ht => p.center_gradient_law ht
    nonzero_stress := fun _ ht => p.stress_near_center ht.2
    speed := p.sup_velocity_rate hT
    smooth_extension := p.smooth_extension_away_origin T
    far_field := ?_
    local_energy := p.local_energy T
  }, rfl, rfl⟩
  · intro t ht x _
    have hsim := p.similarity T (radius x + 1) (t, x) ⟨ht, mem_univ _⟩ (by linarith)
    have hk : radiusScale 0 = (epsilon ^ (-(3 / 5) : ℝ)) ^ (1 / 3 : ℝ) := by
      rw [radiusScale_zero, densityScale_zero]
    have hb : b 0 - 1 = -(1 / 5 : ℝ) := by rw [b_zero]; norm_num
    dsimp only [MatchedInput.physicalR, MatchedInput.physicalV, rescaleProfile] at hsim
    rw [hb, a_zero, b_zero] at hsim
    simp only [Real.rpow_eq_pow, div_div, ← mul_assoc] at hsim
    rw [mul_comm ((T - t) ^ (4 / 5 : ℝ)) (radiusScale 0),
      mul_comm ((T - t) ^ (-(3 / 5) : ℝ)) (densityScale 0),
      mul_comm ((T - t) ^ (-(1 / 5) : ℝ)) (radiusScale 0), hk, densityScale_zero] at hsim
    exact hsim
  · obtain ⟨Cρ, hCρ, Cu, hCu, hlim⟩ := p.uniform_asymptotics
    exact ⟨Cρ, hCρ, Cu, hCu, fun _ ht => hlim ht.2⟩

/-- The matched profile from Proposition 4 gives Theorem 1. -/
theorem theorem1_of_matched_input (p : MatchedInput ν) : theorem1Statement := by
  intro T hT
  obtain ⟨G, _, _⟩ := p.exists_global_implosion hT
  exact ⟨G⟩

/-- The two regular shooting branches give a profile shared by the unforced
solution and the annular localization. -/
theorem matched_input_of_matching_branches {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hηc : η ≤ c)
    (he : epsilon ∈ epsilonInterval)
    (left : RegularProfileOn 0 (Ioc 0 c)) (right : RegularProfileOn 0 (Ici c))
    (hmatch : profileState left.R left.V c = profileState right.R right.V c)
    {R₀ V₀ φ ψ : ℝ → ℝ} (hR₀ : ContDiffAt ℝ ∞ R₀ 0) (hV₀ : ContDiffAt ℝ ∞ V₀ 0)
    (hRzero : left.R 0 = 1)
    (hRparity : ∀ r ∈ Ico (0 : ℝ) η, left.R r = R₀ (r ^ 2))
    (hVparity : ∀ r ∈ Ico (0 : ℝ) η, left.V r = r * V₀ (r ^ 2))
    (hRcont : ContinuousOn left.R (Icc 0 c)) (hVcont : ContinuousOn left.V (Icc 0 c))
    (hφ : ContDiffOn ℝ ∞ φ (Icc 0 (c ^ (-(b 0)⁻¹))))
    (hψ : ContDiffOn ℝ ∞ ψ (Icc 0 (c ^ (-(b 0)⁻¹))))
    (hφpos : 0 < φ 0) (hψneg : ψ 0 < 0)
    (hRtail : ∀ r > c, right.R r = r ^ (-beta 0) * φ (r ^ (-(b 0)⁻¹)))
    (hVtail : ∀ r > c, right.V r = r ^ (-sigma 0) * ψ (r ^ (-(b 0)⁻¹))) :
    Nonempty (MatchedInput ν) := by
  have hRpos : 0 < left.R 0 := hRzero ▸ zero_lt_one
  obtain ⟨p, hpR, hpψ⟩ := exists_matchedProfile_of_regular_branches zero_mem_parameterInterval
    hc hη hηc left right hmatch hR₀ hV₀ hRpos hRparity hVparity hRcont hVcont hφ hψ hφpos
    hψneg.ne hRtail hVtail
  exact ⟨⟨p, he, hpR.trans hRzero, hpψ.symm ▸ hψneg⟩⟩

end

end ConstantViscosity
