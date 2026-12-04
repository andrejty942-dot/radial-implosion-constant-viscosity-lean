module

public import RadialImplosion.FluxLocalization
public import RadialImplosion.LocalizedImplosion
public import RadialImplosion.PreprintConsequences
import RadialImplosion.GeneralLocalization
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace RadialImplosion

variable [ProfileNormalization]

noncomputable section

private theorem core_scalar_contDiffAt {T θ c p : ℝ} {H : ℝ → ℝ} {z : ℝ × ℝ}
    (hH : ContDiffOn ℝ ∞ H (Ioi 0)) (ht : z.1 < T) (hr : 0 < z.2) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ =>
      scalarAnsatz T θ p (rescaleProfile c (radiusScale θ) H) y.1 y.2) z := by
  have hτ : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => T - y.1) z :=
    contDiffAt_const.sub contDiff_fst.contDiffAt
  have hne := (sub_pos.mpr ht).ne'
  have hξ : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ =>
      similarityCoordinate T θ y.1 y.2 / radiusScale θ) z :=
    (contDiff_snd.contDiffAt.mul (hτ.rpow_const_of_ne hne)).div_const _
  have hz := div_pos (similarityCoordinate_pos (θ := θ) ht hr) (radiusScale_pos θ)
  exact (hτ.rpow_const_of_ne hne).mul ((contDiffAt_const (c := c)).mul
    ((hH _ hz).contDiffAt (isOpen_Ioi.mem_nhds hz) |>.comp z hξ))

private theorem tail_scalar_smooth {T θ : ℝ} {φ ψ : ℝ → ℝ} {z : ℝ × ℝ}
    (hr : 0 < z.2) (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => coreTailCoordinate T θ y.1 y.2) z ∧
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => tailDensity T θ φ y.1 y.2) z ∧
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => physicalTailSpeed T θ ψ y.1 y.2) z := by
  have hc := (div_pos hr (radiusScale_pos θ)).ne'
  have hq : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => y.2 / radiusScale θ) z :=
    contDiff_snd.contDiffAt.div_const _
  have hs : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => coreTailCoordinate T θ y.1 y.2) z :=
    (hq.rpow_const_of_ne hc).mul (contDiffAt_const.sub contDiff_fst.contDiffAt)
  exact ⟨hs, ((contDiffAt_const (c := densityScale θ)).mul (hq.rpow_const_of_ne hc)).mul
    (hφ.contDiffAt.comp z hs), ((contDiffAt_const (c := radiusScale θ)).mul
      (hq.rpow_const_of_ne hc)).mul (hψ.contDiffAt.comp z hs)⟩

private theorem core_scalar_eq_tail {T θ cutoffRadius t r : ℝ} {R V φ ψ : ℝ → ℝ}
    (hθ : θ ∈ parameterInterval) (hc : 0 < cutoffRadius)
    (hR : ∀ z > cutoffRadius, R z = z ^ (-beta θ) * φ (z ^ (-(b θ)⁻¹)))
    (hV : ∀ z > cutoffRadius, V z = z ^ (-sigma θ) * ψ (z ^ (-(b θ)⁻¹)))
    (ht : t < T) (hr : 0 < r) (hs : coreTailCoordinate T θ t r < cutoffRadius ^ (-(b θ)⁻¹)) :
    scalarAnsatz T θ (-a θ) (rescaleProfile (densityScale θ) (radiusScale θ) R) t r =
      tailDensity T θ φ t r ∧
    scalarAnsatz T θ (b θ - 1) (rescaleProfile (radiusScale θ) (radiusScale θ) V) t r =
      physicalTailSpeed T θ ψ t r := by
  let x : Point := r • axis 0
  have hx : radius x = r := by
    dsimp only [x]
    rw [radius_smul, radius_axis_zero, mul_one, abs_of_pos hr]
  have hx0 : x 0 = r := by simp [x, axis]
  have hrx : 0 < radius x := hx.symm ▸ hr
  let ξ := similarityCoordinate T θ t (radius x) / radiusScale θ
  have hξ : 0 < ξ := div_pos (similarityCoordinate_pos ht hrx) (radiusScale_pos θ)
  have hp : -(b θ)⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr (by linarith [(scale_bounds hθ).2.2.1]))
  have hs' : ξ ^ (-(b θ)⁻¹) < cutoffRadius ^ (-(b θ)⁻¹) := by
    rw [show ξ ^ (-(b θ)⁻¹) = _ from coreTailCoordinate_eq hθ ht hrx, hx]
    exact hs
  have hξc := (Real.rpow_lt_rpow_iff_of_neg hξ hc hp).mp hs'
  have h1 := coreDensity_tail_value hθ ht hrx (hR ξ hξc)
  have h2 := coreVelocity_tail_value hθ ht hrx (hV ξ hξc) 0
  unfold coreDensity at h1
  unfold coreVelocity at h2
  simp only [hx] at h1
  simp only [hx, hx0, div_mul_cancel₀ _ hr.ne'] at h2
  exact ⟨h1, h2⟩

private theorem tail_density_pos_at_collapse {T θ r : ℝ} {φ : ℝ → ℝ}
    (hr : 0 < r) (hφ : 0 < φ 0) : 0 < tailDensity T θ φ T r := by
  simp only [tailDensity, coreTailCoordinate, sub_self, mul_zero]
  exact mul_pos (mul_pos (densityScale_pos θ)
    (Real.rpow_pos_of_pos (div_pos hr (radiusScale_pos θ)) _)) hφ

private def extendCore (T : ℝ) (f g : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  if t < T then f t r else g t r

private theorem extendCore_smooth {T θ h : ℝ} {f g : ℝ → ℝ → ℝ} {z : ℝ × ℝ}
    (hr : 0 < z.2)
    (hf : ∀ w : ℝ × ℝ, w.1 < T → 0 < w.2 → ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => f y.1 y.2) w)
    (hg : ∀ w : ℝ × ℝ, 0 < w.2 → ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => g y.1 y.2) w)
    (hs : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => coreTailCoordinate T θ y.1 y.2) z)
    (heq : ∀ t r, t < T → 0 < r → coreTailCoordinate T θ t r < h → f t r = g t r)
    (hz : z.1 < T ∨ coreTailCoordinate T θ z.1 z.2 < h) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => extendCore T f g y.1 y.2) z := by
  rcases hz with ht | hs'
  · apply (hf z ht hr).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually (eventually_lt_nhds ht)] with y hy
    simp [extendCore, hy]
  · apply (hg z hr).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (eventually_gt_nhds hr),
      hs.continuousAt.eventually (eventually_lt_nhds hs')] with y hyr hy
    unfold extendCore
    split_ifs with ht
    · exact heq _ _ ht hyr hy
    · rfl

/-- The radii and spatial support used in the proof of Theorem 1.
The structure records the conservative radii, while the fields satisfy
the sharper bounds of the enclosed-mass construction. -/
structure Implosion.ProfileLocalization {θ ρInfinity : ℝ} (S : Implosion θ ρInfinity) : Prop where
  inner_radius : S.rInner = 1 / 2
  outer_radius : S.rOuter = 3
  core : similarityOn S.T θ 1 S.ρ S.u S.R S.V
  exterior : ∀ z ∈ timeStrip S.T, 2 < radius z.2 → S.ρ z = ρInfinity ∧ S.u z = 0
  force : S.ForceSupportedIn 1 2
  closed_core : ∀ z ∈ timeStrip S.T, radius z.2 ≤ 1 →
    S.ρ z = scalarAnsatz S.T θ (-a θ) S.R z.1 (radius z.2) ∧
      S.u z = (scalarAnsatz S.T θ (b θ - 1) S.V z.1 (radius z.2) / radius z.2) • z.2
  closed_exterior : ∀ z ∈ timeStrip S.T, 2 ≤ radius z.2 → S.ρ z = ρInfinity ∧ S.u z = 0

/-- Assemble the physical solution once the exact smooth viscous profile
and its smooth compactified tail are available. The density correction
holds the excess mass constant, and its enclosed mass supplies the radial velocity. -/
theorem exists_implosion_of_smooth_profile_with_localization {θ ρInf η L : ℝ} {R V R₀ V₀ φ ψ : ℝ → ℝ}
    (hθ : θ ∈ parameterInterval) (hInf : 0 < ρInf) (hη : 0 < η) (hL : 0 < L)
    (hR : ContDiffOn ℝ ∞ R (Ioi 0)) (hV : ContDiffOn ℝ ∞ V (Ioi 0))
    (hR₀ : ContDiffAt ℝ ∞ R₀ 0) (hV₀ : ContDiffAt ℝ ∞ V₀ 0)
    (hReven : ∀ r ∈ Ico (0 : ℝ) η, R r = R₀ (r ^ 2))
    (hVodd : ∀ r ∈ Ico (0 : ℝ) η, V r = r * V₀ (r ^ 2))
    (hpos : ∀ r ≥ 0, 0 < R r)
    (hm : ∀ r > 0, normalizedMassResidual θ R V r = 0)
    (hp : ∀ r > 0, normalizedMomentumResidual θ R V r = 0)
    (hRc : ContinuousOn R (Icc 0 L)) (hVc : ContinuousOn V (Icc 0 L))
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hφ0 : 0 < φ 0)
    (hRt : ∀ r > L, R r = r ^ (-beta θ) * φ (r ^ (-(b θ)⁻¹)))
    (hVt : ∀ r > L, V r = r ^ (-sigma θ) * ψ (r ^ (-(b θ)⁻¹)))
    (hvis : ∃ r > 0, profileViscosity θ
      (rescaleProfile (densityScale θ) (radiusScale θ) R)
      (rescaleProfile (radiusScale θ) (radiusScale θ) V) r ≠ 0) :
    ∃ S : Implosion θ ρInf,
      S.R = rescaleProfile (densityScale θ) (radiusScale θ) R ∧
      S.V = rescaleProfile (radiusScale θ) (radiusScale θ) V ∧
      S.ProfileLocalization ∧
      ∃ DT : ℝ, ∀ t ∈ Ico 0 S.T, S.excessMass t = DT := by
  let h := L ^ (-(b θ)⁻¹)
  let Rphys := rescaleProfile (densityScale θ) (radiusScale θ) R
  let Vphys := rescaleProfile (radiusScale θ) (radiusScale θ) V
  let cρ := scalarAnsatz 0 θ (-a θ) Rphys
  let cv := scalarAnsatz 0 θ (b θ - 1) Vphys
  let line (z : ℝ × ℝ) : SpaceTime := (z.1, z.2 • axis 0)
  let Dcore (t r : ℝ) := coreDensity 0 θ R (line (t, r))
  let Vcore (t r : ℝ) := coreVelocity 0 θ V (line (t, r)) 0
  let Eρ := extendCore 0 Dcore (tailDensity 0 θ φ)
  let Ev := extendCore 0 Vcore (physicalTailSpeed 0 θ ψ)
  have hline : ContDiff ℝ ∞ line := by unfold line; fun_prop
  have hlineR (t : ℝ) (r : ℝ) : radius (line (t, r)).2 = |r| := by
    simp [line, radius_smul, radius_axis_zero]
  have hD (t : ℝ) (r : ℝ) (hr : 0 ≤ r) : Dcore t r = cρ t r := by
    change scalarAnsatz 0 θ (-a θ) Rphys t (radius (line (t,r)).2) = _
    rw [hlineR, abs_of_nonneg hr]
  have hVline (t : ℝ) (r : ℝ) (hr : 0 < r) : Vcore t r = cv t r := by
    change scalarAnsatz 0 θ (b θ - 1) Vphys t (radius (line (t,r)).2) /
      radius (line (t,r)).2 * (line (t,r)).2 0 = _
    rw [hlineR, abs_of_pos hr, show (line (t,r)).2 0 = r by simp [line, axis],
      div_mul_cancel₀ _ hr.ne']
  obtain ⟨hρcore, hucore⟩ := core_smooth_of_center (T := 0) (θ := θ)
    hη hR hV hR₀ hV₀ hReven hVodd
  have hold (z : ℝ × ℝ) (ht : z.1 < 0) :
      ContDiffAt ℝ ∞ (Function.uncurry Dcore) z ∧
      ContDiffAt ℝ ∞ (Function.uncurry Vcore) z := by
    have hz : line z ∈ Iio (0 : ℝ) ×ˢ (univ : Set Point) := ⟨ht, mem_univ _⟩
    have hn := (isOpen_Iio.prod (isOpen_univ (X := Point))).mem_nhds hz
    exact ⟨((hρcore (line z) hz).contDiffAt hn).comp z hline.contDiffAt,
      (((contDiffOn_pi.mp hucore 0) (line z) hz).contDiffAt hn).comp z hline.contDiffAt⟩
  have hCoreSmooth (z : ℝ × ℝ) (hz : z.1 < 0 ∨ 0 < z.2) :
      ContDiffAt ℝ ∞ (Function.uncurry Eρ) z ∧
      ContDiffAt ℝ ∞ (Function.uncurry Ev) z := by
    by_cases ht : z.1 < 0
    · have he := continuous_fst.continuousAt.eventually (eventually_lt_nhds ht)
      exact ⟨(hold z ht).1.congr_of_eventuallyEq (he.mono fun w hw => by
        change Eρ w.1 w.2 = Dcore w.1 w.2
        simp [Eρ, extendCore, hw]),
        (hold z ht).2.congr_of_eventuallyEq (he.mono fun w hw => by
          change Ev w.1 w.2 = Vcore w.1 w.2
          simp [Ev, extendCore, hw])⟩
    · have hzpos : 0 ≤ z.1 := le_of_not_gt ht
      have hr : 0 < z.2 := hz.resolve_left ht
      have hsK : coreTailCoordinate 0 θ z.1 z.2 < h :=
        (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (div_nonneg hr.le (radiusScale_pos θ).le) _)
          (sub_nonpos.mpr hzpos)).trans_lt (Real.rpow_pos_of_pos hL _)
      have ht (t r : ℝ) (ht : t < 0) (hr : 0 < r) (hs : coreTailCoordinate 0 θ t r < h) :=
        core_scalar_eq_tail hθ hL hRt hVt ht hr hs
      have he (t r : ℝ) (ht' : t < 0) (hr' : 0 < r) (hs : coreTailCoordinate 0 θ t r < h) :
          Dcore t r = tailDensity 0 θ φ t r ∧ Vcore t r = physicalTailSpeed 0 θ ψ t r :=
        ⟨(hD t r hr'.le).trans (ht t r ht' hr' hs).1,
          (hVline t r hr').trans (ht t r ht' hr' hs).2⟩
      have hs := tail_scalar_smooth (T := 0) (θ := θ) hr hφ hψ
      exact ⟨extendCore_smooth hr (fun _ ht _ => (hold _ ht).1)
          (fun _ hr => (tail_scalar_smooth hr hφ hψ).2.1) hs.1
          (fun t r ht hr hs => (he t r ht hr hs).1) (Or.inr hsK),
        extendCore_smooth hr (fun _ ht _ => (hold _ ht).2)
          (fun _ hr => (tail_scalar_smooth hr hφ hψ).2.2) hs.1
          (fun t r ht hr hs => (he t r ht hr hs).2) (Or.inr hsK)⟩
  have hBeforeρ {t r : ℝ} (ht : t < 0) (hr : 0 ≤ r) : Eρ t r = cρ t r := by
    simpa [Eρ, extendCore, ht] using hD t r hr
  have hBeforev {t r : ℝ} (ht : t < 0) (hr : 0 < r) : Ev t r = cv t r := by
    simpa [Ev, extendCore, ht] using hVline t r hr
  have hMassCore (t : ℝ) (ht : t < 0) (r : ℝ) (hr : 0 < r) :
      HasDerivAt (fun s => shellArea s * (Eρ t s * Ev t s))
        (-(shellArea r * deriv (fun u => Eρ u r) t)) r := by
    have hξ := similarityCoordinate_pos (θ := θ) ht hr
    have hq := div_pos hξ (radiusScale_pos θ)
    have hdR := ((hR.differentiableOn (by simp) _ hq).differentiableAt (isOpen_Ioi.mem_nhds hq))
    have hdV := ((hV.differentiableOn (by simp) _ hq).differentiableAt (isOpen_Ioi.mem_nhds hq))
    have hmr : radialMassResidual cρ cv t r = 0 := by
      change radialMassResidual (scalarAnsatz 0 θ (-a θ) Rphys)
        (scalarAnsatz 0 θ (b θ - 1) Vphys) t r = 0
      rw [radialMassResidual_similarity ht hr (rescaleProfile_hasDerivAt hdR).differentiableAt
        (rescaleProfile_hasDerivAt hdV).differentiableAt,
        massResidual_rescaleProfile (radiusScale_pos θ) hξ hdR hdV, hm _ hq, mul_zero, mul_zero]
    have hrρ := (core_scalar_contDiffAt (z := (t,r)) (θ := θ) (c := densityScale θ)
      (p := -a θ) hR ht hr).comp r (contDiffAt_const.prodMk contDiffAt_id)
    have hrv := (core_scalar_contDiffAt (z := (t,r)) (θ := θ) (c := radiusScale θ)
      (p := b θ - 1) hV ht hr).comp r (contDiffAt_const.prodMk contDiffAt_id)
    have hd : DifferentiableAt ℝ (fun s => s ^ 2 * (cρ t s * cv t s)) r :=
      (differentiableAt_id.pow _).mul ((hrρ.differentiableAt (by simp)).mul (hrv.differentiableAt (by simp)))
    have hzero := weighted_mass_of_radial_residual hr
      (hrρ.differentiableAt (by simp)) (hrv.differentiableAt (by simp)) hmr
    have hh := hd.hasDerivAt.const_mul (4 * Real.pi)
    have hde : HasDerivAt (fun s => shellArea s * (cρ t s * cv t s))
        (-(shellArea r * deriv (fun u => cρ u r) t)) r := by
      convert hh using 1 <;> unfold shellArea
      · funext s; ring
      · linear_combination -(4 * Real.pi) * hzero
    have htEq : (fun u => Eρ u r) =ᶠ[𝓝 t] (fun u => cρ u r) :=
      (eventually_lt_nhds ht).mono fun _ hu => hBeforeρ hu hr.le
    rw [htEq.deriv_eq]
    exact hde.congr_of_eventuallyEq ((eventually_gt_nhds hr).mono fun s hs => by
      change shellArea s * (Eρ t s * Ev t s) = shellArea s * (cρ t s * cv t s)
      rw [hBeforeρ ht hs.le, hBeforev ht hs])
  have hposBefore (t r : ℝ) (ht : t < 0) (hr : 0 ≤ r) : 0 < Eρ t r := by
    rw [hBeforeρ ht hr]
    exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht) _) (mul_pos (densityScale_pos θ)
      (hpos _ (div_nonneg (mul_nonneg hr (Real.rpow_nonneg (sub_nonneg.mpr ht.le) _))
        (radiusScale_pos θ).le)))
  obtain ⟨δ, hδ, χ, ηb, D₀, v₀, U₀, DT, hχ, hηb, _, _, hinner, _, _, hnorm, hU₀,
      hD₀, hv₀, hpre₀, hend₀, hpos₀, _, hformula, _, hmass₀⟩ :=
    exists_enclosed_mass_localization (T := 0) (δ₀ := 1) (r₀ := 1 / 2) (rInner := 1)
      (rShell := 3 / 2) (rOuter := 2) (ρCore := Eρ) (vCore := Ev)
      (by norm_num) hInf (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun z hz => ((hCoreSmooth z (hz.elim (fun h => Or.inl h.1.2) (fun h => Or.inr h.2))).1).contDiffWithinAt)
      (fun z hz => ((hCoreSmooth z (hz.elim (fun h => Or.inl h.1.2) (fun h => Or.inr h.2))).2).contDiffWithinAt)
      (fun t ht r hr => by
        rcases lt_or_eq_of_le ht.2 with hh | hh
        · exact hposBefore t r hh hr.le
        · subst t
          simpa [Eρ, extendCore] using tail_density_pos_at_collapse (T := 0) (θ := θ) hr hφ0)
      (fun t ht => hposBefore t 0 ht.2 le_rfl)
      (fun t ht => hMassCore t ht.2)
  let T := δ / 2
  have hT : 0 < T := half_pos hδ
  let P := Ioo (T - δ) T
  have hPast (t : ℝ) (ht : t ∈ P) : t - T ∈ Ioo (0 - δ) 0 :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hStrip {t : ℝ} (ht : t ∈ Ico 0 T) : t ∈ P :=
    ⟨by dsimp [T]; linarith [ht.1], ht.2⟩
  let D (t r : ℝ) := D₀ (t - T) r
  let v (t r : ℝ) := v₀ (t - T) r
  let mapRadial (z : SpaceTime) := (z.1 - T, radius z.2)
  let U := mapRadial ⁻¹' U₀
  let ρ : ScalarField := fun z => D z.1 (radius z.2)
  let u : VectorField := fun z i => v z.1 (radius z.2) / radius z.2 * z.2 i
  have hU : IsOpen U := hU₀.preimage
    ((continuous_fst.sub continuous_const).prodMk (continuous_radius.comp continuous_snd))
  have hUpre : timeStrip T ⊆ U := fun z hz =>
    hpre₀ (z.1 - T) (hPast _ (hStrip hz.1)) (radius z.2) (radius_nonneg _)
  have hUend (x : Point) (hx : x ≠ 0) : (T,x) ∈ U := by
    change (T - T, radius x) ∈ U₀
    rw [sub_self]
    exact hend₀ _ ((norm_pos_iff.mpr hx).trans_le (norm_le_radius x))
  have hCorePoint (y : SpaceTime) (hy : y.1 ∈ P) (hy' : radius y.2 ≤ 1) :
      ρ y = coreDensity T θ R y ∧ u y = coreVelocity T θ V y := by
    constructor
    · have hh := hPast y.1 hy
      have hex := hformula _ hh (radius y.2)
      have hi := hinner (radius y.2) hy'
      have hEq : D₀ (y.1 - T) (radius y.2) = Eρ (y.1 - T) (radius y.2) := by
        rw [hi.1, hi.2, one_mul, mul_zero, add_zero] at hex
        linarith only [hex]
      change D₀ (y.1 - T) (radius y.2) = _
      rw [hEq, hBeforeρ hh.2 (radius_nonneg _)]
      have hτ : 0 - (y.1 - T) = T - y.1 := by ring
      simp only [cρ, coreDensity, scalarAnsatz, similarityCoordinate, hτ, Rphys]
    · funext i
      change v y.1 (radius y.2) / radius y.2 * y.2 i =
        scalarAnsatz T θ (b θ - 1) Vphys y.1 (radius y.2) / radius y.2 * y.2 i
      by_cases hh : 0 < radius y.2
      · have ht' := hPast y.1 hy
        rw [show v y.1 (radius y.2) = Ev (y.1 - T) (radius y.2) from
          ((hmass₀ _ ht' _ hh).2.2.1 hy').2, hBeforev ht'.2 hh]
        simp [cv, scalarAnsatz, similarityCoordinate, neg_sub]
      · rw [le_antisymm (le_of_not_gt hh) (radius_nonneg _), div_zero, div_zero]
  have hCoreEq (z : SpaceTime) (ht : z.1 ∈ P) (hr : radius z.2 < 1) :
      ρ =ᶠ[𝓝 z] coreDensity T θ R ∧ u =ᶠ[𝓝 z] coreVelocity T θ V := by
    have he := continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)
    have he' := (continuous_radius.comp continuous_snd).continuousAt.eventually (eventually_lt_nhds hr)
    exact ⟨(he.and he').mono fun y hy => (hCorePoint y hy.1 hy.2.le).1,
      (he.and he').mono fun y hy => (hCorePoint y hy.1 hy.2.le).2⟩
  have hout (t r : ℝ) (ht : t ∈ P) (hr : 2 < r) : D t r = ρInf ∧ v t r = 0 :=
    (hmass₀ _ (hPast t ht) _ (by linarith)).2.2.2 hr.le
  obtain ⟨hρc, huc⟩ := core_smooth_of_center (T := T) (θ := θ) hη hR hV hR₀ hV₀ hReven hVodd
  have hRadSmooth (z : SpaceTime) (hr : 0 < radius z.2) : ContDiffAt ℝ ∞ mapRadial z :=
    (contDiff_fst.contDiffAt.sub contDiffAt_const).prodMk
      ((contDiffAt_radius hr).comp z contDiff_snd.contDiffAt)
  let U' := U ∩ ({z : SpaceTime | 0 < radius z.2} ∪ (P ×ˢ univ))
  have hU' : IsOpen U' := hU.inter
    ((isOpen_lt continuous_const (continuous_radius.comp continuous_snd)).union (isOpen_Ioo.prod isOpen_univ))
  have hU'pre : timeStrip T ⊆ U' := fun z hz => ⟨hUpre hz, Or.inr ⟨hStrip hz.1, mem_univ _⟩⟩
  have hU'end (x : Point) (hx : x ≠ 0) : (T,x) ∈ U' :=
    ⟨hUend x hx, Or.inl ((norm_pos_iff.mpr hx).trans_le (norm_le_radius x))⟩
  have hρU : ContDiffOn ℝ ∞ ρ U' := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hr : 0 < radius z.2
    · exact ((hD₀ (mapRadial z) hz.1).contDiffAt (hU₀.mem_nhds hz.1)).comp z (hRadSmooth z hr)
    · have ht := (hz.2.resolve_left hr).1
      have hz' : z ∈ Iio T ×ˢ (univ : Set Point) := ⟨ht.2, mem_univ _⟩
      exact ((hρc z hz').contDiffAt ((isOpen_Iio.prod isOpen_univ).mem_nhds hz')).congr_of_eventuallyEq
        (hCoreEq z ht (by linarith [le_of_not_gt hr])).1
  have huU : ContDiffOn ℝ ∞ u U' := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hr : 0 < radius z.2
    · have hv := ((hv₀ (mapRadial z) hz.1).contDiffAt (hU₀.mem_nhds hz.1)).comp z (hRadSmooth z hr)
      have hrad := (contDiffAt_radius hr).comp z contDiff_snd.contDiffAt
      exact contDiffAt_pi.mpr fun i => (hv.div hrad hr.ne').mul
        ((ContinuousLinearMap.proj i : Point →L[ℝ] ℝ).contDiff.contDiffAt.comp z contDiff_snd.contDiffAt)
    · have ht := (hz.2.resolve_left hr).1
      have hz' : z ∈ Iio T ×ˢ (univ : Set Point) := ⟨ht.2, mem_univ _⟩
      exact ((huc z hz').contDiffAt ((isOpen_Iio.prod isOpen_univ).mem_nhds hz')).congr_of_eventuallyEq
        (hCoreEq z ht (by linarith [le_of_not_gt hr])).2
  have hscalar (t r : ℝ) (ht : t ∈ P) (hr : 0 ≤ r) :
      ContDiffAt ℝ ∞ (Function.uncurry D) (t,r) ∧ ContDiffAt ℝ ∞ (Function.uncurry v) (t,r) := by
    have hmem := hpre₀ (t - T) (hPast _ ht) r hr
    have hc : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (z.1 - T, z.2)) (t,r) := by fun_prop
    have hD' := ((hD₀ (t - T, r) hmem).contDiffAt (hU₀.mem_nhds hmem)).comp (t,r) hc
    have hv' := ((hv₀ (t - T, r) hmem).contDiffAt (hU₀.mem_nhds hmem)).comp (t,r) hc
    exact ⟨hD', hv'⟩
  obtain ⟨hMc, hPc⟩ := core_solves_from_profile hθ hR hV hpos hm hp hρc huc
  have hmass : solvesMass T ρ u := by
    rintro ⟨t, x⟩ hz
    let r := radius x
    have ht := hStrip hz.1
    by_cases hr : 0 < r
    · have hrad := hscalar t r ht hr.le
      have hslice : ContDiffAt ℝ ∞ (fun s => D t s * v t s) r :=
        (hrad.1.mul hrad.2).comp r (contDiffAt_const.prodMk contDiffAt_id)
      apply cartesian_mass_of_weighted_mass hr (hslice.differentiableAt (by simp))
      have hb := (hmass₀ _ (hPast t ht) _ hr).2.1
      have hd : DifferentiableAt ℝ (fun s => s ^ 2 * (D t s * v t s)) r :=
        (differentiableAt_id.pow 2).mul (hslice.differentiableAt (by simp))
      have hf := (hd.hasDerivAt.const_mul (4 * Real.pi)).deriv
      have hf' : (fun s => shellArea s * D₀ (t - T) s * v₀ (t - T) s) =
          (fun s => 4 * Real.pi * (s ^ 2 * (D t s * v t s))) := by
        funext s
        simp only [D, v, shellArea]
        ring
      rw [hf', hf] at hb
      have htime : deriv (fun s => D s r) t = deriv (fun s => D₀ s r) (t - T) :=
        deriv_comp_sub_const (fun s => D₀ s r) T t
      change r ^ 2 * deriv (fun s => D s r) t +
        deriv (fun s => s ^ 2 * (D t s * v t s)) r = 0
      rw [htime]
      unfold shellArea at hb
      have hb' : (4 * Real.pi) * (r ^ 2 * deriv (fun s => D₀ s r) (t - T) +
          deriv (fun s => s ^ 2 * (D t s * v t s)) r) = 0 := by linear_combination hb
      exact (mul_eq_zero.mp hb').resolve_left (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    · obtain ⟨heρ, heu⟩ := hCoreEq (t,x) ht (by linarith [le_of_not_gt hr])
      have he (j : Fin 3) : (fun z => ρ z * u z j) =ᶠ[𝓝 (t, x)]
          (fun z => coreDensity T θ R z * coreVelocity T θ V z j) := by
        filter_upwards [heρ, heu] with y hyr hyu
        rw [hyr, hyu]
      simp only [timeDeriv_congr heρ, spaceDeriv_congr _ (he _)]
      exact hMc (t, x) hz
  have hzero (z : SpaceTime) (hz : z ∈ timeStrip T)
      (hr : radius z.2 < 1 ∨ 2 < radius z.2) : momentumForce θ ρ u z = 0 := by
    rcases hr with hi | ho
    · obtain ⟨heρ, heu⟩ := hCoreEq z (hStrip hz.1) hi
      rw [momentumForce_congr heρ heu]
      funext i
      have hcs := solvesMomentum_momentumForce (T := T) (θ := θ)
        (ρ := coreDensity T θ R) (u := coreVelocity T θ V)
        (fun y hy => coreDensity_pos hy.1.2 hpos) z hz i
      have hc := hPc z hz i
      simp only [Pi.zero_apply, mul_zero, add_zero] at hc
      have hh : coreDensity T θ R z * momentumForce θ (coreDensity T θ R) (coreVelocity T θ V) z i = 0 :=
        by linarith only [hc, hcs]
      exact (mul_eq_zero.mp hh).resolve_left (coreDensity_pos hz.1.2 hpos).ne'
    · have hnear : ∀ᶠ y : SpaceTime in 𝓝 z, y.1 ∈ P ∧ 2 < radius y.2 :=
        (continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds (hStrip hz.1))).and
          ((continuous_radius.comp continuous_snd).continuousAt.eventually (eventually_gt_nhds ho))
      have heρ : ρ =ᶠ[𝓝 z] fun _ => ρInf := hnear.mono fun y hy => (hout _ _ hy.1 hy.2).1
      have heu : u =ᶠ[𝓝 z] fun _ => 0 := hnear.mono fun y hy => by
        funext i
        change v y.1 (radius y.2) / radius y.2 * y.2 i = 0
        rw [(hout _ _ hy.1 hy.2).2, zero_div, zero_mul]
      exact (momentumForce_congr heρ heu).trans (momentumForce_const θ ρInf z)
  have hrforce : vectorRadial T (momentumForce θ ρ u) := by
    refine ⟨fun t r => radialMomentumResidual θ D v t r / r, ?_⟩
    rintro ⟨t, x⟩ hz
    let r := radius x
    by_cases hr : 0 < r
    · have ht := hStrip hz.1
      have hslice (s : ℝ) (hs : 0 < s) :
          ContDiffAt ℝ ∞ (D t) s ∧ ContDiffAt ℝ ∞ (v t) s := by
        obtain ⟨hd, hv⟩ := hscalar t s ht hs.le
        have hcomp : ContDiffAt ℝ ∞ (fun y : ℝ => (t, y)) s := contDiffAt_const.prodMk contDiffAt_id
        exact ⟨hd.comp s hcomp, hv.comp s hcomp⟩
      have hv : ContDiffOn ℝ ∞ (v t) (Ioi 0) :=
        fun s hs => ((hslice s hs).2).contDiffWithinAt
      have hv' : ContDiffOn ℝ ∞ (deriv (v t)) (Ioi 0) := hv.deriv_of_isOpen isOpen_Ioi (by simp)
      have hsecond := (hv' r hr).contDiffAt (isOpen_Ioi.mem_nhds hr)
      have hp' : 0 < D t r := hpos₀ _ (hpre₀ _ (hPast _ ht) _ hr.le)
      have htime := (hscalar t r ht hr.le).2.comp t (contDiffAt_id.prodMk contDiffAt_const)
      funext i
      exact momentumForce_radial_speed hr ((hslice r hr).1.differentiableAt (by simp)) hp'
        ((eventually_gt_nhds hr).mono fun s hs => (hslice s hs).2.differentiableAt (by simp))
        (hsecond.differentiableAt (by simp)) (htime.differentiableAt (by simp)) i
    · have hx : x = 0 := norm_eq_zero.mp (le_antisymm
        ((norm_le_radius x).trans (le_of_not_gt hr)) (norm_nonneg _))
      rw [hzero (t, x) hz (Or.inl ((le_of_not_gt hr).trans_lt zero_lt_one))]
      simp only [hx, smul_zero]
  have hshape : similarityOn T θ 1 ρ u Rphys Vphys := by
    intro z hz hr
    obtain ⟨heρ, heu⟩ := hCoreEq z (hStrip hz.1) hr
    rw [heρ.self_of_nhds, heu.self_of_nhds]
    have ht := sub_pos.mpr hz.1.2
    have heξ : similarityCoordinate T θ z.1 (radius z.2) = radius z.2 / (T - z.1) ^ (b θ) := by
      rw [similarityCoordinate, Real.rpow_neg ht.le, div_eq_mul_inv]
    constructor
    · simp only [coreDensity, scalarAnsatz, heξ, Rphys, Real.rpow_eq_pow]
    · funext i
      simp only [coreVelocity, scalarAnsatz, heξ, Vphys, Real.rpow_eq_pow, Pi.smul_apply, smul_eq_mul]
  obtain ⟨A, hA, B, hB, hpower⟩ := exists_core_power_bounds hθ hL hRc hVc
    hφ.continuous.continuousOn hψ.continuous.continuousOn hRt hVt (T := T)
  let K : Set Point := {x | 1 ≤ radius x ∧ radius x ≤ 3}
  have hK : IsCompact K := (isCompact_closedBall (0 : Point) 3).of_isClosed_subset
    ((isClosed_le continuous_const continuous_radius).inter (isClosed_le continuous_radius continuous_const))
    (fun x hx => Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using (norm_le_radius x).trans hx.2))
  have hKU : Icc (0 : ℝ) T ×ˢ K ⊆ U' := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    by_cases he : t = T
    · subst t
      apply hU'end x
      intro hn
      have h := hx.1
      rw [hn, radius_zero] at h
      norm_num at h
    · exact hU'pre ⟨⟨ht.1, lt_of_le_of_ne ht.2 he⟩, mem_univ _⟩
  have hbox : IsCompact (Icc (0 : ℝ) T ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨C, hC⟩ := hbox.exists_bound_of_continuousOn (hρU.continuousOn.mono hKU)
  obtain ⟨E, hE⟩ := hbox.exists_bound_of_continuousOn ((continuous_radius.comp_continuousOn
    huU.continuousOn).mono hKU)
  let A' := max A (max C 0 / (3 : ℝ) ^ (-beta θ))
  let B' := max B (max E 0 / (3 : ℝ) ^ (-sigma θ))
  have hscaleBound {q s p : ℝ} (hp : 0 < p) (hs : 0 < s) (h3 : s ≤ 3) :
      q ≤ (max q 0 / (3 : ℝ) ^ (-p)) * s ^ (-p) := by
    have he := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (-p)
    have hpow := (Real.rpow_le_rpow_iff_of_neg (by norm_num : (0 : ℝ) < 3) hs (neg_lt_zero.mpr hp)).mpr h3
    calc
      q ≤ max q 0 := le_max_left _ _
      _ = (max q 0 / (3 : ℝ) ^ (-p)) * (3 : ℝ) ^ (-p) := (div_mul_cancel₀ _ he.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (div_nonneg (le_max_right _ _) he.le)
  have hβ : 0 < beta θ := div_pos (scale_bounds hθ).1 (by linarith [(scale_bounds hθ).2.2.1])
  have hσ : 0 < sigma θ := div_pos (sub_pos.mpr (scale_bounds hθ).2.2.2)
    (by linarith [(scale_bounds hθ).2.2.1])
  have hExterior (z : SpaceTime) (hz : z ∈ timeStrip T) (hr : 2 ≤ radius z.2) :
      ρ z = ρInf ∧ u z = 0 := by
    obtain ⟨hd, hv⟩ := (hmass₀ _ (hPast _ (hStrip hz.1)) _
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hr)).2.2.2 hr
    refine ⟨hd, ?_⟩
    funext i
    change v z.1 (radius z.2) / radius z.2 * z.2 i = 0
    dsimp [v]
    rw [hv, zero_div, zero_mul]
  suffices hw : ∃ S : Implosion θ ρInf, S.T = T ∧ S.ρ = ρ ∧
      S.R = Rphys ∧ S.V = Vphys ∧ S.rOuter = 3 ∧ S.rInner = 1 / 2 ∧
      S.u = u ∧ S.ForceSupportedIn 1 2 by
    obtain ⟨S, hST, hSρ, hSR, hSV, hSout, hSin, hSu, hSforce⟩ := hw
    have hloc : S.ProfileLocalization := by
      refine ⟨hSin, hSout, ?_, ?_, hSforce, ?_, ?_⟩
      · rw [hST, hSρ, hSu, hSR, hSV]
        exact hshape
      · rw [hST, hSρ, hSu]
        exact fun z hz hr => hExterior z hz hr.le
      · rw [hST, hSρ, hSu, hSR, hSV]
        exact fun z hz hr => hCorePoint z (hStrip hz.1) hr
      · rw [hST, hSρ, hSu]
        exact hExterior
    refine ⟨S, hSR, hSV, hloc, DT, ?_⟩
    intro t ht
    rw [hST] at ht
    have hpre := hPast t (hStrip ht)
    have hradius (r : ℝ) (hr : r ∈ Set.uIcc (0 : ℝ) 3) : radius (r • axis 0) = r := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)] at hr
      simp [radius_smul, radius_axis_zero, abs_of_nonneg hr.1]
    have hSlice : ContinuousOn (D₀ (t - T)) (Icc 0 3) := by
      have hc : Continuous (fun r : ℝ => (t - T, r)) := continuous_const.prodMk continuous_id
      exact hD₀.continuousOn.comp hc.continuousOn (fun r hr => hpre₀ _ hpre r hr.1)
    have hEρ : ContinuousOn (Eρ (t - T)) (Icc 0 2) := by
      intro r _
      exact ((hCoreSmooth (t - T, r) (Or.inl hpre.2)).1.comp r
        (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt
    have hm := excess_mass_of_localization (ρ := D₀) (ρCore := Eρ) (χ := χ) (η := ηb)
      (t := t - T) (rEnd := 3) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) / 2 ≤ 2) (by norm_num : (2 : ℝ) ≤ 3)
      hηb.continuous (fun r hr => (hinner r (hr.trans (by norm_num))).2) hnorm
      (hχ.continuous.continuousOn.mul (hEρ.sub continuousOn_const)) hSlice
      (fun r hr => ((hmass₀ _ hpre r (lt_of_lt_of_le (by norm_num) hr)).2.2.2 hr).1)
      (hformula _ hpre)
    unfold Implosion.excessMass
    rw [hSρ, hSout]
    unfold enclosedMass at hm ⊢
    rw [← hm]
    apply intervalIntegral.integral_congr
    intro r hr
    simp only [ρ, D, hradius r hr]
  refine exists_implosion_with_localized_fields_and_support (Cρ := A') (Cu := B')
    hθ hInf hT (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 : ℝ)/2 < 1) (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 3)
    hU' hU'pre hU'end hρU huU (fun z hz => hpos₀ (mapRadial z) hz.1) ⟨D, fun _ _ => rfl⟩
    ⟨fun t r => v t r / r, fun _ _ => rfl⟩ hmass
    (fun z hz hr => hExterior z hz ((by norm_num : (2 : ℝ) ≤ 3).trans hr))
    hzero hrforce (fun z hz hr => hshape z hz (hr.trans (by norm_num))) hvis
    (hA.trans (le_max_left A _)) (hB.trans (le_max_left B _)) ?_
  · intro t ht x hx h3
    have hr := (norm_pos_iff.mpr hx).trans_le (norm_le_radius x)
    by_cases h1 : radius x < 1
    · obtain ⟨heρ, heu⟩ := hCoreEq (t, x) (hStrip ht) h1
      obtain ⟨hd, hv⟩ := hpower t ht.2 x hr
      rw [heρ.self_of_nhds, heu.self_of_nhds]
      exact ⟨hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _)),
        hv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _))⟩
    · have hz : (t, x) ∈ Icc (0 : ℝ) T ×ˢ K := ⟨⟨ht.1, ht.2.le⟩, ⟨le_of_not_gt h1, h3.le⟩⟩
      have hd : ρ (t, x) ≤ C :=
        (le_abs_self (ρ (t, x))).trans (by simpa [Real.norm_eq_abs] using hC (t, x) hz)
      have hv : radius (u (t, x)) ≤ E :=
        (le_abs_self (radius (u (t, x)))).trans (by simpa [Real.norm_eq_abs] using hE (t, x) hz)
      exact ⟨hd.trans ((hscaleBound hβ hr h3.le).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr.le _))),
        hv.trans ((hscaleBound hσ hr h3.le).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr.le _)))⟩

theorem exists_implosion_of_smooth_profile_with_mass {θ ρInf η L : ℝ} {R V R₀ V₀ φ ψ : ℝ → ℝ}
    (hθ : θ ∈ parameterInterval) (hInf : 0 < ρInf) (hη : 0 < η) (hL : 0 < L)
    (hR : ContDiffOn ℝ ∞ R (Ioi 0)) (hV : ContDiffOn ℝ ∞ V (Ioi 0))
    (hR₀ : ContDiffAt ℝ ∞ R₀ 0) (hV₀ : ContDiffAt ℝ ∞ V₀ 0)
    (hReven : ∀ r ∈ Ico (0 : ℝ) η, R r = R₀ (r ^ 2))
    (hVodd : ∀ r ∈ Ico (0 : ℝ) η, V r = r * V₀ (r ^ 2))
    (hpos : ∀ r ≥ 0, 0 < R r)
    (hm : ∀ r > 0, normalizedMassResidual θ R V r = 0)
    (hp : ∀ r > 0, normalizedMomentumResidual θ R V r = 0)
    (hRc : ContinuousOn R (Icc 0 L)) (hVc : ContinuousOn V (Icc 0 L))
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hφ0 : 0 < φ 0)
    (hRt : ∀ r > L, R r = r ^ (-beta θ) * φ (r ^ (-(b θ)⁻¹)))
    (hVt : ∀ r > L, V r = r ^ (-sigma θ) * ψ (r ^ (-(b θ)⁻¹)))
    (hvis : ∃ r > 0, profileViscosity θ
      (rescaleProfile (densityScale θ) (radiusScale θ) R)
      (rescaleProfile (radiusScale θ) (radiusScale θ) V) r ≠ 0) :
    ∃ S : Implosion θ ρInf,
      S.R = rescaleProfile (densityScale θ) (radiusScale θ) R ∧
      S.V = rescaleProfile (radiusScale θ) (radiusScale θ) V ∧
      ∃ DT : ℝ, ∀ t ∈ Ico 0 S.T, S.excessMass t = DT := by
  obtain ⟨S, hSR, hSV, _, hmass⟩ := exists_implosion_of_smooth_profile_with_localization
    hθ hInf hη hL hR hV hR₀ hV₀ hReven hVodd hpos hm hp hRc hVc hφ hψ hφ0 hRt hVt hvis
  exact ⟨S, hSR, hSV, hmass⟩

theorem exists_implosion_of_smooth_profile {θ ρInf η L : ℝ} {R V R₀ V₀ φ ψ : ℝ → ℝ}
    (hθ : θ ∈ parameterInterval) (hInf : 0 < ρInf) (hη : 0 < η) (hL : 0 < L)
    (hR : ContDiffOn ℝ ∞ R (Ioi 0)) (hV : ContDiffOn ℝ ∞ V (Ioi 0))
    (hR₀ : ContDiffAt ℝ ∞ R₀ 0) (hV₀ : ContDiffAt ℝ ∞ V₀ 0)
    (hReven : ∀ r ∈ Ico (0 : ℝ) η, R r = R₀ (r ^ 2))
    (hVodd : ∀ r ∈ Ico (0 : ℝ) η, V r = r * V₀ (r ^ 2))
    (hpos : ∀ r ≥ 0, 0 < R r)
    (hm : ∀ r > 0, normalizedMassResidual θ R V r = 0)
    (hp : ∀ r > 0, normalizedMomentumResidual θ R V r = 0)
    (hRc : ContinuousOn R (Icc 0 L)) (hVc : ContinuousOn V (Icc 0 L))
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hφ0 : 0 < φ 0)
    (hRt : ∀ r > L, R r = r ^ (-beta θ) * φ (r ^ (-(b θ)⁻¹)))
    (hVt : ∀ r > L, V r = r ^ (-sigma θ) * ψ (r ^ (-(b θ)⁻¹)))
    (hvis : ∃ r > 0, profileViscosity θ
      (rescaleProfile (densityScale θ) (radiusScale θ) R)
      (rescaleProfile (radiusScale θ) (radiusScale θ) V) r ≠ 0) :
    Nonempty (Implosion θ ρInf) := by
  obtain ⟨S, _⟩ := exists_implosion_of_smooth_profile_with_mass hθ hInf hη hL hR hV
    hR₀ hV₀ hReven hVodd hpos hm hp hRc hVc hφ hψ hφ0 hRt hVt hvis
  exact ⟨S⟩

end

end RadialImplosion
