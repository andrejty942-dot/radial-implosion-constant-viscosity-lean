module

public import RadialImplosion.AnnularMassBump
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ContDiff Interval Topology

namespace RadialImplosion

noncomputable section

universe u

private theorem intervalIntegrable_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hf : ContinuousOn f (uIcc a b)) :
    IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr ((hf.integrableOn_compact isCompact_uIcc).mono_set uIoc_subset_uIcc)

theorem parametricIntegral_hasFDerivAt
    {X E : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X × ℝ → E} {V : Set (X × ℝ)} {U : Set X} {a b : ℝ} {x : X}
    (hV : IsOpen V) (hU : IsOpen U) (hprod : U ×ˢ uIcc a b ⊆ V) (hx : x ∈ U)
    (hF : ContDiffOn ℝ 1 F V) :
    HasFDerivAt (fun y => ∫ s in a..b, F (y, s))
      (∫ s in a..b, (fderiv ℝ F (x, s)).comp (ContinuousLinearMap.inl ℝ X ℝ)) x := by
  let D : X × ℝ → X →L[ℝ] E := fun z =>
    (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ X ℝ)
  have hD : ContinuousOn D V :=
    (ContinuousLinearMap.compL ℝ X (X × ℝ) E |>.flip (ContinuousLinearMap.inl ℝ X ℝ)).continuous.comp_continuousOn
      (hF.continuousOn_fderiv_of_isOpen hV le_rfl)
  have hslice {G : Type u} [TopologicalSpace G] {g : X × ℝ → G}
      (hg : ContinuousOn g V) {y : X} (hy : y ∈ U) :
      ContinuousOn (fun s => g (y, s)) (uIcc a b) :=
    hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => hprod ⟨hy, hs⟩)
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have hK : IsCompact (closedBall x ε ×ˢ uIcc a b) :=
    (isCompact_closedBall x ε).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hD.mono (fun _ hz => hprod ⟨hball hz.1, hz.2⟩))
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (closedBall_mem_nhds x hε) (bound := fun _ => M)
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact (intervalIntegrable_iff.mp
      (intervalIntegrable_of_continuousOn (hslice hF.continuousOn hy))).aestronglyMeasurable
  · exact intervalIntegrable_of_continuousOn (hslice hF.continuousOn hx)
  · exact (intervalIntegrable_iff.mp
      (intervalIntegrable_of_continuousOn (hslice hD hx))).aestronglyMeasurable
  · exact ae_of_all _ fun s hs y hy => hM (y, s) ⟨hy, uIoc_subset_uIcc hs⟩
  · exact continuous_const.intervalIntegrable a b
  · refine ae_of_all _ fun s hs y hy => ?_
    have hz : (y, s) ∈ V := hprod ⟨hball hy, uIoc_subset_uIcc hs⟩
    have hd := (hF.differentiableOn one_ne_zero (y, s) hz).differentiableAt (hV.mem_nhds hz)
    exact hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_left y s)

/-- Integration on a fixed compact interval preserves smooth dependence on
the parameters, with smoothness only required near the integration domain. -/
theorem contDiffOn_integral_of_joint {X E : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X × ℝ → E} {V : Set (X × ℝ)} {U : Set X} {a b : ℝ}
    (hV : IsOpen V) (hU : IsOpen U) (hprod : U ×ˢ uIcc a b ⊆ V)
    (hF : ContDiffOn ℝ ∞ F V) :
    ContDiffOn ℝ ∞ (fun x => ∫ s in a..b, F (x, s)) U := by
  rw [contDiffOn_infty] at hF ⊢
  intro n
  induction n generalizing E with
  | zero =>
    let p := projIcc (min a b) (max a b) (min_le_max (a := a) (b := b))
    have hc : Continuous (fun z : U × ℝ => F (z.1.1, p z.2)) := by
      have hc' := (hF 0).continuousOn
      apply continuousOn_univ.mp
      exact hc'.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))).continuousOn
        (fun z _ => hprod ⟨z.1.2, (p z.2).2⟩)
    have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun (x : U) s => F (x.1, p s)) hc a b
    apply contDiffOn_zero.mpr
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply hi.congr
    intro x
    exact intervalIntegral.integral_congr fun s hs => by
      change F (x.1, (projIcc (min a b) (max a b) min_le_max s : ℝ)) = F (x.1, s)
      rw [projIcc_of_mem _ hs]
  | succ n ih =>
    let D : X × ℝ → X →L[ℝ] E := fun z =>
      (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ X ℝ)
    have hDeriv (x : X) (hx : x ∈ U) :=
      parametricIntegral_hasFDerivAt hV hU hprod hx (hF 1)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (hDeriv x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hD : ∀ m : ℕ, ContDiffOn ℝ m D V := fun m =>
      (ContinuousLinearMap.compL ℝ X (X × ℝ) E |>.flip (ContinuousLinearMap.inl ℝ X ℝ)).contDiff.comp_contDiffOn
        ((hF (m + 1)).fderiv_of_isOpen hV (by simp))
    exact (ih hD).congr fun x hx => (hDeriv x hx).fderiv

private theorem contDiffOn_radial_primitive {I : Set ℝ} (hI : IsOpen I)
    {g : ℝ → ℝ → ℝ} {r₀ : ℝ} (h₀ : 0 < r₀)
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (I ×ˢ Ioi 0)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => ∫ s in r₀..z.2, g z.1 s) (I ×ˢ Ioi 0) := by
  let a (z : (ℝ × ℝ) × ℝ) := r₀ + (z.1.2 - r₀) * z.2
  let Φ (z : (ℝ × ℝ) × ℝ) := (z.1.1, a z)
  let V := Φ ⁻¹' (I ×ˢ Ioi (0 : ℝ))
  have hΦ : ContDiff ℝ ∞ Φ := by unfold Φ a; fun_prop
  have hV : IsOpen V := (hI.prod isOpen_Ioi).preimage hΦ.continuous
  have hsub : (I ×ˢ Ioi (0 : ℝ)) ×ˢ uIcc (0 : ℝ) 1 ⊆ V := by
    rintro ⟨⟨t, r⟩, s⟩ ⟨⟨ht, hr⟩, hs⟩
    rw [uIcc_of_le zero_le_one] at hs
    change s ∈ Icc (0 : ℝ) 1 at hs
    refine ⟨ht, ?_⟩
    change 0 < r₀ + (r - r₀) * s
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h, mul_zero, add_zero]; exact h₀
    · have hpos := mul_pos hr h
      have hnonneg := mul_nonneg h₀.le (sub_nonneg.mpr hs.2)
      linarith
  have hi := contDiffOn_integral_of_joint hV (hI.prod isOpen_Ioi) hsub
    (hg.comp hΦ.contDiffOn (fun _ hz => hz))
  have hr : ContDiff ℝ ∞ (fun z : ℝ × ℝ => z.2 - r₀) := contDiff_snd.sub contDiff_const
  apply (hr.contDiffOn.mul hi).congr
  intro z _
  have he := intervalIntegral.smul_integral_comp_add_mul (f := g z.1)
    (a := 0) (b := 1) (z.2 - r₀) r₀
  change (∫ s in r₀..z.2, g z.1 s) =
    (z.2 - r₀) * (∫ s in (0 : ℝ)..1, g z.1 (r₀ + (z.2 - r₀) * s))
  simpa only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] using he.symm

def enclosedMass (ρ : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  ∫ s in 0..r, shellArea s * ρ t s

private theorem hasDerivAt_integral_of_joint {g : ℝ → ℝ → ℝ} {V : Set (ℝ × ℝ)}
    {I : Set ℝ} {a b t : ℝ}
    (hV : IsOpen V) (hI : IsOpen I) (hsub : I ×ˢ uIcc a b ⊆ V) (ht : t ∈ I)
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) V) :
    HasDerivAt (fun t => ∫ s in a..b, g t s)
      (∫ s in a..b, deriv (fun t => g t s) t) t := by
  let D (s : ℝ) : ℝ →L[ℝ] ℝ :=
    (fderiv ℝ (Function.uncurry g) (t, s)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
  have hD : ContinuousOn D (uIcc a b) :=
    (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ |>.flip (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp_continuousOn
      ((hg.continuousOn_fderiv_of_isOpen hV le_rfl).comp
        (continuous_const.prodMk continuous_id).continuousOn (fun s hs => hsub ⟨ht, hs⟩))
  have hint := (parametricIntegral_hasFDerivAt hV hI hsub ht hg).hasDerivAt
  apply hint.congr_deriv
  change (∫ s in a..b, D s) 1 = _
  rw [ContinuousLinearMap.intervalIntegral_apply (intervalIntegrable_of_continuousOn hD)]
  apply intervalIntegral.integral_congr
  intro s hs
  have hz : (t, s) ∈ V := hsub ⟨ht, hs⟩
  have h := (hg.differentiableOn one_ne_zero _ hz).differentiableAt (hV.mem_nhds hz)
  exact (h.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t s)).hasDerivAt.deriv.symm

theorem enclosedMass_hasDerivAt {ρ ρt : ℝ → ℝ → ℝ} {I : Set ℝ} {t r : ℝ}
    (hI : IsOpen I) (ht : t ∈ I)
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ) (I ×ˢ univ))
    (hρt : ∀ s ∈ uIcc 0 r, HasDerivAt (fun t => ρ t s) (ρt t s) t) :
    HasDerivAt (fun u => enclosedMass ρ u r) (∫ s in 0..r, shellArea s * ρt t s) t := by
  let g (t s : ℝ) := shellArea s * ρ t s
  have hg : ContDiffOn ℝ 1 (Function.uncurry g) (I ×ˢ univ) := by
    have hArea : ContDiff ℝ 1 (fun z : ℝ × ℝ => shellArea z.2) := by unfold shellArea; fun_prop
    exact hArea.contDiffOn.mul hρ
  have h := hasDerivAt_integral_of_joint (a := 0) (b := r) (hI.prod isOpen_univ)
    hI (fun _ hz => ⟨hz.1, mem_univ _⟩) ht hg
  apply h.congr_deriv
  apply intervalIntegral.integral_congr
  intro s hs
  exact ((hρt s hs).const_mul (shellArea s)).deriv

theorem anchoredMassRate_eq_enclosedRate {ρt flux ρCoreTime : ℝ → ℝ} {r₀ r : ℝ}
    (h₀ : 0 < r₀) (hflux₀ : flux 0 = 0) (hflux : Continuous flux)
    (hρt : Continuous ρt) (hcore : Continuous ρCoreTime)
    (he : EqOn ρt ρCoreTime (Icc 0 r₀))
    (hd : ∀ s ∈ Ioo 0 r₀, HasDerivAt flux (-(shellArea s * ρCoreTime s)) s) :
    anchoredMassRate ρt r₀ (flux r₀) r = ∫ s in 0..r, shellArea s * ρt s := by
  have hArea : Continuous shellArea := by unfold shellArea; fun_prop
  have hcut : (∫ s in (0 : ℝ)..r₀, shellArea s * ρt s) = -flux r₀ := by
    rw [intervalIntegral.integral_congr (g := fun s => shellArea s * ρCoreTime s)
      (fun s hs => by rw [he (by simpa only [uIcc_of_le h₀.le] using hs)])]
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h₀.le
      hflux.neg.continuousOn (fun s hs => (hd s hs).neg.congr_deriv (neg_neg _))
      ((hArea.mul hcore).intervalIntegrable 0 r₀)
    simpa only [Pi.neg_apply, hflux₀, neg_zero, sub_zero] using H
  rw [anchoredMassRate, ← hcut]
  exact intervalIntegral.integral_add_adjacent_intervals ((hArea.mul hρt).intervalIntegrable 0 r₀)
    ((hArea.mul hρt).intervalIntegrable r₀ r)

/-- The correction remains a difference of excess masses when the core
mass only has a left limit at the collapse time. -/
theorem massCorrection_eq_mass_difference_from_left {rate D : ℝ → ℝ} {T t : ℝ}
    (ht : t < T) (hRate : IntervalIntegrable rate volume t T)
    (hD : ∀ u ∈ Ico t T, HasDerivAt D (rate u) u)
    (hlim : Tendsto D (𝓝[<] T) (𝓝 (D T))) :
    massCorrection rate T t = D T - D t := by
  unfold massCorrection
  rw [intervalIntegral.integral_symm, neg_neg]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht
    (fun u hu => hD u ⟨hu.1.le, hu.2⟩) hRate
    ((hD t ⟨le_rfl, ht⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim

theorem massDeficit_has_left_limit {rate D : ℝ → ℝ} {T δ : ℝ}
    (hδ : 0 < δ) (hRate : Continuous rate)
    (hD : ∀ t ∈ Ioo (T - δ) T, HasDerivAt D (rate t) t) :
    ∃ DT : ℝ, Tendsto D (𝓝[<] T) (𝓝 DT) ∧
      ∀ t ∈ Ioo (T - δ) T, D t + massCorrection rate T t = DT := by
  let C := massCorrection rate T
  let t₀ := T - δ / 2
  have ht₀ : t₀ ∈ Ioo (T - δ) T := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  let DT := D t₀ + C t₀
  have hsum (t : ℝ) (ht : t ∈ Ioo (T - δ) T) :
      HasDerivAt (fun s => D s + C s) 0 t := by
    simpa only [add_neg_cancel] using (hD t ht).fun_add
      (massCorrection_hasDerivAt (T := T) (t := t) hRate)
  have he : EqOn (fun t => D t + C t) (fun _ => DT) (Ioo (T - δ) T) :=
    isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo _ _).isPreconnected
      (fun t ht => (hsum t ht).differentiableAt.differentiableWithinAt)
      (differentiableOn_const DT)
      (fun t ht => by rw [(hsum t ht).deriv, deriv_const])
      ht₀ rfl
  have hC : Tendsto C (𝓝[<] T) (𝓝 0) := by
    have h := (massCorrection_hasDerivAt (T := T) (t := T) hRate).continuousAt.tendsto
    have h := h.mono_left (nhdsWithin_le_nhds (s := Iio T))
    simpa [C, massCorrection] using h
  refine ⟨DT, ?_, he⟩
  have hEq : D =ᶠ[𝓝[<] T] fun t => DT - C t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (show T - δ < T by linarith))] with t ht ht'
    exact eq_sub_of_add_eq (he ⟨ht', ht⟩)
  exact (by simpa using (tendsto_const_nhds (x := DT)).sub hC :
    Tendsto (fun t => DT - C t) (𝓝[<] T) (𝓝 DT)).congr' hEq.symm

/-- The scalar core domain includes the center before collapse and the
positive radii on both sides of the collapse time. -/
def radialCoreDomain (T δ : ℝ) : Set (ℝ × ℝ) :=
  (Ioo (T - δ) T ×ˢ univ) ∪ (Ioo (T - δ) (T + δ) ×ˢ Ioi 0)

theorem radialCoreDomain_isOpen (T δ : ℝ) : IsOpen (radialCoreDomain T δ) :=
  (isOpen_Ioo.prod isOpen_univ).union (isOpen_Ioo.prod isOpen_Ioi)

private def radialTimeDerivative (ρ : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  fderiv ℝ (Function.uncurry ρ) (t, r) (1, 0)

private theorem radialTimeDerivative_hasDerivAt {ρ : ℝ → ℝ → ℝ} {t r : ℝ}
    (h : DifferentiableAt ℝ (Function.uncurry ρ) (t, r)) :
    HasDerivAt (fun s => ρ s r) (radialTimeDerivative ρ t r) t := by
  have hd := (h.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t r)).hasDerivAt
  exact hd

private theorem radialTimeDerivative_contDiffOn {ρ : ℝ → ℝ → ℝ} {V : Set (ℝ × ℝ)}
    (hV : IsOpen V) (hρ : ContDiffOn ℝ ∞ (Function.uncurry ρ) V) :
    ContDiffOn ℝ ∞ (Function.uncurry (radialTimeDerivative ρ)) V :=
  (hρ.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const

/-- The time derivative of the uncorrected excess mass is an annular flux integral. -/
theorem uncorrectedMassDeficit_hasDerivAt {I : Set ℝ} {t r₀ rOuter ρInfinity : ℝ}
    {ρCore vCore : ℝ → ℝ → ℝ} {χ : ℝ → ℝ}
    (hI : IsOpen I) (ht : t ∈ I) (h₀ : 0 < r₀) (hr : r₀ ≤ rOuter)
    (hρ : ContDiffOn ℝ ∞ (Function.uncurry ρCore) (I ×ˢ univ))
    (hv : Continuous (vCore t)) (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : ∀ r ≤ r₀, χ r = 1) (hχR : χ rOuter = 0)
    (hMass : ∀ r > 0, HasDerivAt (fun s => shellArea s * (ρCore t s * vCore t s))
      (-(shellArea r * deriv (fun u => ρCore u r) t)) r) :
    HasDerivAt (fun u => enclosedMass (fun u s => χ s * (ρCore u s - ρInfinity)) u rOuter)
      (∫ s in r₀..rOuter, deriv χ s * (shellArea s * (ρCore t s * vCore t s))) t := by
  let Q := radialTimeDerivative ρCore
  let flux (s : ℝ) := shellArea s * (ρCore t s * vCore t s)
  have hV : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  have hs (s : ℝ) : (t, s) ∈ I ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ _⟩
  have hslice {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (I ×ˢ univ)) :
      Continuous (g t) :=
    continuousOn_univ.mp (hg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s _ => hs s))
  have hQ (s : ℝ) : HasDerivAt (fun u => ρCore u s) (Q t s) t :=
    radialTimeDerivative_hasDerivAt
      ((hρ.differentiableOn (by simp) _ (hs s)).differentiableAt (hV.mem_nhds (hs s)))
  have hQC : Continuous (Q t) := hslice (radialTimeDerivative_contDiffOn hV hρ)
  have hArea : Continuous shellArea := by unfold shellArea; fun_prop
  have hFlux : Continuous flux := hArea.mul ((hslice hρ).mul hv)
  have hMass' (s : ℝ) (hs : 0 < s) : HasDerivAt flux (-(shellArea s * Q t s)) s := by
    rw [← (hQ s).deriv]
    exact hMass s hs
  have hCut := anchoredMassRate_cutoff (hχ₀ r₀ le_rfl) hχR (hχ.differentiable (by simp))
    ((show ContDiff ℝ (∞ + 1) χ by simpa using hχ).deriv').continuous hQC hFlux (fun s hs =>
      hMass' s (h₀.trans_le ((uIcc_of_le hr ▸ hs).1)))
  have hAnchor := anchoredMassRate_eq_enclosedRate (r := rOuter) h₀
    (show flux 0 = 0 by simp [flux, shellArea]) hFlux (hχ.continuous.mul hQC) hQC
    (fun s hs => by simp [hχ₀ s hs.2]) (fun s hs => hMass' s hs.1)
  have hDensity : ContDiffOn ℝ ∞
      (Function.uncurry (fun u s => χ s * (ρCore u s - ρInfinity))) (I ×ˢ univ) :=
    (hχ.comp contDiff_snd).contDiffOn.mul (hρ.sub contDiffOn_const)
  have hD := enclosedMass_hasDerivAt (ρt := fun u s => χ s * Q u s) (r := rOuter)
    hI ht (hDensity.of_le (by simp))
    (fun s _ => ((hQ s).sub_const ρInfinity).const_mul (χ s))
  exact hD.congr_deriv (hAnchor.symm.trans hCut)

/-- Localize the core by the annular mass correction and recover the speed
from the exact time derivative of enclosed mass. The positive-radius
primitive gives smooth extensions without integrating through `(T, 0)`. -/
theorem exists_enclosed_mass_localization {T δ₀ ρInfinity r₀ rInner rShell rOuter : ℝ}
    {ρCore vCore : ℝ → ℝ → ℝ}
    (hδ₀ : 0 < δ₀) (hInf : 0 < ρInfinity) (h₀ : 0 < r₀) (hAnchor : r₀ ≤ rInner)
    (hShell : rInner < rShell) (hOuter : rShell < rOuter)
    (hρC : ContDiffOn ℝ ∞ (Function.uncurry ρCore) (radialCoreDomain T δ₀))
    (hvC : ContDiffOn ℝ ∞ (Function.uncurry vCore) (radialCoreDomain T δ₀))
    (hPos : ∀ t ∈ Ioc (T - δ₀) T, ∀ r > 0, 0 < ρCore t r)
    (hPos₀ : ∀ t ∈ Ioo (T - δ₀) T, 0 < ρCore t 0)
    (hMass : ∀ t ∈ Ioo (T - δ₀) T, ∀ r > 0, HasDerivAt
      (fun s => shellArea s * (ρCore t s * vCore t s))
      (-(shellArea r * deriv (fun t => ρCore t r) t)) r) :
    ∃ δ > 0, ∃ χ η : ℝ → ℝ, ∃ ρ v : ℝ → ℝ → ℝ, ∃ U : Set (ℝ × ℝ), ∃ DT : ℝ,
      ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ η ∧
      (∀ r, χ r ∈ Icc (0 : ℝ) 1) ∧ (∀ r, 0 ≤ η r) ∧
      (∀ r ≤ rInner, χ r = 1 ∧ η r = 0) ∧
      (∀ r ≥ rOuter, χ r = 0 ∧ η r = 0) ∧
      (∀ r, χ r * η r = 0) ∧ (∫ r in r₀..rOuter, shellArea r * η r) = 1 ∧
      IsOpen U ∧
      ContDiffOn ℝ ∞ (Function.uncurry ρ) U ∧ ContDiffOn ℝ ∞ (Function.uncurry v) U ∧
      (∀ t ∈ Ioo (T - δ) T, ∀ r ≥ 0, (t, r) ∈ U) ∧
      (∀ r > 0, (T, r) ∈ U) ∧
      (∀ z ∈ U, 0 < ρ z.1 z.2) ∧
      Tendsto (fun t => enclosedMass (fun u s => χ s * (ρCore u s - ρInfinity)) t rOuter)
        (𝓝[<] T) (𝓝 DT) ∧
      (∀ t ∈ Ioo (T - δ) T, ∀ r,
        ρ t r = ρInfinity + χ r * (ρCore t r - ρInfinity) +
          (DT - enclosedMass (fun u s => χ s * (ρCore u s - ρInfinity)) t rOuter) * η r) ∧
      (∀ t ∈ Ioo (T - δ) (T + δ), ∀ r,
        ρ t r = densityFromMassCorrection ρInfinity χ η ρCore
          (fun t => ∫ s in r₀..rOuter, deriv χ s * (shellArea s * (ρCore t s * vCore t s))) T t r) ∧
      (∀ t ∈ Ioo (T - δ) T, ∀ r > 0,
        v t r = velocityFromMass (ρ t) (fun s => deriv (fun u => enclosedMass ρ u s) t) r ∧
        shellArea r * deriv (fun u => ρ u r) t +
          deriv (fun s => shellArea s * ρ t s * v t s) r = 0 ∧
        (r ≤ rInner → ρ t r = ρCore t r ∧ v t r = vCore t r) ∧
        (rOuter ≤ r → ρ t r = ρInfinity ∧ v t r = 0)) := by
  let V := radialCoreDomain T δ₀
  let J := Ioo (T - δ₀) (T + δ₀)
  have hV : IsOpen V := radialCoreDomain_isOpen T δ₀
  obtain ⟨χ, η, hχ, hη, hχRange, hηNonneg, hinner, houter, hdisjoint, hnorm⟩ :=
    exists_enclosed_mass_cutoffs (h₀.trans_le hAnchor) hShell hOuter
  let flux (t r : ℝ) := shellArea r * (ρCore t r * vCore t r)
  let F (t r : ℝ) := deriv χ r * flux t r
  let rate (t : ℝ) := ∫ s in r₀..rOuter, F t s
  have hArea : ContDiff ℝ ∞ shellArea := by unfold shellArea; fun_prop
  have hfluxC : ContDiffOn ℝ ∞ (Function.uncurry flux) V :=
    (hArea.comp contDiff_snd).contDiffOn.mul (hρC.mul hvC)
  have hχ' : ContDiff ℝ ∞ (deriv χ) := (show ContDiff ℝ (∞ + 1) χ by simpa using hχ).deriv'
  have hFC : ContDiffOn ℝ ∞ (Function.uncurry F) V :=
    (hχ'.comp contDiff_snd).contDiffOn.mul hfluxC
  have hrate : ContDiffOn ℝ ∞ rate J := by
    apply contDiffOn_integral_of_joint hV isOpen_Ioo _ hFC
    rintro ⟨t, r⟩ ⟨ht, hr⟩
    rw [uIcc_of_le (hAnchor.trans (hShell.le.trans hOuter.le))] at hr
    exact Or.inr ⟨ht, h₀.trans_le hr.1⟩
  let a := T - δ₀ / 2
  let b := T + δ₀ / 2
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hsub : Icc a b ⊆ J := by intro t ht; dsimp [a, b] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let rate' (t : ℝ) := rate (projIcc a b hab t)
  have hrate' : Continuous rate' :=
    continuousOn_univ.mp (hrate.continuousOn.comp
      (continuous_subtype_val.comp continuous_projIcc).continuousOn (fun t _ => hsub (projIcc a b hab t).2))
  have he {t : ℝ} (ht : t ∈ Icc a b) : rate' t = rate t := by
    unfold rate'
    rw [projIcc_of_mem hab ht]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := rInner) (b := rOuter)).exists_bound_of_continuousOn
    hη.continuous.continuousOn
  have hM' (r : ℝ) : |η r| ≤ max M 0 := by
    by_cases hx : r ∈ Icc rInner rOuter
    · exact (Real.norm_eq_abs _ ▸ hM r hx).trans (le_max_left _ _)
    · by_cases hr : r ≤ rInner
      · rw [(hinner r hr).2, abs_zero]; exact le_max_right _ _
      · have hr' : rOuter ≤ r := le_of_lt (lt_of_not_ge (fun hh => hx ⟨le_of_not_ge hr, hh⟩))
        rw [(houter r hr').2, abs_zero]; exact le_max_right _ _
  obtain ⟨e, he₀, he'⟩ := nhds_basis_ball.mem_iff.mp
    (massCorrection_small_uniformly (T := T) hrate' (le_max_right M 0) hM' hInf)
  let δ := min e (δ₀ / 2)
  have hδ : 0 < δ := lt_min he₀ (half_pos hδ₀)
  have hδ₁ : δ ≤ δ₀ / 2 := min_le_right _ _
  have hδ₂ : δ ≤ e := min_le_left _ _
  let W := radialCoreDomain T δ
  let I := Ioo (T - δ) (T + δ)
  let Ipre := Ioo (T - δ) T
  have hW : IsOpen W := radialCoreDomain_isOpen T δ
  have hWV : W ⊆ V := by
    intro z hz
    rcases hz with h | h
    · exact Or.inl ⟨⟨by linarith [h.1.1], h.1.2⟩, h.2⟩
    · exact Or.inr ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, h.2⟩
  have hIab (t : ℝ) (ht : t ∈ I) : t ∈ Icc a b :=
    ⟨by dsimp [a]; linarith [ht.1], by dsimp [b]; linarith [ht.2]⟩
  have hpreI (t : ℝ) (ht : t ∈ Ipre) : t ∈ I := ⟨ht.1, ht.2.trans (by linarith)⟩
  have htime : MapsTo Prod.fst W I :=
    fun z hz => hz.elim (fun h => hpreI z.1 h.1) (fun h => h.1)
  have hrateSmooth : ContDiffOn ℝ ∞ rate' I :=
    (hrate.mono (fun t ht => hsub (hIab t ht))).congr (fun t ht => he (hIab t ht))
  let ρ := densityFromMassCorrection ρInfinity χ η ρCore rate' T
  let Q := radialTimeDerivative ρ
  let Mₜ (t r : ℝ) := anchoredMassRate (Q t) r₀ (flux t r₀) r
  let v (t r : ℝ) := if 0 < r then velocityFromMass (ρ t) (Mₜ t) r else vCore t r
  have hρW : ContDiffOn ℝ ∞ (Function.uncurry ρ) W :=
    densityFromMassCorrection_contDiffOn (hρC.mono hWV) hχ hη isOpen_Ioo htime hrate' hrateSmooth
  have hQ : ContDiffOn ℝ ∞ (Function.uncurry Q) W := radialTimeDerivative_contDiffOn hW hρW
  have hpreSubset : Ipre ×ˢ (univ : Set ℝ) ⊆ W := fun _ h => Or.inl h
  have hsmall (t : ℝ) (ht : t ∈ I) (r : ℝ) : |massCorrection rate' T t * η r| < ρInfinity := by
    have ht' : t ∈ ball T e := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact he' ht' r
  have hρpos (t : ℝ) (ht : t ∈ Ioc (T - δ) T) (r : ℝ) (hr : 0 < r) : 0 < ρ t r :=
    corrected_density_pos hInf (hPos t ⟨by linarith [ht.1], ht.2⟩ r hr)
      (hχRange r).1 (hχRange r).2 (hdisjoint r) (hsmall t ⟨ht.1, by linarith [ht.2]⟩ r)
  have hP (t : ℝ) (ht : t ∈ Ipre) :
      ∀ r > 0, 0 < ρ t r ∧ shellArea r * Q t r + deriv (fun s => shellArea s * ρ t s * v t s) r = 0 ∧
        (r ≤ rInner → ρ t r = ρCore t r ∧ v t r = vCore t r) ∧
        (rOuter ≤ r → ρ t r = ρInfinity ∧ v t r = 0) := by
    let Q₀ := radialTimeDerivative ρCore t
    have hSlice (r : ℝ) : (t, r) ∈ V := hWV (hpreSubset ⟨ht, mem_univ r⟩)
    have hC {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ ∞ (Function.uncurry g) V) : Continuous (g t) :=
      continuousOn_univ.mp (hg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun r _ => hSlice r))
    have hderiv (r : ℝ) : HasDerivAt (fun t => ρCore t r) (Q₀ r) t :=
      radialTimeDerivative_hasDerivAt
        ((hρC.differentiableOn (by simp) _ (hSlice r)).differentiableAt (hV.mem_nhds (hSlice r)))
    have hMass' (r : ℝ) (hr : 0 < r) : HasDerivAt (flux t) (-(shellArea r * Q₀ r)) r := by
      rw [← (hderiv r).deriv]
      exact hMass t ⟨by linarith [ht.1], ht.2⟩ r hr
    have hEqRate (r : ℝ) : Q t r = χ r * Q₀ r - rate t * η r := by
      have hd := densityFromMassCorrection_hasDerivAt (χ := χ) (η := η) (T := T) (ρInfinity := ρInfinity)
        (hderiv r) hrate'
      rw [he (hIab t (hpreI t ht))] at hd
      have hz : (t, r) ∈ W := hpreSubset ⟨ht, mem_univ r⟩
      have hρ := (hρW.differentiableOn (by simp) _ hz).differentiableAt (hW.mem_nhds hz)
      exact (radialTimeDerivative_hasDerivAt hρ).unique hd
    have hFix := mass_localization_from_enclosed_mass (shift := massCorrection rate' T t)
      hInf h₀ hAnchor (hShell.le.trans hOuter.le)
      (fun r hr => hPos t ⟨by linarith [ht.1], ht.2.le⟩ r hr)
      (hC hρC) (hC (radialTimeDerivative_contDiffOn hV hρC)) (hC hvC)
      (hχ.differentiable (by simp)) hχ'.continuous hη.continuous hχRange hinner houter
      hdisjoint (hsmall t (hpreI t ht)) (hnorm r₀ hAnchor) hMass'
    have hEq : Q t = fun r => χ r * Q₀ r - rate t * η r := funext hEqRate
    intro r hr
    have hs := hFix r hr
    have heV : v t r = velocityFromMass (ρ t) (Mₜ t) r := ite_eq_left hr
    have hloc : (fun s => shellArea s * ρ t s * v t s) =ᶠ[𝓝 r]
        fun s => shellArea s * ρ t s * velocityFromMass (ρ t) (Mₜ t) s := by
      filter_upwards [eventually_gt_nhds hr] with s hs
      rw [show v t s = velocityFromMass (ρ t) (Mₜ t) s from ite_eq_left hs]
    rw [hloc.deriv_eq, heV, hEq]
    have hMₑ : Mₜ t = anchoredMassRate (fun r => χ r * Q₀ r - rate t * η r) r₀ (flux t r₀) := by
      unfold Mₜ
      rw [hEq]
    rw [hMₑ]
    exact hs
  let U := W ∩ {z | 0 < ρ z.1 z.2}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    filter_upwards [hW.mem_nhds hz.1,
      ((hρW.continuousOn z hz.1).continuousAt (hW.mem_nhds hz.1)).eventually
        (Ioi_mem_nhds hz.2)] with q hq hρq
    exact ⟨hq, hρq⟩
  have hρ₀ (t : ℝ) (ht : t ∈ Ipre) : 0 < ρ t 0 := by
    obtain ⟨hχ₀, hη₀⟩ := hinner 0 (h₀.le.trans hAnchor)
    simpa [ρ, densityFromMassCorrection, hχ₀, hη₀] using hPos₀ t ⟨by linarith [ht.1], ht.2⟩
  have hPre (t : ℝ) (ht : t ∈ Ipre) (r : ℝ) (hr : 0 ≤ r) : (t, r) ∈ U := by
    refine ⟨hpreSubset ⟨ht, mem_univ _⟩, ?_⟩
    rcases eq_or_lt_of_le hr with rfl | hp
    · exact hρ₀ t ht
    · exact hρpos t ⟨ht.1, ht.2.le⟩ r hp
  have hEnd (r : ℝ) (hr : 0 < r) : (T, r) ∈ U :=
    ⟨Or.inr ⟨⟨by linarith, by linarith⟩, hr⟩, hρpos T ⟨by linarith, le_rfl⟩ r hr⟩
  have hPW : I ×ˢ Ioi (0 : ℝ) ⊆ W := fun _ h => Or.inr h
  have hMt : ContDiffOn ℝ ∞ (Function.uncurry Mₜ) (I ×ˢ Ioi 0) := by
    have hF₀ : ContDiffOn ℝ ∞ (fun t : ℝ => flux t r₀) I :=
      hfluxC.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun t ht => hWV (hPW (show (t, r₀) ∈ I ×ˢ Ioi 0 from ⟨ht, h₀⟩)))
    have hG : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => shellArea z.2 * Q z.1 z.2) (I ×ˢ Ioi 0) :=
      (hArea.comp contDiff_snd).contDiffOn.mul (hQ.mono hPW)
    exact (hF₀.comp contDiff_fst.contDiffOn (fun _ h => h.1)).neg.add
      (contDiffOn_radial_primitive (I := I) isOpen_Ioo (g := fun t s => shellArea s * Q t s) h₀ hG)
  have hvU : ContDiffOn ℝ ∞ (Function.uncurry v) U := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hr : 0 < z.2
    · have hz' : z ∈ I ×ˢ Ioi 0 := ⟨htime hz.1, hr⟩
      have HM := (hMt z hz').contDiffAt ((isOpen_Ioo.prod isOpen_Ioi).mem_nhds hz')
      have Hρ := (hρW z hz.1).contDiffAt (hW.mem_nhds hz.1)
      have HA := (hArea.comp contDiff_snd).contDiffAt (x := z)
      refine (HM.neg.div (HA.mul Hρ) (mul_pos (shellArea_pos hr) hz.2).ne').congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually (Ioi_mem_nhds hr)] with q hq
      exact ite_eq_left hq
    · have htz : z.1 ∈ Ipre := (hz.1.resolve_right (fun h => hr h.2)).1
      have hR : z.2 < rInner := (le_of_not_gt hr).trans_lt (h₀.trans_le hAnchor)
      refine ((hvC z (hWV hz.1)).contDiffAt (hV.mem_nhds (hWV hz.1))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually (Ioo_mem_nhds htz.1 htz.2),
        continuous_snd.continuousAt.eventually (Iio_mem_nhds hR)] with q ht hq
      by_cases h : 0 < q.2
      · exact ((hP q.1 ht q.2 h).2.2.1 hq.le).2
      · exact ite_eq_right h
  let D (t : ℝ) := enclosedMass (fun u s => χ s * (ρCore u s - ρInfinity)) t rOuter
  have hD (t : ℝ) (ht : t ∈ Ipre) : HasDerivAt D (rate' t) t := by
    rw [he (hIab t (hpreI t ht))]
    have hC {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ ∞ (Function.uncurry g) V) :
        ContDiffOn ℝ ∞ (Function.uncurry g) (Ipre ×ˢ univ) :=
      hg.mono (hpreSubset.trans hWV)
    have hvSlice : Continuous (vCore t) :=
      continuousOn_univ.mp ((hC hvC).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun y _ => ⟨ht, mem_univ y⟩))
    exact uncorrectedMassDeficit_hasDerivAt isOpen_Ioo ht h₀
      (hAnchor.trans (hShell.le.trans hOuter.le)) (hC hρC) hvSlice hχ
      (fun r hr => (hinner r (hr.trans hAnchor)).1) (houter rOuter le_rfl).1
      (hMass t ⟨by linarith [ht.1], ht.2⟩)
  obtain ⟨DT, hDlim, hDconst⟩ := massDeficit_has_left_limit hδ hrate' hD
  refine ⟨δ, hδ, χ, η, ρ, v, U, DT, hχ, hη, hχRange, hηNonneg, hinner, houter, hdisjoint,
    hnorm r₀ hAnchor, hU, hρW.mono inter_subset_left, hvU, hPre, hEnd, fun _ hz => hz.2,
    hDlim, ?_, ?_, ?_⟩
  · intro t ht r
    have hcor : massCorrection rate' T t = DT - D t := by linarith [hDconst t ht]
    change densityFromMassCorrection ρInfinity χ η ρCore rate' T t r = _
    simp only [densityFromMassCorrection, hcor, D]
  · intro t ht r
    have ht' := hIab t ht
    have hT' : T ∈ Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    have hcor : massCorrection rate' T t = massCorrection rate T t := by
      unfold massCorrection
      rw [intervalIntegral.integral_congr (fun s hs => he (uIcc_subset_Icc hT' ht' hs))]
    change ρ t r = densityFromMassCorrection ρInfinity χ η ρCore rate T t r
    simp only [ρ, densityFromMassCorrection, hcor]
  · intro t ht r hr
    have hderiv (s : ℝ) : HasDerivAt (fun u => ρ u s) (Q t s) t := by
      have hz : (t, s) ∈ W := hpreSubset ⟨ht, mem_univ s⟩
      have h := (hρW.differentiableOn (by simp) _ hz).differentiableAt (hW.mem_nhds hz)
      exact radialTimeDerivative_hasDerivAt h
    have hQeq (s : ℝ) : deriv (fun u => ρ u s) t = Q t s := (hderiv s).deriv
    have hMtEq (s : ℝ) : deriv (fun u => enclosedMass ρ u s) t = Mₜ t s := by
      rw [(enclosedMass_hasDerivAt isOpen_Ioo ht ((hρW.mono hpreSubset).of_le (by simp))
        (fun y _ => hderiv y)).deriv]
      symm
      have hSlice (y : ℝ) : (t, y) ∈ V := hWV (hpreSubset ⟨ht, mem_univ y⟩)
      have hc : Continuous (radialTimeDerivative ρCore t) :=
        continuousOn_univ.mp ((radialTimeDerivative_contDiffOn hV hρC).continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn (fun y _ => hSlice y))
      have hQcont : Continuous (Q t) :=
        continuousOn_univ.mp (hQ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y _ => hpreSubset ⟨ht, mem_univ y⟩))
      apply anchoredMassRate_eq_enclosedRate h₀ (by simp [flux, shellArea])
        (continuousOn_univ.mp (hfluxC.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y _ => hSlice y))) hQcont hc
      · intro y hy
        have hdc := radialTimeDerivative_hasDerivAt
          ((hρC.differentiableOn (by simp) _ (hSlice y)).differentiableAt (hV.mem_nhds (hSlice y)))
        obtain ⟨hc₁, hc₂⟩ := hinner y (hy.2.trans hAnchor)
        have heq : (fun u => ρ u y) = fun u => ρCore u y := by
          funext u
          simp [ρ, densityFromMassCorrection, hc₁, hc₂]
        exact (hderiv y).unique (heq.symm ▸ hdc)
      · intro y hy
        rw [← (radialTimeDerivative_hasDerivAt ((hρC.differentiableOn (by simp) _ (hSlice y)).differentiableAt
          (hV.mem_nhds (hSlice y)))).deriv]
        exact hMass t ⟨by linarith [ht.1], ht.2⟩ y hy.1
    rw [hQeq]
    refine ⟨?_, (hP t ht r hr).2⟩
    rw [show (fun s => deriv (fun u => enclosedMass ρ u s) t) = Mₜ t from funext hMtEq]
    exact ite_eq_left hr

end

end RadialImplosion
