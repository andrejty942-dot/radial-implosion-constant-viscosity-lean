module

public import RadialImplosion.EnclosedMassLocalization
public import RadialImplosion.LocalizedImplosion
public import RadialImplosion.CoreEquations
import RadialImplosion.OpenAI.GenericEndpointExtension
import RadialImplosion.PreprintConsequences
import RadialImplosion.SupportPreservingExtension
import RadialImplosion.CoreSmoothness
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace RadialImplosion

open NavierStokes.GenericEndpointExtension

/-- Extend scalar annular data through \(T\) on \(r>0\). The original fields are
kept on the open past strip, including at the spatial center. -/
private theorem extend_radial_core_scalar {T d : ℝ} (hd : 0 < d) {F : ℝ × ℝ → ℝ}
    (hPast : ContDiffOn ℝ ∞ F (Ioo (T - d) T ×ˢ univ))
    (hSide : ContDiffOn ℝ ∞ F (Ioc (T - d) T ×ˢ Ioi 0)) :
    ∃ G : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ G (radialCoreDomain T (d / 8)) ∧
      EqOn G F (Ioo (T - d) T ×ˢ univ) ∧
      ∀ r > 0, G (T, r) = F (T, r) := by
  let pull : ℝ × ℝ → ℝ × ℝ := fun z => (T + (z.1 - 1) * (d / 4), Real.exp z.2)
  let g := F ∘ pull
  have hg : ContDiffOn ℝ ∞ g closedStrip := by
    refine hSide.comp (show ContDiff ℝ ∞ pull from by unfold pull; fun_prop).contDiffOn ?_
    intro z hz
    change z.1 ∈ Icc (-1 : ℝ) 1 ∧ z.2 ∈ univ at hz
    exact ⟨⟨by dsimp [pull]; nlinarith [hz.1.1],
      by dsimp [pull]; nlinarith [hz.1.2]⟩, Real.exp_pos _⟩
  let eval : ℝ × ℝ → ℝ × ℝ := fun z => (1 + (z.1 - T) / (d / 4), Real.log z.2)
  let g' := upperClosed g hg ∘ eval
  let G (z : ℝ × ℝ) := if z.1 < T then F z else g' z
  have hG (z : ℝ × ℝ) (hr : 0 < z.2) : ContDiffAt ℝ ∞ g' z :=
    (upperClosed_contDiff hg).contDiffAt.comp z
      ((contDiffAt_const.add ((contDiff_fst.contDiffAt.sub contDiffAt_const).div_const _)).prodMk
        (contDiff_snd.contDiffAt.log hr.ne'))
  have he {z : ℝ × ℝ} (ht : T - d / 8 < z.1) (htT : z.1 ≤ T) (hr : 0 < z.2) :
      g' z = F z := by
    have hh : 0 < d / 4 := by positivity
    have hlo : -1 / 2 ≤ (eval z).1 := by
      have h := (lt_div_iff₀ hh).2 (show -(1 / 2 : ℝ) * (d / 4) < z.1 - T by linarith)
      dsimp [eval]
      linarith
    have hhi : (eval z).1 ≤ 1 := by
      dsimp [eval]
      linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htT) hh.le]
    change upperClosed g hg (eval z) = F z
    calc
      _ = g (eval z) := upperClosed_eq hg hlo hhi (eval z).2
      _ = F z := by
        change F (T + (1 + (z.1 - T) / (d / 4) - 1) * (d / 4), Real.exp (Real.log z.2)) = _
        rw [Real.exp_log hr]
        have ht' : T + (1 + (z.1 - T) / (d / 4) - 1) * (d / 4) = z.1 := by
          rw [add_sub_cancel_left, div_mul_cancel₀ _ hh.ne']
          ring
        rw [ht']
  refine ⟨G, ?_, fun z hz => ite_eq_left hz.1.2, fun r hr => ?_⟩
  · intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases h : z.1 < T
    · have hlo : T - d < z.1 := by
        have h' := hz.elim (fun hz => hz.1.1) (fun hz => hz.1.1)
        linarith
      have hF := (hPast z ⟨⟨hlo, h⟩, mem_univ _⟩).contDiffAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hlo, h⟩, mem_univ _⟩)
      exact hF.congr_of_eventuallyEq ((continuous_fst.continuousAt.eventually
        (eventually_lt_nhds h)).mono fun z hz => ite_eq_left hz)
    · obtain ⟨ht, hr⟩ := hz.resolve_left (fun hz => h hz.1.2)
      refine (hG z hr).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually (eventually_gt_nhds ht.1),
        continuous_snd.continuousAt.eventually (eventually_gt_nhds hr)] with y hy hyr
      by_cases hyT : y.1 < T
      · exact (ite_eq_left hyT).trans (he hy hyT.le hyr).symm
      · exact ite_eq_right hyT
  · simpa only [G, lt_self_iff_false, ite_false] using he (z := (T, r)) (by linarith) le_rfl hr

theorem timeDeriv_congr {f g : ScalarField} {z : SpaceTime}
    (h : f =ᶠ[𝓝 z] g) : timeDeriv f z = timeDeriv g z := by
  have hc : Continuous (fun s : ℝ => (s, z.2)) := continuous_id.prodMk continuous_const
  have ht : Tendsto (fun s : ℝ => (s, z.2)) (𝓝 z.1) (𝓝 z) :=
    hc.continuousAt.tendsto
  have he : (fun s => f (s, z.2)) =ᶠ[𝓝 z.1] fun s => g (s, z.2) := ht.eventually h
  exact he.deriv_eq

theorem spaceDeriv_congr {f g : ScalarField} {z : SpaceTime}
    (i : Fin 3) (h : f =ᶠ[𝓝 z] g) : spaceDeriv i f z = spaceDeriv i g z := by
  have hc : Continuous (fun s : ℝ => (z.1, z.2 + s • axis i)) := by fun_prop
  have ht : Tendsto (fun s : ℝ => (z.1, z.2 + s • axis i)) (𝓝 0) (𝓝 z) := by
    have h0 : ContinuousAt (fun s : ℝ => (z.1, z.2 + s • axis i)) 0 := hc.continuousAt
    simpa only [zero_smul, add_zero, Prod.mk.eta] using h0.tendsto
  have he : (fun s => f (z.1, z.2 + s • axis i)) =ᶠ[𝓝 (0 : ℝ)]
      fun s => g (z.1, z.2 + s • axis i) := ht.eventually h
  exact he.deriv_eq

theorem momentumForce_congr {θ : ℝ} {ρ ρ' : ScalarField} {u u' : VectorField}
    {z : SpaceTime} (hρ : ρ =ᶠ[𝓝 z] ρ') (hu : u =ᶠ[𝓝 z] u') :
    momentumForce θ ρ u z = momentumForce θ ρ' u' z := by
  have hcomp (i : Fin 3) : (fun x => u x i) =ᶠ[𝓝 z] (fun x => u' x i) :=
    hu.mono fun _ h => congrFun h i
  have hstress (i j : Fin 3) : stress θ ρ u i j =ᶠ[𝓝 z] stress θ ρ' u' i j := by
    filter_upwards [eventually_eventually_nhds.mpr hρ, eventually_eventually_nhds.mpr hu] with w hw hwu
    have hc (k : Fin 3) : (fun y => u y k) =ᶠ[𝓝 w] (fun y => u' y k) :=
      hwu.mono fun _ h => congrFun h k
    rw [stress, stress, hw.self_of_nhds, spaceDeriv_congr j (hc i), spaceDeriv_congr i (hc j)]
  have hp (i : Fin 3) := spaceDeriv_congr i (hρ.mono fun _ h => congrArg pressure h)
  funext i
  simp only [momentumForce, hρ.self_of_nhds, hu.self_of_nhds,
    timeDeriv_congr (hcomp i), spaceDeriv_congr _ (hcomp i), hp i,
    spaceDeriv_congr _ (hstress i _)]

theorem momentumForce_const (θ ρInf : ℝ) (z : SpaceTime) :
    momentumForce θ (fun _ => ρInf) (fun _ => 0) z = 0 := by
  funext i
  simp [momentumForce, stress, spaceDeriv, timeDeriv]

private theorem cartesianMassResidual_congr {ρ ρ' : ScalarField} {u u' : VectorField}
    {z : SpaceTime} (hρ : ρ =ᶠ[𝓝 z] ρ') (hu : u =ᶠ[𝓝 z] u') :
    cartesianMassResidual ρ u z = cartesianMassResidual ρ' u' z := by
  unfold cartesianMassResidual
  rw [timeDeriv_congr hρ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply spaceDeriv_congr
  filter_upwards [hρ, hu] with z hzρ hzu
  rw [hzρ, hzu]

noncomputable def radialDensityField (D : ℝ → ℝ → ℝ) : ScalarField :=
  fun z => D z.1 (radius z.2)

noncomputable def radialSpeedField (v : ℝ → ℝ → ℝ) : VectorField :=
  fun z i => v z.1 (radius z.2) / radius z.2 * z.2 i

private theorem cartesianMassResidual_radial {D v : ℝ → ℝ → ℝ} {t : ℝ} {x : Point}
    (hr : 0 < radius x) (hDiff : DifferentiableAt ℝ (fun s => D t s * v t s) (radius x)) :
    cartesianMassResidual (radialDensityField D) (radialSpeedField v) (t, x) =
      deriv (fun s => D s (radius x)) t +
        deriv (fun s => s ^ 2 * (D t s * v t s)) (radius x) / radius x ^ 2 := by
  unfold cartesianMassResidual
  have hdiv := divergence_weighted_radial hr hDiff t
  rw [← hdiv]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold spaceDeriv
  congr 1
  funext h
  dsimp [radialDensityField, radialSpeedField]
  ring

private theorem weightedMass_of_cartesian {D v : ℝ → ℝ → ℝ} {t r : ℝ}
    (hr : 0 < r) (hDiff : DifferentiableAt ℝ (fun s => D t s * v t s) r)
    (hMass : cartesianMassResidual (radialDensityField D) (radialSpeedField v)
      (t, r • axis 0) = 0) :
    HasDerivAt (fun s => shellArea s * (D t s * v t s))
      (-(shellArea r * deriv (fun t => D t r) t)) r := by
  have hrad : radius (r • axis 0) = r := by simp [radius_smul, radius_axis_zero, abs_of_pos hr]
  rw [cartesianMassResidual_radial (by rwa [hrad]) (by rwa [hrad]), hrad] at hMass
  have hJ : DifferentiableAt ℝ (fun x => x ^ 2 * (D t x * v t x)) r :=
    (differentiableAt_id.pow 2).mul hDiff
  have hm := hJ.hasDerivAt.const_mul (4 * Real.pi)
  have hEq : deriv (fun x => x ^ 2 * (D t x * v t x)) r = -(r ^ 2 * deriv (fun t => D t r) t) := by
    have h := congrArg (fun x : ℝ => x * r ^ 2) hMass
    change (_ + _ / r ^ 2) * r ^ 2 = 0 * r ^ 2 at h
    rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero _ hr.ne'), zero_mul] at h
    linarith only [h]
  have hfun : (fun s => shellArea s * (D t s * v t s)) =
      fun s => (4 * Real.pi) * (s ^ 2 * (D t s * v t s)) := by
    funext s
    unfold shellArea
    ring
  rw [hfun]
  change HasDerivAt (fun s => (4 * Real.pi) * (s ^ 2 * (D t s * v t s))) _ r
  refine hm.congr_deriv ?_
  rw [hEq]
  unfold shellArea
  ring

/-- Annular localization for a smooth positive radial solution, with
arbitrary inner and outer radii. The endpoint hypothesis is one-sided
joint smoothness on the punctured past strip. The new solution agrees
with the core in the inner ball and with the constant state outside
the outer ball. The force extends through the endpoint on the same annulus. -/
theorem exists_annular_localization_of_radial_core {T θ d ρInf rInner rOuter : ℝ}
    {ρc : ScalarField} {uc : VectorField}
    (hd : 0 < d) (hInf : 0 < ρInf) (hInner : 0 < rInner) (hOuter : rInner < rOuter)
    (hρ : ContDiffOn ℝ ∞ ρc (Ioo (T - d) T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ uc (Ioo (T - d) T ×ˢ univ))
    (hρSide : ContDiffOn ℝ ∞ ρc (Ioc (T - d) T ×ˢ {x | x ≠ 0}))
    (huSide : ContDiffOn ℝ ∞ uc (Ioc (T - d) T ×ˢ {x | x ≠ 0}))
    (hPos : ∀ z ∈ Ioo (T - d) T ×ˢ univ, 0 < ρc z)
    (hPosEnd : ∀ x : Point, x ≠ 0 → 0 < ρc (T, x))
    (hRadial : ∀ z ∈ Ioo (T - d) T ×ˢ univ,
      ρc z = ρc (z.1, radius z.2 • axis 0) ∧
      uc z = (uc (z.1, radius z.2 • axis 0) 0 / radius z.2) • z.2)
    (hMass : ∀ z ∈ Ioo (T - d) T ×ˢ univ, cartesianMassResidual ρc uc z = 0)
    (hUnforced : ∀ z ∈ Ioo (T - d) T ×ˢ univ, momentumForce θ ρc uc z = 0) :
    ∃ δ > 0, δ ≤ d ∧ ∃ D v : ℝ → ℝ → ℝ, ∃ f : VectorField, ∃ DT : ℝ,
      (ContDiffOn ℝ ∞ (radialDensityField D) (Ioo (T - δ) T ×ˢ univ)) ∧
      (ContDiffOn ℝ ∞ (radialSpeedField v) (Ioo (T - δ) T ×ˢ univ)) ∧
      (ContDiffOn ℝ ∞ (radialDensityField D) (Ioc (T - δ) T ×ˢ {x | x ≠ 0})) ∧
      (ContDiffOn ℝ ∞ (radialSpeedField v) (Ioc (T - δ) T ×ˢ {x | x ≠ 0})) ∧
      (ContDiffOn ℝ ∞ f (Ioo (T - δ) (T + δ) ×ˢ univ)) ∧
      (∀ z ∈ Ioo (T - δ) T ×ˢ univ, 0 < radialDensityField D z) ∧
      (∀ z ∈ Ioo (T - δ) T ×ˢ univ, radius z.2 ≤ rInner →
        radialDensityField D z = ρc z ∧ radialSpeedField v z = uc z) ∧
      (∀ z ∈ Ioo (T - δ) T ×ˢ univ, rOuter ≤ radius z.2 →
        radialDensityField D z = ρInf ∧ radialSpeedField v z = 0) ∧
      (∀ z ∈ Ioo (T - δ) T ×ˢ univ, cartesianMassResidual (radialDensityField D) (radialSpeedField v) z = 0) ∧
      (∀ z ∈ Ioo (T - δ) T ×ˢ univ, f z = momentumForce θ (radialDensityField D) (radialSpeedField v) z) ∧
      (∀ z : SpaceTime, z.1 ∈ Ioo (T - δ) T ∨ T ≤ z.1 →
        radius z.2 < rInner ∨ rOuter < radius z.2 → f z = 0) ∧
      (∀ t ∈ Ioo (T - δ) T, enclosedMass (fun u r => D u r - ρInf) t rOuter = DT) ∧
      ∃ χ η : ℝ → ℝ,
        ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ η ∧
        (∀ r, χ r ∈ Icc (0 : ℝ) 1) ∧ (∀ r, 0 ≤ η r) ∧
        (∀ r ≤ rInner, χ r = 1 ∧ η r = 0) ∧
        (∀ r ≥ rOuter, χ r = 0 ∧ η r = 0) ∧
        (∀ r, χ r * η r = 0) ∧
        (∫ r in (0 : ℝ)..rOuter, shellArea r * η r) = 1 ∧
        let dCore (t r : ℝ) := ρc (t, r • axis 0)
        let deficit (t : ℝ) := enclosedMass (fun u r => χ r * (dCore u r - ρInf)) t rOuter
        Tendsto deficit (𝓝[<] T) (𝓝 DT) ∧
        (∀ t ∈ Ioo (T - δ) T, ∀ r,
          D t r = ρInf + χ r * (dCore t r - ρInf) + (DT - deficit t) * η r) ∧
        (∀ t ∈ Ioo (T - δ) T, ∀ r > 0,
          v t r = velocityFromMass (D t) (fun s => deriv (fun u => enclosedMass D u s) t) r) := by
  let line (z : ℝ × ℝ) : SpaceTime := (z.1, z.2 • axis 0)
  have hl : ContDiff ℝ ∞ line := by unfold line; fun_prop
  have hl₁ : MapsTo line (Ioo (T - d) T ×ˢ univ) (Ioo (T - d) T ×ˢ univ) :=
    fun z hz => ⟨hz.1, mem_univ _⟩
  have ha {r : ℝ} (hr : 0 < r) : r • axis 0 ≠ (0 : Point) := by
    intro h
    exact hr.ne' (by simpa [axis] using congrFun h 0)
  have hl₂ : MapsTo line (Ioc (T - d) T ×ˢ Ioi 0) (Ioc (T - d) T ×ˢ {x | x ≠ 0}) :=
    fun z hz => ⟨hz.1, ha hz.2⟩
  obtain ⟨Eρ, hEρ, heρ, htρ⟩ := extend_radial_core_scalar hd (hρ.comp hl.contDiffOn hl₁)
    (hρSide.comp hl.contDiffOn hl₂)
  obtain ⟨Ev, hEv, hev, _⟩ := extend_radial_core_scalar hd ((contDiffOn_pi.mp hu 0).comp hl.contDiffOn hl₁)
    ((contDiffOn_pi.mp huSide 0).comp hl.contDiffOn hl₂)
  let ρCore (t r : ℝ) := Eρ (t, r)
  let vCore (t r : ℝ) := Ev (t, r)
  let P (e : ℝ) : Set SpaceTime := Ioo (T - e) T ×ˢ univ
  have hPO (e : ℝ) : IsOpen (P e) := isOpen_Ioo.prod isOpen_univ
  have hPast {e : ℝ} (he : e ≤ d) {z : SpaceTime} (hz : z ∈ P e) : z ∈ P d :=
    ⟨⟨by linarith [hz.1.1], hz.1.2⟩, mem_univ _⟩
  have hCoreEq (z : SpaceTime) (hz : z ∈ P d) :
      radialDensityField ρCore z = ρc z ∧ radialSpeedField vCore z = uc z := by
    obtain ⟨hD, hV⟩ := hRadial z hz
    have hzr : (z.1, radius z.2) ∈ Ioo (T - d) T ×ˢ (univ : Set ℝ) :=
      ⟨hz.1, mem_univ _⟩
    constructor
    · change Eρ (z.1, radius z.2) = ρc z
      exact (heρ hzr).trans hD.symm
    · funext i
      rw [hV]
      change Ev (z.1, radius z.2) / radius z.2 * z.2 i =
        uc (z.1, radius z.2 • axis 0) 0 / radius z.2 * z.2 i
      rw [hev hzr]
      rfl
  have he8 : d / 8 ≤ d := by linarith
  have hρPos (t : ℝ) (ht : t ∈ Ioo (T - d / 8) T) (r : ℝ) : 0 < ρCore t r := by
    have htp : t ∈ Ioo (T - d) T := ⟨by linarith [ht.1], ht.2⟩
    change 0 < Eρ (t, r)
    rw [heρ (show (t, r) ∈ Ioo (T - d) T ×ˢ univ from ⟨htp, mem_univ _⟩)]
    exact hPos (line (t, r)) ⟨htp, mem_univ _⟩
  have hρPosEnd (t : ℝ) (ht : t ∈ Ioc (T - d / 8) T) (r : ℝ) (hr : 0 < r) :
      0 < ρCore t r := by
    rcases ht.2.lt_or_eq with hlt | hEq
    · exact hρPos t ⟨ht.1, hlt⟩ r
    · change 0 < Eρ (t, r)
      rw [hEq, htρ r hr]
      exact hPosEnd _ (ha hr)
  have hDerivCore (t : ℝ) (ht : t ∈ Ioo (T - d / 8) T) (r : ℝ) (hr : 0 < r) :
      HasDerivAt (fun s => shellArea s * (ρCore t s * vCore t s))
        (-(shellArea r * deriv (fun u => ρCore u r) t)) r := by
    have hmem : (t, r) ∈ radialCoreDomain T (d / 8) := Or.inl ⟨ht, mem_univ _⟩
    have hn := (radialCoreDomain_isOpen T (d / 8)).mem_nhds hmem
    have hSlice : DifferentiableAt ℝ (fun s => ρCore t s * vCore t s) r :=
      (((hEρ (t,r) hmem).contDiffAt hn).mul ((hEv (t,r) hmem).contDiffAt hn)
        |>.comp r (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hz : line (t, r) ∈ P d := hPast he8 ⟨ht, mem_univ _⟩
    have hPastN : ∀ᶠ w in 𝓝 (line (t, r)), w ∈ P d := (hPO d).mem_nhds hz
    have he := hPastN.mono fun w hw => hCoreEq w hw
    exact weightedMass_of_cartesian hr hSlice
      ((cartesianMassResidual_congr (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)).trans
        (hMass _ hz))
  let r₀ := rInner / 2
  let rShell := (rInner + rOuter) / 2
  have h₀ : 0 < r₀ := by positivity
  have h₀In : r₀ < rInner := by dsimp [r₀]; linarith
  have hNear : rInner < rShell := by dsimp [rShell]; linarith
  have hFar : rShell < rOuter := by dsimp [rShell]; linarith
  have hRu : 0 < rOuter := hInner.trans hOuter
  obtain ⟨ε, hε, χ, η, D, v, W, DT, hχ, hη, hχRange, hηNonneg, hχIn, hχOut, hDisjoint,
      hnorm, hW, hD, hv, hPre, hEnd, hPosD, hDT, hDformula, _, hLocal⟩ :=
    exists_enclosed_mass_localization (T := T) (δ₀ := d / 8) (ρCore := ρCore) (vCore := vCore)
      (by positivity) hInf h₀ h₀In.le hNear hFar hEρ hEv hρPosEnd (fun t ht => hρPos t ht 0)
      hDerivCore
  let e := min ε (d / 8)
  have he : 0 < e := lt_min hε (by positivity)
  have heε : e ≤ ε := min_le_left _ _
  have hed : e ≤ d := (min_le_right ε (d / 8)).trans he8
  have hεpast {t : ℝ} (ht : t ∈ Ioo (T - e) T) : t ∈ Ioo (T - ε) T :=
    ⟨by linarith [ht.1], ht.2⟩
  let pull (z : SpaceTime) := (z.1, radius z.2)
  let U := pull ⁻¹' W ∩ ({z : SpaceTime | 0 < radius z.2} ∪ P e)
  have hRadC : Continuous (fun z : SpaceTime => radius z.2) := continuous_radius.comp continuous_snd
  have hU : IsOpen U := (hW.preimage (continuous_fst.prodMk hRadC)).inter
    ((isOpen_lt continuous_const hRadC).union (hPO e))
  have hUpre {z : SpaceTime} (hz : z ∈ P e) : z ∈ U :=
    ⟨hPre _ (hεpast hz.1) _ (radius_nonneg _), Or.inr hz⟩
  have hUend (x : Point) (hx : x ≠ 0) : (T, x) ∈ U := by
    have hr := (norm_pos_iff.mpr hx).trans_le (norm_le_radius x)
    exact ⟨hEnd _ hr, Or.inl hr⟩
  let ρ := radialDensityField D
  let u := radialSpeedField v
  have hEq (z : SpaceTime) (hz : z ∈ P e) (hr : radius z.2 ≤ rInner) :
      ρ z = ρc z ∧ u z = uc z := by
    have hi := hχIn _ hr
    have hd := hDformula z.1 (hεpast hz.1) (radius z.2)
    rw [hi.1, hi.2, one_mul, mul_zero, add_zero, add_sub_cancel] at hd
    obtain ⟨heρ, hev⟩ := hCoreEq z (hPast hed hz)
    refine ⟨(show ρ z = radialDensityField ρCore z from hd).trans heρ, ?_⟩
    rw [← hev]
    funext i
    change v z.1 (radius z.2) / radius z.2 * z.2 i =
      vCore z.1 (radius z.2) / radius z.2 * z.2 i
    rcases eq_or_lt_of_le (radius_nonneg z.2) with h | h
    · rw [← h, div_zero, div_zero]
    · rw [((hLocal _ (hεpast hz.1) _ h).2.2.1 hr).2]
  have hEqNear (z : SpaceTime) (hz : z ∈ P e) (hr : radius z.2 < rInner) :
      ρ =ᶠ[𝓝 z] ρc ∧ u =ᶠ[𝓝 z] uc := by
    have hp : ∀ᶠ w in 𝓝 z, w ∈ P e := (hPO e).mem_nhds hz
    have hh := hp.and (hRadC.continuousAt.eventually (eventually_lt_nhds hr))
    exact ⟨hh.mono fun w hw => (hEq w hw.1 hw.2.le).1,
      hh.mono fun w hw => (hEq w hw.1 hw.2.le).2⟩
  have hEqOut (z : SpaceTime) (hz : z ∈ P e) (hr : rOuter ≤ radius z.2) :
      ρ z = ρInf ∧ u z = 0 := by
    obtain ⟨hρ', hv'⟩ := (hLocal _ (hεpast hz.1) _ (hRu.trans_le hr)).2.2.2 hr
    exact ⟨hρ', funext fun i => by simp [u, radialSpeedField, hv']⟩
  have hρpos (z : SpaceTime) (hz : z ∈ U) : 0 < ρ z := hPosD (pull z) hz.1
  have hFields : ContDiffOn ℝ ∞ (fun z => (ρ z, u z)) U := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hr : 0 < radius z.2
    · have hp : ContDiffAt ℝ ∞ pull z := contDiff_fst.contDiffAt.prodMk
        ((contDiffAt_radius hr).comp z contDiff_snd.contDiffAt)
      refine (((hD _ hz.1).contDiffAt (hW.mem_nhds hz.1)).comp z hp).prodMk ?_
      have hvz := ((hv _ hz.1).contDiffAt (hW.mem_nhds hz.1)).comp z hp
      apply contDiffAt_pi.mpr
      intro i
      exact (hvz.div hp.snd hr.ne').mul
        ((ContinuousLinearMap.proj i : Point →L[ℝ] ℝ).contDiff.contDiffAt.comp z contDiff_snd.contDiffAt)
    · have hzPre := hz.2.resolve_left hr
      have hIn := (le_of_not_gt hr).trans_lt hInner
      have hz' := hPast hed hzPre
      obtain ⟨hρ', hu'⟩ := hEqNear z hzPre hIn
      exact (((hρ z hz').contDiffAt ((hPO d).mem_nhds hz')).congr_of_eventuallyEq hρ').prodMk
        (((hu z hz').contDiffAt ((hPO d).mem_nhds hz')).congr_of_eventuallyEq hu')
  have hMass' (z : SpaceTime) (hz : z ∈ P e) : cartesianMassResidual ρ u z = 0 := by
    obtain ⟨t, x⟩ := z
    let r := radius x
    by_cases hr : 0 < r
    · have hw := hPre t (hεpast hz.1) r hr.le
      have hSlice : DifferentiableAt ℝ (fun s => D t s * v t s) r :=
        ((((hD (t,r) hw).contDiffAt (hW.mem_nhds hw)).mul ((hv (t,r) hw).contDiffAt (hW.mem_nhds hw)))
          |>.comp r (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      rw [cartesianMassResidual_radial hr hSlice]
      have hm := (hLocal t (hεpast hz.1) r hr).2.1
      have hf : (fun s => shellArea s * D t s * v t s) =
          fun s => (4 * Real.pi) * (s ^ 2 * (D t s * v t s)) := by
        funext s; unfold shellArea; ring
      have hJ : DifferentiableAt ℝ (fun s => s ^ 2 * (D t s * v t s)) r :=
        (differentiableAt_id.pow 2).mul hSlice
      rw [hf, (hJ.hasDerivAt.const_mul (4 * Real.pi)).deriv] at hm
      unfold shellArea at hm
      apply (mul_left_cancel₀ (pow_ne_zero 2 hr.ne'))
      rw [mul_add, mul_zero, mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne')]
      have h : (4 * Real.pi) * (r ^ 2 * deriv (fun s => D s r) t +
          deriv (fun s => s ^ 2 * (D t s * v t s)) r) = 0 := by linear_combination hm
      exact (mul_eq_zero.mp h).resolve_left (by positivity : (0 : ℝ) < 4 * Real.pi).ne'
    · obtain ⟨hρ', hu'⟩ := hEqNear (t, x) hz ((le_of_not_gt hr).trans_lt hInner)
      exact (cartesianMassResidual_congr hρ' hu').trans (hMass _ (hPast hed hz))
  have hZero (z : SpaceTime) (hz : z ∈ P e) (hr : radius z.2 < rInner ∨ rOuter < radius z.2) :
      momentumForce θ ρ u z = 0 := by
    rcases hr with hi | ho
    · obtain ⟨hρ', hu'⟩ := hEqNear z hz hi
      exact (momentumForce_congr hρ' hu').trans (hUnforced _ (hPast hed hz))
    · have hp : ∀ᶠ w in 𝓝 z, w ∈ P e := (hPO e).mem_nhds hz
      have hN := hp.and (hRadC.continuousAt.eventually (eventually_gt_nhds ho))
      exact (momentumForce_congr (hN.mono fun w hw => (hEqOut w hw.1 hw.2.le).1)
        (hN.mono fun w hw => (hEqOut w hw.1 hw.2.le).2)).trans (momentumForce_const θ ρInf z)
  let R := rOuter + 1
  have hR : rOuter < R := by dsimp [R]; linarith
  obtain ⟨e₀, he₀, hBand⟩ := exists_annular_time_neighborhood (T := T) (r₀ := r₀) (r₃ := R) hU h₀ hUend
  let g : VectorField := fun z => annularCutoff r₀ rInner rOuter R z.2 • momentumForce θ ρ u z
  have hgEq (z : SpaceTime) (hz : z ∈ P e) : g z = momentumForce θ ρ u z := by
    by_cases hr : rInner ≤ radius z.2 ∧ radius z.2 ≤ rOuter
    · simp only [g, annularCutoff_one h₀ h₀In hOuter.le hR hr.1 hr.2, one_smul]
    · have hz' := hZero z hz ((not_and_or.mp hr).imp lt_of_not_ge lt_of_not_ge)
      simp only [g, hz', smul_zero]
  have hg0 (z : SpaceTime) (hz : radius z.2 ≤ r₀ ∨ R ≤ radius z.2) : g z = 0 := by
    simp only [g, annularCutoff_zero h₀ h₀In hOuter.le hR hz, zero_smul]
  have hgC : ContDiffOn ℝ ∞ g (Ioo (T - e₀) (T + e₀) ×ˢ univ) := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hr : r₀ ≤ radius z.2 ∧ radius z.2 ≤ R
    · have hm := hBand ⟨hz.1, hr⟩
      have hM := momentumForce_contDiffOn (θ := θ) hU hFields.fst hFields.snd hρpos
      exact (((annularCutoff_contDiff r₀ rInner rOuter R).comp contDiff_snd).contDiffAt).smul
        ((hM z hm).contDiffAt (hU.mem_nhds hm))
    · have ho := (not_and_or.mp hr).imp lt_of_not_ge lt_of_not_ge
      apply (contDiffAt_const (c := (0 : Point))).congr_of_eventuallyEq
      rcases ho with hl | hh
      · exact (hRadC.continuousAt.eventually (eventually_lt_nhds hl)).mono fun w hw => hg0 w (Or.inl hw.le)
      · exact (hRadC.continuousAt.eventually (eventually_gt_nhds hh)).mono fun w hw => hg0 w (Or.inr hw.le)
  let b := min e₀ e
  have hb : 0 < b := lt_min he₀ he
  have hb₀ : b ≤ e₀ := min_le_left _ _
  have hb₁ : b ≤ e := min_le_right _ _
  let K := {x : Point | rInner ≤ radius x ∧ radius x ≤ rOuter}
  obtain ⟨f, hf, hfC, hfZero⟩ := exists_force_extension_preserving_support (K := K) hb
    (hgC.mono fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩)
    (fun t ht x hx => by
      have hte : (t, x) ∈ P e := ⟨⟨by linarith [ht.1], ht.2⟩, mem_univ _⟩
      rw [hgEq _ hte]
      exact hZero _ hte ((not_and_or.mp hx).imp lt_of_not_ge lt_of_not_ge))
  let δ := b / 4
  have hδ : 0 < δ := by positivity
  have hδe : δ ≤ e := by dsimp [δ]; linarith
  have hδpast {z : SpaceTime} (hz : z ∈ P δ) : z ∈ P e :=
    ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩
  have hSide : Ioc (T - δ) T ×ˢ {x : Point | x ≠ 0} ⊆ U := by
    intro z hz
    rcases hz.1.2.lt_or_eq with ht | ht
    · exact hUpre (hδpast ⟨⟨hz.1.1, ht⟩, mem_univ _⟩)
    · rcases z with ⟨t, x⟩
      dsimp only at ht
      subst t
      exact hUend x hz.2
  refine ⟨δ, hδ, hδe.trans hed, D, v, f, DT, hFields.fst.mono (fun _ hz => hUpre (hδpast hz)),
    hFields.snd.mono (fun _ hz => hUpre (hδpast hz)), hFields.fst.mono hSide, hFields.snd.mono hSide, hfC, fun _ hz => hρpos _ (hUpre (hδpast hz)),
    fun z hz => hEq z (hδpast hz), fun z hz => hEqOut z (hδpast hz),
    fun z hz => hMass' z (hδpast hz), fun z hz => (hf z hz.1.2).trans (hgEq z (hδpast hz)), ?_, ?_, ?_⟩
  · intro z ht hr
    rcases ht with h | h
    · have hp := hδpast (z := z) ⟨h, mem_univ _⟩
      rw [hf z h.2, hgEq z hp]
      exact hZero z hp hr
    · exact hfZero z h (fun hk => hr.elim (not_lt_of_ge hk.1) (not_lt_of_ge hk.2))
  · intro t ht
    have ht' : t ∈ Ioo (T - ε) T := hεpast (hδpast (z := (t, 0)) ⟨ht, mem_univ _⟩).1
    have htp : t ∈ Ioo (T - d / 8) T := by
      have h₁ : δ ≤ d / 8 := hδe.trans (min_le_right _ _)
      exact ⟨by linarith [ht.1], ht.2⟩
    have hDslice : ContinuousOn (D t) (Icc 0 rOuter) :=
      hD.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun r hr => hPre t ht' r hr.1)
    have hCoreSlice : ContinuousOn (ρCore t) (Icc 0 rOuter) :=
      hEρ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun r _ => Or.inl ⟨htp, mem_univ _⟩)
    exact excess_mass_of_localization (ρ := D) (ρCore := ρCore) (χ := χ) (η := η)
      (t := t) (rEnd := rOuter) h₀.le (h₀In.le.trans hOuter.le) le_rfl
      hη.continuous (fun r hr => (hχIn _ (hr.trans h₀In.le)).2) hnorm
      (hχ.continuous.continuousOn.mul (hCoreSlice.sub continuousOn_const)) hDslice
      (fun r hr => ((hLocal _ ht' r (hRu.trans_le hr)).2.2.2 hr).1) (hDformula _ ht')

  · let dCore (t r : ℝ) := ρc (t, r • axis 0)
    let deficit (t : ℝ) := enclosedMass (fun u r => χ r * (dCore u r - ρInf)) t rOuter
    have hCore {t : ℝ} (ht : t ∈ Ioo (T - d) T) (r : ℝ) : ρCore t r = dCore t r :=
      heρ (show (t, r) ∈ Ioo (T - d) T ×ˢ (univ : Set ℝ) from ⟨ht, mem_univ _⟩)
    have hDeficit {t : ℝ} (ht : t ∈ Ioo (T - d) T) :
        enclosedMass (fun u r => χ r * (ρCore u r - ρInf)) t rOuter = deficit t := by
      unfold enclosedMass
      apply intervalIntegral.integral_congr
      intro r _
      change shellArea r * (χ r * (ρCore t r - ρInf)) = shellArea r * (χ r * (dCore t r - ρInf))
      rw [hCore ht r]
    have hNorm : (∫ r in (0 : ℝ)..rOuter, shellArea r * η r) = 1 := by
      have hc : Continuous (fun r => shellArea r * η r) :=
        (by unfold shellArea; fun_prop : Continuous shellArea).mul hη.continuous
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 r₀) (hc.intervalIntegrable r₀ rOuter)]
      have hZero : (∫ r in (0 : ℝ)..r₀, shellArea r * η r) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun r hr => by
          rw [uIcc_of_le h₀.le] at hr
          rw [(hχIn r (hr.2.trans h₀In.le)).2, mul_zero])]
        simp
      rw [hZero, zero_add, hnorm]
    refine ⟨χ, η, hχ, hη, hχRange, hηNonneg, hχIn, hχOut, hDisjoint, hNorm, ?_, ?_, ?_⟩
    · change Tendsto deficit (𝓝[<] T) (𝓝 DT)
      apply hDT.congr'
      filter_upwards [Ioo_mem_nhdsLT (show T - d < T by linarith)] with t ht
      exact hDeficit ht
    · intro t ht r
      have ht' : (t, (0 : Point)) ∈ P δ := ⟨ht, mem_univ _⟩
      have ht₀ := (hPast (hδe.trans hed) ht').1
      have h := hDformula t (hεpast (hδpast ht').1) r
      rw [hCore ht₀ r, hDeficit ht₀] at h
      exact h
    · intro t ht r hr
      exact (hLocal t (hεpast (hδpast (z := (t, 0)) ⟨ht, mem_univ _⟩).1) r hr).1

end RadialImplosion


