module

public import RadialImplosion.AnnularForce
public import RadialImplosion.EnclosedMassLocalization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import RadialImplosion.BlowUp
import RadialImplosion.RadialStress
import Mathlib.Analysis.Calculus.Taylor

@[expose] public section

open Asymptotics Filter MeasureTheory Set
open scoped Asymptotics BigOperators ContDiff Topology

namespace RadialImplosion

theorem Implosion.pressure_singular {θ ρInfinity : ℝ} (S : Implosion θ ρInfinity) :
    Tendsto (fun t => pressure (S.ρ (t, 0))) (𝓝[<] S.T) atTop := by
  have hγ : 0 < gamma := by norm_num [gamma]
  have hpow := (tendsto_rpow_atTop hγ).comp S.density_singular
  simpa [Function.comp_def, pressure, div_eq_mul_inv, mul_comm] using
    hpow.atTop_mul_const (inv_pos.mpr hγ)

/-- The mass excess of the corrected density in (4.2), evaluated at
the outer radius. Outside that radius the density equals the background. -/
theorem normalized_mass_correction {r D : ℝ} {g η : ℝ → ℝ}
    (hg : IntervalIntegrable (fun s => shellArea s * g s) volume 0 r)
    (hη : IntervalIntegrable (fun s => shellArea s * η s) volume 0 r)
    (hnorm : (∫ s in (0 : ℝ)..r, shellArea s * η s) = 1) :
    (∫ s in (0 : ℝ)..r,
      shellArea s * (g s + (D - ∫ z in (0 : ℝ)..r, shellArea z * g z) * η s)) = D := by
  let c := D - ∫ z in (0 : ℝ)..r, shellArea z * g z
  change (∫ s in (0 : ℝ)..r, shellArea s * (g s + c * η s)) = D
  calc
    _ = ∫ s in (0 : ℝ)..r, (shellArea s * g s + c * (shellArea s * η s)) := by
      congr 1
      funext s
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add hg (hη.const_mul c), intervalIntegral.integral_const_mul, hnorm]
      dsimp [c]
      ring

/-- The spherical integral of the physical density above the constant state. -/
noncomputable def Implosion.excessMass {θ ρInfinity : ℝ} (S : Implosion θ ρInfinity) (t : ℝ) : ℝ :=
  enclosedMass (fun t r => S.ρ (t, r • axis 0) - ρInfinity) t S.rOuter

/-- Evaluate the mass of the density from the annular localization formula.
The integral can be taken at any outer radius beyond the correction. -/
theorem excess_mass_of_localization {t r₀ rOuter rEnd ρInfinity DT : ℝ}
    {ρ ρCore : ℝ → ℝ → ℝ} {χ η : ℝ → ℝ}
    (h₀ : 0 ≤ r₀) (hR : r₀ ≤ rOuter) (hEnd : rOuter ≤ rEnd)
    (hη : Continuous η) (hη₀ : ∀ r ≤ r₀, η r = 0)
    (hnorm : (∫ r in r₀..rOuter, shellArea r * η r) = 1)
    (hg : ContinuousOn (fun r => χ r * (ρCore t r - ρInfinity)) (Icc 0 rOuter))
    (hρ : ContinuousOn (ρ t) (Icc 0 rEnd)) (hout : ∀ r ≥ rOuter, ρ t r = ρInfinity)
    (hformula : ∀ r, ρ t r = ρInfinity + χ r * (ρCore t r - ρInfinity) +
      (DT - enclosedMass (fun u s => χ s * (ρCore u s - ρInfinity)) t rOuter) * η r) :
    enclosedMass (fun t r => ρ t r - ρInfinity) t rEnd = DT := by
  have hArea : Continuous shellArea := by unfold shellArea; fun_prop
  have hη' : Continuous (fun r => shellArea r * η r) := hArea.mul hη
  have hfirst : (∫ r in (0 : ℝ)..r₀, shellArea r * η r) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0)
      (fun r hr => by rw [hη₀ r ((uIcc_of_le h₀ ▸ hr).2), mul_zero])]
    simp
  have hnorm₀ : (∫ r in (0 : ℝ)..rOuter, shellArea r * η r) = 1 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hη'.intervalIntegrable 0 r₀)
      (hη'.intervalIntegrable r₀ rOuter), hfirst, hnorm, zero_add]
  have hgr : IntervalIntegrable (fun r => shellArea r * (χ r * (ρCore t r - ρInfinity)))
      volume 0 rOuter :=
    (hArea.continuousOn.mul hg).intervalIntegrable_of_Icc (h₀.trans hR)
  have hmass := normalized_mass_correction (D := DT) hgr (hη'.intervalIntegrable 0 rOuter) hnorm₀
  let f (r : ℝ) := shellArea r * (ρ t r - ρInfinity)
  have hf : ContinuousOn f (Icc 0 rEnd) := hArea.continuousOn.mul (hρ.sub continuousOn_const)
  have hwhole : (∫ r in rOuter..rEnd, f r) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0)
      (fun r hr => by simp [f, hout r ((uIcc_of_le hEnd ▸ hr).1)])]
    simp
  have hin : (∫ r in (0 : ℝ)..rOuter, f r) = DT := by
    rw [← hmass]
    apply intervalIntegral.integral_congr
    intro r _
    simp only [f, hformula r, enclosedMass]
    ring
  change (∫ r in (0 : ℝ)..rEnd, f r) = DT
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hf.mono (Icc_subset_Icc_right hEnd)).intervalIntegrable_of_Icc (h₀.trans hR))
    ((hf.mono (Icc_subset_Icc_left (h₀.trans hR))).intervalIntegrable_of_Icc hEnd), hin, hwhole, add_zero]

/-- With the radial velocity written as `k(r)x`, this is its symmetric
velocity gradient at a fixed time. -/
noncomputable def radialStrain (k : ℝ → ℝ) (x : Point) (i j : Fin 3) : ℝ :=
  (spaceDeriv j (fun z => k (radius z.2) * z.2 i) (0, x) +
    spaceDeriv i (fun z => k (radius z.2) * z.2 j) (0, x)) / 2

private theorem strain_action {x : Point} {k : ℝ → ℝ}
    (hx : 0 < radius x) (hk : DifferentiableAt ℝ k (radius x))
    (y : Point) (i : Fin 3) :
    (∑ j, radialStrain k x i j * y j) =
      k (radius x) * y i + (deriv k (radius x) / radius x * x i) * ∑ j, (x j * y j) := by
  have hcomponent (j : Fin 3) : radialStrain k x i j =
      (if i = j then k (radius x) else 0) +
        deriv k (radius x) / radius x * (x i * x j) := by
    unfold radialStrain
    rw [spaceDeriv_radial_component hx hk i j 0, spaceDeriv_radial_component hx hk j i 0]
    by_cases h : i = j
    · subst j
      simp
      ring
    · simp [h, Ne.symm h, div_eq_mul_inv]
      ring
  simp_rw [hcomponent, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The eigenvalue in the radial direction is `v'` and on the tangent
plane it is `v/r`, where the radial speed is `v(r) = r k(r)`. -/
theorem radial_and_tangential_strain {x : Point} {k : ℝ → ℝ}
    (hx : 0 < radius x) (hk : DifferentiableAt ℝ k (radius x)) :
    (∀ i, (∑ j, radialStrain k x i j * x j) =
      deriv (fun r => r * k r) (radius x) * x i) ∧
    (∀ (y : Point), (∑ j, x j * y j) = 0 →
      ∀ i, (∑ j, radialStrain k x i j * y j) = k (radius x) * y i) := by
  constructor
  · intro i
    rw [strain_action hx hk]
    have hsq : (∑ j, x j * x j) = radius x ^ 2 := by
      rw [RadialImplosion.radius_sq]
      simp only [pow_two]
    have hd : HasDerivAt (fun r : ℝ => r * k r)
        (k (radius x) + radius x * deriv k (radius x)) (radius x) := by
      simpa only [id_eq, one_mul, add_comm] using (hasDerivAt_id (radius x)).fun_mul hk.hasDerivAt
    rw [hsq, hd.deriv]
    field_simp [hx.ne']
  · intro y hy i
    rw [strain_action hx hk y i, hy, mul_zero, add_zero]

/-- The radial speed of the constructed solution, measured on the first axis. -/
def Implosion.radialSpeed {θ ρInfinity : ℝ} (S : Implosion θ ρInfinity) (t r : ℝ) : ℝ :=
  S.u (t, r • axis 0) 0

/-- Symmetric spatial gradient of the physical velocity. -/
noncomputable def Implosion.strain {θ ρInfinity : ℝ} (S : Implosion θ ρInfinity)
    (t : ℝ) (x : Point) (i j : Fin 3) : ℝ :=
  (spaceDeriv j (fun z => S.u z i) (t, x) + spaceDeriv i (fun z => S.u z j) (t, x)) / 2

theorem Implosion.strain_eigenvalues {θ ρInfinity t : ℝ} (S : Implosion θ ρInfinity)
    (ht : t ∈ Ico 0 S.T) {x : Point} (hx : 0 < radius x) :
    (∀ i, (∑ j, S.strain t x i j * x j) = deriv (S.radialSpeed t) (radius x) * x i) ∧
    (∀ y : Point, (∑ j, x j * y j) = 0 → ∀ i,
      (∑ j, S.strain t x i j * y j) = S.radialSpeed t (radius x) / radius x * y i) := by
  let v := S.radialSpeed t
  let k (r : ℝ) := v r / r
  let line (r : ℝ) : SpaceTime := (t, r • axis 0)
  have hline : ContDiff ℝ ∞ line := contDiff_const.prodMk (contDiff_id.smul_const _)
  have hmaps : MapsTo line univ (timeStrip S.T) := fun _ _ => ⟨ht, mem_univ _⟩
  have hv : ContDiff ℝ ∞ v :=
    (contDiff_pi.mp (contDiffOn_univ.mp (S.smooth_velocity.comp hline.contDiffOn hmaps))) 0
  have hk : DifferentiableAt ℝ k (radius x) :=
    (hv.differentiable (by simp) (radius x)).div differentiableAt_id hx.ne'
  obtain ⟨G, hG⟩ := S.velocity_radial
  have hpos {r : ℝ} (hr : 0 < r) : k r = G t r := by
    change S.u (line r) 0 / r = _
    rw [hG _ (hmaps (mem_univ r))]
    simp [line, radius_smul, radius_axis_zero, abs_of_pos hr, axis, hr.ne']
  have hderiv (i j : Fin 3) :
      spaceDeriv j (fun z => S.u z i) (t, x) =
      spaceDeriv j (fun z => k (radius z.2) * z.2 i) (0, x) := by
    unfold spaceDeriv
    apply Filter.EventuallyEq.deriv_eq
    have hc : ContinuousAt (fun s : ℝ => radius (x + s • axis j)) 0 :=
      (continuous_radius.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousAt
    have hp : 0 < radius (x + (0 : ℝ) • axis j) := by simpa using hx
    filter_upwards [hc.eventually (eventually_gt_nhds hp)] with s hs
    rw [hG _ ⟨ht, mem_univ _⟩, hpos hs]
    rfl
  have he (i j : Fin 3) : S.strain t x i j = radialStrain k x i j := by
    simp only [Implosion.strain, radialStrain, hderiv]
  have hspeed : (fun r => r * k r) =ᶠ[𝓝 (radius x)] v := by
    filter_upwards [eventually_gt_nhds hx] with r hr
    dsimp [k]
    field_simp
  simp only [he]
  obtain ⟨hrad, htang⟩ := radial_and_tangential_strain hx hk
  exact ⟨fun i => hspeed.deriv_eq ▸ hrad i, htang⟩

private theorem odd_second_derivative_zero {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    (hodd : ∀ x, g (-x) = -g x) : deriv (deriv g) 0 = 0 := by
  have hEven (x : ℝ) : deriv g (-x) = deriv g x := by
    have hl := ((hg.differentiable (by simp) (-x)).hasDerivAt.comp x (hasDerivAt_neg x))
    have hr := (hg.differentiable (by simp) x).hasDerivAt.neg
    have hfun : g ∘ (fun x : ℝ => -x) = fun x => -g x := funext hodd
    rw [hfun] at hl
    have h := hl.unique hr
    simpa using h
  have hs : DifferentiableAt ℝ (deriv g) 0 :=
    ((hg.contDiffAt (x := 0)).derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have hl := hs.hasDerivAt.comp_of_eq (0 : ℝ) (hasDerivAt_neg 0) (by simp)
  have hfun : deriv g ∘ (fun x : ℝ => -x) = deriv g := funext hEven
  rw [hfun] at hl
  linarith [hl.unique hs.hasDerivAt]

private theorem odd_linear_remainder {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    (hodd : ∀ x, g (-x) = -g x) :
    (fun x => g x - deriv g 0 * x) =O[𝓝 0] (fun x => x ^ 3) := by
  have hg₀ : g 0 = 0 := by linarith [show g 0 = -g 0 by simpa only [neg_zero] using hodd 0]
  have hg₂ := odd_second_derivative_zero hg hodd
  have he (x : ℝ) : taylorWithinEval g 3 univ 0 x =
      deriv g 0 * x + ((iteratedDeriv 3 g 0) / 6) * x ^ 3 := by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [taylorCoeffWithin, iteratedDerivWithin_univ, hg₀, hg₂,
      iteratedDeriv_succ, smul_eq_mul]
    ring
  have hr := (taylor_isLittleO_univ hg (x₀ := (0 : ℝ))).isBigO
  simp only [he, sub_zero] at hr
  have hc := (isBigO_refl (fun x : ℝ => x ^ 3) (𝓝 0)).const_mul_left (iteratedDeriv 3 g 0 / 6)
  refine (hr.add hc).congr_left ?_
  intro x
  ring

/-- At each time in the solution strip the error in its physical
linear center velocity is cubic in the Euclidean radius. -/
theorem Implosion.center_velocity_remainder {θ ρInfinity t : ℝ} (S : Implosion θ ρInfinity)
    (ht : t ∈ Ico 0 S.T) :
    (fun x : Point => radius (S.u (t, x) - (centerSlope θ / (S.T - t)) • x))
      =O[𝓝 (0 : Point)] (fun x => radius x ^ 3) := by
  let line (r : ℝ) : SpaceTime := (t, r • axis 0)
  let g (r : ℝ) : ℝ := S.u (line r) 0
  let c := centerSlope θ / (S.T - t)
  have hline : ContDiff ℝ ∞ line := contDiff_const.prodMk (contDiff_id.smul_const _)
  have hmaps : MapsTo line univ (timeStrip S.T) := fun _ _ => ⟨ht, mem_univ _⟩
  have hg : ContDiff ℝ 3 g := by
    have hs := contDiffOn_univ.mp (S.smooth_velocity.comp hline.contDiffOn hmaps)
    exact ((contDiff_pi.mp hs) 0).of_le (by simp)
  obtain ⟨G, hG⟩ := S.velocity_radial
  have hrad (r : ℝ) : g r = G t |r| * r := by
    change S.u (line r) 0 = _
    rw [hG _ (hmaps (mem_univ r))]
    simp [line, radius_smul, radius_axis_zero, axis, mul_comm]
  have hodd (r : ℝ) : g (-r) = -g r := by rw [hrad, hrad, abs_neg, mul_neg]
  have hd : deriv g 0 = c := by
    have h := S.center_gradient t ht 0 0
    simpa [spaceDeriv, g, line, c, axis] using h
  have hr := odd_linear_remainder hg hodd
  rw [hd] at hr
  have hlim : Tendsto radius (𝓝 (0 : Point)) (𝓝 0) := by
    simpa only [radius_zero] using continuous_radius.continuousAt (x := (0 : Point)).tendsto
  have hnorm := (hr.comp_tendsto hlim).norm_left
  apply hnorm.congr_left
  intro x
  have hu := hG (t, x) ⟨ht, mem_univ _⟩
  have he : S.u (t, x) - c • x = (G t (radius x) - c) • x := by
    rw [hu, sub_smul]
  rw [he, radius_smul]
  change ‖g (radius x) - c * radius x‖ = _
  rw [hrad, abs_of_nonneg (radius_nonneg x), ← sub_mul, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (radius_nonneg x)]

end RadialImplosion
