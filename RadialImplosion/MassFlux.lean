module

public import RadialImplosion.Statement
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace RadialImplosion

noncomputable section

def shellArea (r : ℝ) : ℝ := 4 * Real.pi * r ^ 2

def velocityFromMass (ρ Mt : ℝ → ℝ) (r : ℝ) : ℝ :=
  -Mt r / (shellArea r * ρ r)

theorem shellArea_pos {r : ℝ} (hr : 0 < r) : 0 < shellArea r := by
  unfold shellArea
  have := Real.pi_pos
  positivity

theorem corrected_flux {ρ Mt : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hρ : 0 < ρ r) :
    shellArea r * ρ r * velocityFromMass ρ Mt r = -Mt r := by
  unfold velocityFromMass
  have hd : shellArea r * ρ r ≠ 0 := ne_of_gt (mul_pos (shellArea_pos hr) hρ)
  rw [mul_div, mul_comm (shellArea r * ρ r), mul_div_cancel_right₀ _ hd]

/-- Differentiating the prescribed mass flux in radius yields the weighted
continuity equation. The equation at the center is handled by smoothness. -/
theorem continuity_from_mass_derivative {ρ ρt Mt : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hρ : ContinuousAt ρ r) (hpos : 0 < ρ r)
    (hMt : HasDerivAt Mt (shellArea r * ρt r) r) :
    shellArea r * ρt r +
      deriv (fun y => shellArea y * ρ y * velocityFromMass ρ Mt y) r = 0 := by
  have hposNear : ∀ᶠ y in nhds r, 0 < ρ y := hρ.eventually (eventually_gt_nhds hpos)
  have hflux : (fun y => -Mt y) =ᶠ[nhds r]
      (fun y => shellArea y * ρ y * velocityFromMass ρ Mt y) := by
    filter_upwards [eventually_gt_nhds hr, hposNear] with y hy hρy
    exact (corrected_flux hy hρy).symm
  rw [(hMt.neg.congr_of_eventuallyEq hflux.symm).deriv]
  ring

theorem continuity_from_integrated_rate {ρ ρt : ℝ → ℝ} {r₀ r : ℝ}
    (hr : 0 < r) (hρ : ContinuousAt ρ r) (hpos : 0 < ρ r)
    (hR : Continuous fun y => shellArea y * ρt y) :
    let Mt := fun y => ∫ s in r₀..y, shellArea s * ρt s
    shellArea r * ρt r +
      deriv (fun y => shellArea y * ρ y * velocityFromMass ρ Mt y) r = 0 := by
  have hInt : IntervalIntegrable (fun y => shellArea y * ρt y) volume r₀ r :=
    hR.intervalIntegrable r₀ r
  exact continuity_from_mass_derivative hr hρ hpos
    (intervalIntegral.integral_hasDerivAt_right hInt
      hR.stronglyMeasurable.stronglyMeasurableAtFilter hR.continuousAt)

/-- Formula (4.4) evaluated from a positive-radius sphere, with its
incoming core flux prescribed at the anchor. -/
def anchoredMassRate (ρt : ℝ → ℝ) (r₀ coreFlux r : ℝ) : ℝ :=
  -coreFlux + ∫ s in r₀..r, shellArea s * ρt s

theorem continuity_from_anchored_rate {ρ ρt : ℝ → ℝ} {r₀ coreFlux r : ℝ}
    (hr : 0 < r) (hρ : ContinuousAt ρ r) (hpos : 0 < ρ r)
    (hR : Continuous fun s => shellArea s * ρt s) :
    shellArea r * ρt r + deriv (fun y => shellArea y * ρ y *
      velocityFromMass ρ (anchoredMassRate ρt r₀ coreFlux) y) r = 0 := by
  have hInt := intervalIntegral.integral_hasDerivAt_right (hR.intervalIntegrable r₀ r)
    hR.stronglyMeasurable.stronglyMeasurableAtFilter hR.continuousAt
  exact continuity_from_mass_derivative hr hρ hpos (hInt.const_add (-coreFlux))

/-- At radii where the core still supplies the density rate, the anchored
integral reproduces the core radial flux. -/
theorem anchoredMassRate_eq_neg_flux {ρt flux : ℝ → ℝ} {r₀ r : ℝ}
    (hR : Continuous fun s => shellArea s * ρt s)
    (hflux : ∀ s ∈ uIcc r₀ r, HasDerivAt flux (-(shellArea s * ρt s)) s) :
    anchoredMassRate ρt r₀ (flux r₀) r = -flux r := by
  have hd (s : ℝ) (hs : s ∈ uIcc r₀ r) :
      HasDerivAt (fun y => -flux y) (shellArea s * ρt s) s := by
    simpa only [zero_sub, neg_neg] using (hflux s hs).const_sub 0
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hR.intervalIntegrable r₀ r)
  unfold anchoredMassRate
  rw [hi]
  ring

/-- Cancellation of the total mass rate at the outer radius makes the
prescribed velocity vanish on the constant exterior. -/
theorem anchoredMassRate_zero_exterior {ρt : ℝ → ℝ} {r₀ coreFlux rOut r : ℝ}
    (hr : rOut ≤ r) (hR : Continuous fun s => shellArea s * ρt s)
    (hout : ∀ s ≥ rOut, ρt s = 0)
    (hbalance : anchoredMassRate ρt r₀ coreFlux rOut = 0) :
    anchoredMassRate ρt r₀ coreFlux r = 0 := by
  have hi : (∫ s in rOut..r, shellArea s * ρt s) = 0 := by
    calc
      _ = ∫ _s in rOut..r, (0 : ℝ) := intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le hr] at hs
        rw [hout s hs.1, mul_zero]
      _ = _ := by simp
  have hcat := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hR.intervalIntegrable r₀ rOut)
    (hR.intervalIntegrable rOut r)
  unfold anchoredMassRate at hbalance ⊢
  rw [← hcat, hi, add_zero, hbalance]

/-- The cutoff flux determines the mass correction without evaluating
any integral through the singular center at the collapse time. -/
theorem anchoredMassRate_cutoff {ρt flux χ : ℝ → ℝ} {r₀ rOut : ℝ}
    (hχ₀ : χ r₀ = 1) (hχR : χ rOut = 0)
    (hχ : Differentiable ℝ χ) (hχ' : Continuous (deriv χ))
    (hρt : Continuous ρt) (hfluxCont : Continuous flux)
    (hflux : ∀ s ∈ uIcc r₀ rOut, HasDerivAt flux (-(shellArea s * ρt s)) s) :
    anchoredMassRate (fun s => χ s * ρt s) r₀ (flux r₀) rOut =
      ∫ s in r₀..rOut, deriv χ s * flux s := by
  have hArea : Continuous shellArea := by unfold shellArea; fun_prop
  have hbase : Continuous (fun s => shellArea s * (χ s * ρt s)) := hArea.mul (hχ.continuous.mul hρt)
  have hrhs : Continuous (fun s => deriv χ s * flux s) := hχ'.mul hfluxCont
  have hd (s : ℝ) (hs : s ∈ uIcc r₀ rOut) :
      HasDerivAt (fun y => χ y * flux y)
        (deriv χ s * flux s - shellArea s * (χ s * ρt s)) s := by
    exact (((hχ s).hasDerivAt).mul (hflux s hs)).congr_deriv (by ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hrhs.sub hbase).intervalIntegrable r₀ rOut)
  rw [intervalIntegral.integral_sub (hrhs.intervalIntegrable r₀ rOut)
    (hbase.intervalIntegrable r₀ rOut), hχ₀, hχR, one_mul, zero_mul, zero_sub] at hint
  unfold anchoredMassRate
  linarith

theorem anchoredMassRate_corrected {ρt η : ℝ → ℝ} {r₀ coreFlux rOut : ℝ}
    (hbase : Continuous (fun s => shellArea s * ρt s))
    (hbump : Continuous (fun s => shellArea s * η s))
    (hnorm : (∫ s in r₀..rOut, shellArea s * η s) = 1) :
    anchoredMassRate (fun s => ρt s - anchoredMassRate ρt r₀ coreFlux rOut * η s)
      r₀ coreFlux rOut = 0 := by
  let rate := anchoredMassRate ρt r₀ coreFlux rOut
  have heq : (fun s => shellArea s * (ρt s - rate * η s)) =
      fun s => shellArea s * ρt s - rate * (shellArea s * η s) := by
    funext s
    ring
  have hbmul : Continuous (fun s => rate * (shellArea s * η s)) := continuous_const.mul hbump
  change (-coreFlux + ∫ s in r₀..rOut, shellArea s * (ρt s - rate * η s)) = 0
  rw [heq, intervalIntegral.integral_sub (hbase.intervalIntegrable r₀ rOut)
      (hbmul.intervalIntegrable r₀ rOut),
    intervalIntegral.integral_const_mul, hnorm, mul_one]
  dsimp [rate, anchoredMassRate]
  ring

/-- The density adjustment vanishes at collapse and cancels the rate of
the uncorrected mass. -/
def massCorrection (rate : ℝ → ℝ) (T t : ℝ) : ℝ := -(∫ s in T..t, rate s)

theorem massCorrection_hasDerivAt {rate : ℝ → ℝ} {T t : ℝ} (h : Continuous rate) :
    HasDerivAt (massCorrection rate T) (-rate t) t := by
  have hd : HasDerivAt (fun u => ∫ s in T..u, rate s) (rate t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (h.intervalIntegrable T t) h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  exact hd.fun_neg

theorem massCorrection_contDiffOn {rate : ℝ → ℝ} {T : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (h : Continuous rate) (hsmooth : ContDiffOn ℝ ∞ rate I) :
    ContDiffOn ℝ ∞ (massCorrection rate T) I := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen hI]
  refine ⟨fun _ _ => (massCorrection_hasDerivAt h).differentiableAt.differentiableWithinAt, ?_⟩
  exact hsmooth.neg.congr fun _ _ => (massCorrection_hasDerivAt h).deriv

theorem massCorrection_small_uniformly {rate η : ℝ → ℝ} {T C ρInfinity : ℝ}
    (h : Continuous rate) (hC : 0 ≤ C) (hη : ∀ r, |η r| ≤ C) (hInf : 0 < ρInfinity) :
    ∀ᶠ t in 𝓝 T, ∀ r, |massCorrection rate T t * η r| < ρInfinity := by
  have hzero : massCorrection rate T T = 0 := by simp [massCorrection]
  have hden : 0 < C + 1 := by linarith
  have hlocal := (massCorrection_hasDerivAt (T := T) (t := T) h).continuousAt.abs.eventually
    (eventually_lt_nhds (show |massCorrection rate T T| < ρInfinity / (C + 1) by
      rw [hzero, abs_zero]; exact div_pos hInf hden))
  filter_upwards [hlocal] with t ht r
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left ((hη r).trans (by linarith)) (abs_nonneg _)).trans_lt
    ((lt_div_iff₀ hden).mp ht)

/-- The constructed speed agrees with the input speed whenever its flux
equals minus the time derivative of enclosed mass. -/
theorem velocity_eq_of_same_flux {ρ Mt : ℝ → ℝ} {r v : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ r) (hflux : shellArea r * ρ r * v = -Mt r) :
    velocityFromMass ρ Mt r = v := by
  apply mul_left_cancel₀ (ne_of_gt (mul_pos (shellArea_pos hr) hρ))
  exact (corrected_flux hr hρ).trans hflux.symm

theorem corrected_density_pos {ρInfinity ρCore χ η shift : ℝ} (hInfinity : 0 < ρInfinity)
    (hcore : 0 < ρCore) (hχ : 0 ≤ χ) (hχ' : χ ≤ 1) (hdisjoint : χ * η = 0)
    (hsmall : abs (shift * η) < ρInfinity) :
    0 < ρInfinity + χ * (ρCore - ρInfinity) + shift * η := by
  rcases mul_eq_zero.mp hdisjoint with hzero | hzero
  · have hh := (abs_lt.mp hsmall).1
    simp [hzero]
    linarith
  · simp only [hzero, mul_zero, add_zero]
    by_cases hχ0 : χ = 0
    · simpa [hχ0] using hInfinity
    · have hχc := mul_pos (lt_of_le_of_ne hχ (Ne.symm hχ0)) hcore
      have hBackground := mul_nonneg (sub_nonneg.mpr hχ') hInfinity.le
      nlinarith

theorem massCorrection_eq_mass_difference {rate D : ℝ → ℝ} {T t : ℝ}
    (hrate : Continuous rate)
    (hD : ∀ s ∈ uIcc T t, HasDerivAt D (rate s) s) :
    massCorrection rate T t = D T - D t := by
  unfold massCorrection
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hrate.intervalIntegrable T t)]
  ring

def densityFromMassCorrection (ρInfinity : ℝ) (χ η : ℝ → ℝ)
    (ρCore : ℝ → ℝ → ℝ) (rate : ℝ → ℝ) (T t r : ℝ) : ℝ :=
  ρInfinity + χ r * (ρCore t r - ρInfinity) + massCorrection rate T t * η r

theorem densityFromMassCorrection_hasDerivAt {ρInfinity T t r ρCoreTime : ℝ}
    {χ η rate : ℝ → ℝ} {ρCore : ℝ → ℝ → ℝ}
    (hρ : HasDerivAt (fun u => ρCore u r) ρCoreTime t)
    (hRate : Continuous rate) :
    HasDerivAt (fun u => densityFromMassCorrection ρInfinity χ η ρCore rate T u r)
      (χ r * ρCoreTime - rate t * η r) t := by
  unfold densityFromMassCorrection
  simpa only [sub_eq_add_neg, neg_mul] using
    (((hρ.sub_const ρInfinity).const_mul (χ r)).const_add ρInfinity).fun_add
      ((massCorrection_hasDerivAt (T := T) (t := t) hRate).mul_const (η r))

theorem densityFromMassCorrection_contDiffOn {ρInfinity T : ℝ}
    {χ η rate : ℝ → ℝ} {ρCore : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {I : Set ℝ}
    (hCore : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => ρCore z.1 z.2) U)
    (hχ : ContDiff ℝ ∞ χ) (hη : ContDiff ℝ ∞ η)
    (hI : IsOpen I) (hTime : MapsTo Prod.fst U I)
    (hRate : Continuous rate) (hRateSmooth : ContDiffOn ℝ ∞ rate I) :
    ContDiffOn ℝ ∞
      (fun z : ℝ × ℝ => densityFromMassCorrection ρInfinity χ η ρCore rate T z.1 z.2) U := by
  have hShift : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => massCorrection rate T z.1) U :=
    (massCorrection_contDiffOn hI hRate hRateSmooth).comp contDiff_fst.contDiffOn hTime
  exact (contDiffOn_const.add ((hχ.comp contDiff_snd).contDiffOn.mul
    (hCore.sub contDiffOn_const))).add (hShift.mul (hη.comp contDiff_snd).contDiffOn)

/-- The density correction and the recovery of the velocity from the
enclosed mass in the published proof. The core mass equation is assumed
at a fixed time, and the correction and its time derivative are those
of the normalized exterior bump. -/
theorem mass_localization_from_enclosed_mass
    {ρInfinity shift r₀ rInner rOuter : ℝ}
    {ρCore ρCoreTime vCore χ η : ℝ → ℝ}
    (hInfinity : 0 < ρInfinity) (h₀ : 0 < r₀)
    (hAnchor : r₀ ≤ rInner) (hRadii : rInner ≤ rOuter)
    (hCore : ∀ r > 0, 0 < ρCore r) (hρ : Continuous ρCore)
    (hρt : Continuous ρCoreTime) (hv : Continuous vCore)
    (hχ : Differentiable ℝ χ) (hχ' : Continuous (deriv χ)) (hη : Continuous η)
    (hχRange : ∀ r, χ r ∈ Icc (0 : ℝ) 1)
    (hInner : ∀ r ≤ rInner, χ r = 1 ∧ η r = 0)
    (hOuter : ∀ r ≥ rOuter, χ r = 0 ∧ η r = 0)
    (hDisjoint : ∀ r, χ r * η r = 0)
    (hSmall : ∀ r, |shift * η r| < ρInfinity)
    (hNorm : (∫ s in r₀..rOuter, shellArea s * η s) = 1)
    (hMass : ∀ r > 0, HasDerivAt
      (fun s => shellArea s * (ρCore s * vCore s))
      (-(shellArea r * ρCoreTime r)) r) :
    let coreFlux := fun r => shellArea r * (ρCore r * vCore r)
    let rate := ∫ s in r₀..rOuter, deriv χ s * coreFlux s
    let ρ := fun r => ρInfinity + χ r * (ρCore r - ρInfinity) + shift * η r
    let ρt := fun r => χ r * ρCoreTime r - rate * η r
    let Mt := anchoredMassRate ρt r₀ (coreFlux r₀)
    let v := velocityFromMass ρ Mt
    ∀ r > 0,
      0 < ρ r ∧
        shellArea r * ρt r + deriv (fun s => shellArea s * ρ s * v s) r = 0 ∧
        (r ≤ rInner → ρ r = ρCore r ∧ v r = vCore r) ∧
        (rOuter ≤ r → ρ r = ρInfinity ∧ v r = 0) := by
  dsimp only
  let coreFlux := fun r => shellArea r * (ρCore r * vCore r)
  let rate := ∫ s in r₀..rOuter, deriv χ s * coreFlux s
  let ρ := fun r => ρInfinity + χ r * (ρCore r - ρInfinity) + shift * η r
  let baseRate := fun r => χ r * ρCoreTime r
  let ρt := fun r => baseRate r - rate * η r
  let Mt := anchoredMassRate ρt r₀ (coreFlux r₀)
  let v := velocityFromMass ρ Mt
  have hArea : Continuous shellArea := by unfold shellArea; fun_prop
  have hFlux : Continuous coreFlux := hArea.mul (hρ.mul hv)
  have hBase : Continuous baseRate := hχ.continuous.mul hρt
  have hDensity : Continuous ρ :=
    (continuous_const.add (hχ.continuous.mul (hρ.sub continuous_const))).add
      (continuous_const.mul hη)
  have hTime : Continuous ρt := hBase.sub (continuous_const.mul hη)
  have hPositive (r : ℝ) (hr : 0 < r) : 0 < ρ r :=
    corrected_density_pos hInfinity (hCore r hr) (hχRange r).1 (hχRange r).2
      (hDisjoint r) (hSmall r)
  have hRate : anchoredMassRate baseRate r₀ (coreFlux r₀) rOuter = rate := by
    apply anchoredMassRate_cutoff (hInner r₀ hAnchor).1 (hOuter rOuter le_rfl).1
      hχ hχ' hρt hFlux
    intro s hs
    rw [uIcc_of_le (hAnchor.trans hRadii)] at hs
    exact hMass s (h₀.trans_le hs.1)
  have hExteriorBalance : Mt rOuter = 0 := by
    change anchoredMassRate (fun s => baseRate s - rate * η s) r₀ (coreFlux r₀) rOuter = 0
    rw [← hRate]
    exact anchoredMassRate_corrected (hArea.mul hBase) (hArea.mul hη) hNorm
  have hTimeOutside (r : ℝ) (hr : rOuter ≤ r) : ρt r = 0 := by
    simp [ρt, baseRate, (hOuter r hr).1, (hOuter r hr).2]
  have hInterval {r s : ℝ} (hr : 0 < r) (hs : s ∈ uIcc r₀ r) :
      0 < s ∧ (r ≤ rInner → s ≤ rInner) := by
    by_cases h : r₀ ≤ r
    · rw [uIcc_of_le h] at hs
      exact ⟨h₀.trans_le hs.1, fun hi => hs.2.trans hi⟩
    · rw [uIcc_comm, uIcc_of_le (le_of_not_ge h)] at hs
      exact ⟨hr.trans_le hs.1, fun _ => hs.2.trans hAnchor⟩
  intro r hr
  change 0 < ρ r ∧ shellArea r * ρt r +
    deriv (fun s => shellArea s * ρ s * v s) r = 0 ∧
    (r ≤ rInner → ρ r = ρCore r ∧ v r = vCore r) ∧
    (rOuter ≤ r → ρ r = ρInfinity ∧ v r = 0)
  refine ⟨hPositive r hr, continuity_from_anchored_rate hr hDensity.continuousAt
    (hPositive r hr) (hArea.mul hTime), ?_, ?_⟩
  · intro hi
    obtain ⟨hc, he⟩ := hInner r hi
    have hρr : ρ r = ρCore r := by simp [ρ, hc, he]
    have hIntegral : (∫ s in r₀..r, shellArea s * ρt s) =
        ∫ s in r₀..r, shellArea s * ρCoreTime s := by
      apply intervalIntegral.integral_congr
      intro s hs
      obtain ⟨hc', he'⟩ := hInner s ((hInterval hr hs).2 hi)
      simp [ρt, baseRate, hc', he']
    have hMt : Mt r = -coreFlux r := by
      calc
        Mt r = anchoredMassRate ρCoreTime r₀ (coreFlux r₀) r := by
          simp only [Mt, anchoredMassRate, hIntegral]
        _ = -coreFlux r := anchoredMassRate_eq_neg_flux (hArea.mul hρt)
          (fun s hs => hMass s (hInterval hr hs).1)
    refine ⟨hρr, ?_⟩
    change -Mt r / (shellArea r * ρ r) = vCore r
    rw [hMt, hρr, neg_neg, div_eq_iff (mul_ne_zero (shellArea_pos hr).ne' (hCore r hr).ne')]
    unfold coreFlux
    ring
  · intro ho
    obtain ⟨hc, he⟩ := hOuter r ho
    have hMt : Mt r = 0 :=
      anchoredMassRate_zero_exterior ho (hArea.mul hTime) hTimeOutside hExteriorBalance
    exact ⟨by simp [ρ, hc, he], by simp [v, velocityFromMass, hMt]⟩

end

end RadialImplosion
