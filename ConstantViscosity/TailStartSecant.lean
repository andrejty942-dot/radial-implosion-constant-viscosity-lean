import ConstantViscosity.TailSecantData
import ConstantViscosity.TailDirectional
import ConstantViscosity.TailPolynomialSmooth
import ConstantViscosity.SecantBounds

open LeanCert.Core Metric RadialImplosion RadialImplosion.Numeric Set
open scoped ContDiff

namespace ConstantViscosity

open TailStartVerification TailSecantVerification

private theorem directionBox_holds {v : Parameter} (hv : ‖v‖ ≤ 1) {s : ℝ}
    (hs : s ∈ Icc (-matchingRadius) matchingRadius) (j : Fin 3) :
    (directionBox j).Holds (fun t => (referenceParameter + t • v) j) s := by
  have hvj : |v j| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm v j).trans hv
  have hrad : (radiusQ : ℝ) = matchingRadius := by norm_num [radiusQ, matchingRadius]
  have hs' : |s| ≤ matchingRadius := abs_le.mpr hs
  have hlin : deriv (fun t : ℝ => (referenceParameter + t • v) j) = fun _ => v j := by
    funext t
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, id_eq, one_mul] using
      (((hasDerivAt_id t).mul_const (v j)).const_add (referenceParameter j)).deriv
  refine ⟨by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop, ?_, ?_, ?_⟩
  · apply diBox'_mem
    rw [referenceTailParameter_eq, hrad]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul]
    exact (mul_le_mul hs' hvj (abs_nonneg _) ((abs_nonneg _).trans hs')).trans_eq (mul_one _)
  · rw [hlin]
    change DI.mem (v j) ⟨-diScale, diScale⟩
    have hscale : (diScale : ℝ) * (2 : ℝ) ^ (-192 : ℤ) = 1 := by norm_num [diScale]
    simpa only [DI.mem, Int.cast_neg, neg_mul, hscale] using (abs_le.mp hvj)
  · change DI.mem (iteratedDeriv 2 (fun t => (referenceParameter + t • v) j) s / 2) DI.zero
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hlin]
    simpa using DI.zero_mem

private theorem curvature_sound {v : Parameter} (hv : ‖v‖ ≤ 1) (j : Fin 3) {s : ℝ}
    (hs : s ∈ Icc (-matchingRadius) matchingRadius) :
    |iteratedDeriv 2 (fun t => polynomialTailStart (referenceParameter + t • v) j) s| ≤
      2 * (curvatureBound j : ℝ) := by
  have h := tailDEndpoint_holds (p := fun t => referenceParameter + t • v)
    (directionBox_holds hv hs 0) (directionBox_holds hv hs 1) (directionBox_holds hv hs 2)
    directionBox_exp_bounds.1 directionBox_exp_bounds.2 j
  have hc := IntervalRat.abs_le_maxAbs (DI.mem_toInterval h.2.2.2)
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
    mul_comm] at hc
  exact hc

private theorem shiftedPoint_mem (j i : Fin 3) (b : Bool) :
    polynomialTailStart (referenceParameter + (directionSign b : ℝ) • Pi.single j 1) i ∈
      pointBox (shiftedParameter j b) i := by
  let q := shiftedParameter j b
  let p (_ : ℝ) : Parameter := fun k => (q k : ℝ)
  have hc := shiftedParameter_exp_bounds j b
  have hh := tailDEndpoint_holds (p := p) (Dir.holds_const (q 0) 0)
    (Dir.holds_const (q 1) 0) (Dir.holds_const (q 2) 0) hc.1 hc.2 i
  have hp : p 0 = referenceParameter + (directionSign b : ℝ) • Pi.single j 1 := by
    ext k
    by_cases h : k = j
    · subst k
      simp [p, q, shiftedParameter, referenceTailParameter_eq]
    · simp [p, q, shiftedParameter, referenceTailParameter_eq, h]
  change _ ∈ pointBox q i
  simpa only [hp, pointBox] using DI.mem_toInterval hh.2.1

attribute [local irreducible] tailPoly tailPoly.loop

private theorem polynomialTailStart_smooth (j : Fin 3) :
    ContDiff ℝ 2 (fun p : Parameter => polynomialTailStart p j) := by
  obtain ⟨hℓ, hψ, hw⟩ := tailPoly_coefficients_smooth
  fin_cases j
  · change ContDiff ℝ 2 (fun p : Parameter => p 1 + rpsEval (tailPoly p 28).1 tailH)
    exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).add (hℓ.eval_const tailH)
  · change ContDiff ℝ 2 (fun p : Parameter => rpsEval (tailPoly p 28).2.1 tailH)
    exact hψ.eval_const tailH
  · change ContDiff ℝ 2 (fun p : Parameter => rpsEval (tailPoly p 28).2.2 tailH / 16)
    exact (hw.eval_const tailH).div_const 16

private theorem polynomialTailStart_line_smooth (i : Fin 3) (v : Parameter) :
    ContDiff ℝ 2 (fun s : ℝ => polynomialTailStart (referenceParameter + s • v) i) := by
  have h : ContDiff ℝ 2 (fun s : ℝ => referenceParameter + s • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  simpa only [Function.comp_def] using (polynomialTailStart_smooth i).comp h

private theorem derivativeBox_mem (i j : Fin 3) :
    deriv (fun s : ℝ => polynomialTailStart (referenceParameter + s • Pi.single j 1) i) 0 ∈
      derivativeBox i j := by
  let a := (secantRadius : ℝ)
  let f (s : ℝ) := polynomialTailStart (referenceParameter + s • Pi.single j 1) i
  have ha : 0 < a := by norm_num [a, secantRadius]
  have har : a ≤ matchingRadius := by norm_num [a, secantRadius, matchingRadius]
  have hv : ‖(Pi.single j (1 : ℝ) : Parameter)‖ ≤ 1 := by simp [Pi.norm_single]
  have hf : ContDiff ℝ 2 f := polynomialTailStart_line_smooth i (Pi.single j 1)
  have hslope := symmetric_secant_error (f := f) ha hf (fun s hs =>
    curvature_sound hv i ⟨(neg_le_neg har).trans hs.1, hs.2.trans har⟩)
  have hval : (f a - f (-a)) / (2 * a) ∈ secantBox i j := by
    have h₁ : f a ∈ pointBox (shiftedParameter j true) i := by
      simpa only [directionSign, Bool.true_eq, ite_true, a, f] using shiftedPoint_mem j i true
    have h₂ : f (-a) ∈ pointBox (shiftedParameter j false) i := by
      simpa only [directionSign, Bool.false_eq_true, ite_false, Rat.cast_neg, a, f] using
        shiftedPoint_mem j i false
    have h := IntervalRat.mem_mul (IntervalRat.mem_singleton (1 / (2 * secantRadius)))
      (IntervalRat.mem_add h₁ (IntervalRat.mem_neg h₂))
    have he : (((1 / (2 * secantRadius) : ℚ)) : ℝ) * (f a + -f (-a)) =
        (f a - f (-a)) / (2 * a) := by
      push_cast
      change (1 / (2 * a)) * (f a + -f (-a)) = _
      ring
    rwa [he] at h
  have herr : |deriv f 0 - (f a - f (-a)) / (2 * a)| ≤ a * |(curvatureBound i : ℝ)| := by
    rw [abs_sub_comm]
    calc
      _ ≤ 2 * (curvatureBound i : ℝ) * a / 2 := hslope
      _ = a * (curvatureBound i : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) ha.le
  have hm := IntervalRat.mem_add hval ((IntervalRat.mem_def _ _).mpr (by
    push_cast
    exact abs_le.mp herr) : deriv f 0 - (f a - f (-a)) / (2 * a) ∈
      (⟨-(secantRadius * |curvatureBound i|), secantRadius * |curvatureBound i|,
        neg_le_self (by unfold secantRadius; positivity)⟩ : IntervalRat))
  have he : (f a - f (-a)) / (2 * a) + (deriv f 0 - (f a - f (-a)) / (2 * a)) = deriv f 0 := by
    ring
  rw [he] at hm
  exact hm

private theorem derivative_along (i : Fin 3) (v : Parameter) :
    deriv (fun s : ℝ => polynomialTailStart (referenceParameter + s • v) i) 0 =
      fderiv ℝ (fun p => polynomialTailStart p i) referenceParameter v := by
  have hl : HasDerivAt (fun s : ℝ => referenceParameter + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add referenceParameter
  have hf := (polynomialTailStart_smooth i).differentiable (by norm_num)
  have h := (hf.differentiableAt (x := referenceParameter)).hasFDerivAt
  have hf₀ : HasFDerivAt (fun p => polynomialTailStart p i)
      (fderiv ℝ (fun p => polynomialTailStart p i) referenceParameter)
      (referenceParameter + (0 : ℝ) • v) := by simpa only [zero_smul, add_zero] using h
  simpa only [Function.comp_def] using (hf₀.comp_hasDerivAt 0 hl).deriv

private theorem parameter_axis_sum (v : Parameter) :
    ∑ j : Fin 3, v j • (Pi.single j (1 : ℝ) : Parameter) = v := by
  ext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne (Ne.symm hj)]
  · simp

private theorem polynomial_linearization_error {δ : Parameter} (hδ : ‖δ‖ ≤ matchingRadius)
    (i : Fin 3) :
    |polynomialTailStart (referenceParameter + δ) i - polynomialTailStart referenceParameter i -
        ∑ j : Fin 3, deriv (fun s : ℝ =>
          polynomialTailStart (referenceParameter + s • Pi.single j 1) i) 0 * δ j| ≤
      matchingRadius ^ 2 * (curvatureBound i : ℝ) := by
  let r := matchingRadius
  let v : Parameter := r⁻¹ • δ
  let f (s : ℝ) := polynomialTailStart (referenceParameter + s • v) i
  let D := fderiv ℝ (fun p => polynomialTailStart p i) referenceParameter
  have hr : 0 < r := by norm_num [r, matchingRadius]
  have hv : ‖v‖ ≤ 1 := by
    change ‖r⁻¹ • δ‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hδ (inv_nonneg.mpr hr.le)).trans_eq (inv_mul_cancel₀ hr.ne')
  have hf : ContDiff ℝ 2 f := polynomialTailStart_line_smooth i v
  have h := parameter_line_quadratic_bound hr hf (fun t ht => curvature_sound hv i ht)
    (x := r) ⟨by linarith, le_rfl⟩
  have hrV : r • v = δ := smul_inv_smul₀ hr.ne' δ
  have hR : f r = polynomialTailStart (referenceParameter + δ) i := by
    change polynomialTailStart (referenceParameter + r • v) i = _
    rw [hrV]
  have h0 : f 0 = polynomialTailStart referenceParameter i := by simp [f]
  have hD : deriv f 0 * r = ∑ j : Fin 3,
      deriv (fun s : ℝ => polynomialTailStart (referenceParameter + s • Pi.single j 1) i) 0 * δ j := by
    rw [show deriv f 0 = D v from derivative_along i v, mul_comm, ← smul_eq_mul, ← map_smul, hrV]
    calc
      D δ = D (∑ j : Fin 3, δ j • (Pi.single j (1 : ℝ) : Parameter)) :=
        congrArg D (parameter_axis_sum δ).symm
      _ = _ := by
        simp only [map_sum, map_smul, smul_eq_mul, derivative_along]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hR, h0, hD] at h
  rw [sub_sub]
  exact h.trans_eq (by ring)

attribute [local irreducible] polynomialTailStart exactTailInput derivativeBox curvatureBound tailReferenceEnclosure

/-- The first far-field row uses checked centered secants, the uniform
quadratic error of the polynomial, and the certified exact-tail remainder. -/
theorem tail_start_defect_secants {δ : Parameter} (hδ : ‖δ‖ ≤ matchingRadius)
    {w : C(Icc (0 : ℝ) tailH, ℝ)} (hw : w ∈ closedBall (tailSeed (referenceParameter + δ)) 1)
    (hd : dist w (tailSeed (referenceParameter + δ)) < 1.43e-18) (i : Fin 3) :
    |exactTailInput (referenceParameter + δ) w i - realVector (ArcKind.tail.reference 0).node i -
        (realMatrix tailTransport.start).mulVec δ i| ≤ (tailTransport.startError i : ℝ) := by
  let p := referenceParameter + δ
  let φ (p : Parameter) := polynomialTailStart p i
  let a := fun j : Fin 3 =>
    deriv (fun s : ℝ => polynomialTailStart (referenceParameter + s • Pi.single j 1) i) 0
  let m := fun j : Fin 3 => (tailTransport.start i j : ℝ)
  let c := ((ArcKind.tail.reference 0).node i : ℝ)
  have hp : p ∈ tailBox := by
    simpa only [tailBox, mem_closedBall, dist_eq_norm, p, add_sub_cancel_left] using hδ
  have hexact : |exactTailInput p w i - φ p| ≤ (tailEndpointError i : ℝ) :=
    exactTailInput_polynomial_error hp hw hd i
  have hquad := polynomial_linearization_error hδ i
  have hval : |φ referenceParameter - c| ≤
      (((tailReferenceEnclosure i).add (IntervalRat.singleton (- (ArcKind.tail.reference 0).node i))).maxAbs : ℝ) := by
    rw [sub_eq_add_neg]
    exact IntervalRat.abs_le_maxAbs (IntervalRat.mem_add (polynomialTailStart_reference_mem i)
      (by simpa only [Rat.cast_neg] using IntervalRat.mem_singleton (- (ArcKind.tail.reference 0).node i)))
  have hcols (j : Fin 3) : |a j - m j| ≤
      (((derivativeBox i j).add (IntervalRat.singleton (-tailTransport.start i j))).maxAbs : ℝ) := by
    rw [sub_eq_add_neg]
    exact IntervalRat.abs_le_maxAbs (IntervalRat.mem_add (derivativeBox_mem i j)
      (by simpa only [Rat.cast_neg] using IntervalRat.mem_singleton (-tailTransport.start i j)))
  have hs : |∑ j : Fin 3, (a j - m j) * δ j| ≤ matchingRadius *
      ∑ j : Fin 3, (((derivativeBox i j).add (IntervalRat.singleton (-tailTransport.start i j))).maxAbs : ℝ) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, mul_comm matchingRadius]
    have h := (norm_le_pi_norm δ j).trans hδ
    rw [Real.norm_eq_abs] at h
    exact mul_le_mul (hcols j) h (abs_nonneg _) ((abs_nonneg _).trans (hcols j))
  have hsplit : exactTailInput p w i - c - (realMatrix tailTransport.start).mulVec δ i =
      ((φ referenceParameter - c) + ∑ j : Fin 3, (a j - m j) * δ j) +
        (φ p - φ referenceParameter - ∑ j : Fin 3, a j * δ j) + (exactTailInput p w i - φ p) := by
    simp only [Matrix.mulVec, dotProduct, realMatrix, m, sub_mul, Finset.sum_sub_distrib]
    ring
  change |exactTailInput p w i - c - (realMatrix tailTransport.start).mulVec δ i| ≤ _
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hval hs)) hquad))
    hexact) |>.trans ?_
  have h : (tailSecantBudget i : ℝ) ≤ (tailTransport.startError i : ℝ) :=
    Rat.cast_le.mpr (tailSecantBudget_checked i)
  simpa only [tailSecantBudget, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_sum,
    show (radiusQ : ℝ) = matchingRadius by norm_num [radiusQ, matchingRadius]] using h

end ConstantViscosity
