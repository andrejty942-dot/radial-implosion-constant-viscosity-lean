import ConstantViscosity.StepJacobianData
import ConstantViscosity.StepFlowSmoothness
import ConstantViscosity.MatchingCalculus

open Filter LeanCert.Core MeasureTheory Metric RadialImplosion Set
open RadialImplosion.Numeric hiding State
open scoped ContDiff Topology

namespace ConstantViscosity

private theorem stepWideJets_sound (k : ArcKind) (i : Fin k.count)
    {x z : ℝ × State} (hx : x ∈ stepInput k i) (hz : z ∈ stepInput k i)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {T : IntervalRat} (hT : scaledTime k i u ∈ T)
    {B : StateBox} (hX : stepCurve k i x u ∈ boxSet B) (hZ : stepCurve k i z u ∈ boxSet B)
    {n : ℕ} {J : AffineStateJets 4} (hJ : stepWideJets k T B n = some J) (j : Fin 3)
    (l : ℕ) (hl : l ≤ n) :
    (AffineJet.read (J j) l).Encloses
      (timeCoefficient (Icc 0 1) u (fun t => stepCurve k i x t j) l)
      (timeCoefficient (Icc 0 1) u (fun t => stepCurve k i z t j) l)
      (flowDisplacement (z.1 - x.1) (stepCurve k i z u - stepCurve k i x u)) := by
  have hcurve (a : ℝ × State) (ha : a ∈ stepInput k i) (m : Fin 3) :
      expressionSafe (fun t => flowRealInputs a.1 (Real.log matchS)
        (flowStepTime (k.nodeTime i) k.step t) (stepCurve k i a t)) (Icc 0 1) (fieldExpr k m) := by
    simp only [shortFlowRealInputs_eq, flowStepTime]
    exact fieldExpr_safe_on (k := k) (i := i) (fun _ _ => ha.1)
      (fun _ ht => scaledTime_mem k i ht) (stepCurve_spec k i ha).2.1 m
  exact shortFlowTubeJets_sound (t := k.nodeTime i) hu hT (mem_roundJetInterval matchLog_mem)
    hx.1 hz.1 hX hZ (stepCurve_spec k i hx).2.2.1 (stepCurve_spec k i hz).2.2.1
    (hcurve x hx) (hcurve z hz) (stepCurve_spec k i hx).2.2.2 (stepCurve_spec k i hz).2.2.2
    hJ j l hl

private theorem stepInputTaylor_sound (k : ArcKind) (i : Fin k.count)
    {x z : ℝ × State} (hx : x ∈ stepInput k i) (hz : z ∈ stepInput k i) {n : ℕ}
    {J : AffineStateJets 4} (hJ : stepInputTaylor k i n = some J) (j : Fin 3) :
    (statePolynomial J n j).Encloses
      (shortFlowPolynomial (stepCurve k i x) n j) (shortFlowPolynomial (stepCurve k i z) n j)
      (flowDisplacement (z.1 - x.1) (z.2 - x.2)) := by
  apply statePolynomial_sound (y := stepCurve k i x) (z := stepCurve k i z) ?_ j
  intro m l hl
  have ht : scaledTime k i 0 ∈ IntervalRat.singleton (k.nodeTime i) := by
    simpa [scaledTime] using IntervalRat.mem_singleton (k.nodeTime i)
  have hX := (stepCurve_spec k i hx).1
  have hZ := (stepCurve_spec k i hz).1
  have h := stepWideJets_sound k i hx hz (by norm_num : (0 : ℝ) ∈ Icc 0 1) ht
    (hX.symm ▸ hx.2) (hZ.symm ▸ hz.2) hJ m l hl
  simpa only [hX, hZ] using h

private noncomputable def stepRemainder (k : ArcKind) (i : Fin k.count)
    (n : ℕ) (x : ℝ × State) (j : Fin 3) : ℝ :=
  stepCurve k i x 1 j - shortFlowPolynomial (stepCurve k i x) n j

/-- Variation of the integral remainder, with separate constants for the
input state and the viscosity. The weight in the integral has mass one. -/
private theorem stepRemainder_variation (k : ArcKind) (i : Fin k.count) (n : ℕ)
    {F : ShortFlowFieldBounds} (hF : stepJacobianField k i = some F)
    {J : AffineStateJets 4} (hJ : stepTubeTaylor k i (n + 1) = some J)
    {x z : ℝ × State} (hx : x ∈ stepInput k i) (hz : z ∈ stepInput k i) (j : Fin 3) :
    let C := AffineJet.read (J j) (n + 1)
    |stepRemainder k i n z j - stepRemainder k i n x j| ≤
      (stateVariationCap F C : ℝ) * ‖z.2 - x.2‖ +
        (parameterVariationCap F C : ℝ) * |z.1 - x.1| := by
  intro C
  obtain ⟨L, B, hL, hB, hLip, hPert⟩ := stepSlope_lipschitz k i hF
  unfold stepRemainder shortFlowPolynomial
  apply short_flow_remainder_difference_le n
    (((contDiffOn_pi.mp (stepCurve_spec k i hx).2.2.1) j).of_le (by simp))
    (((contDiffOn_pi.mp (stepCurve_spec k i hz).2.2.1) j).of_le (by simp))
  intro u hu
  have hC := stepWideJets_sound k i hx hz hu (scaledTime_mem k i hu)
    ((stepCurve_spec k i hx).2.1 hu) ((stepCurve_spec k i hz).2.1 hu) hJ j (n + 1) le_rfl
  have hdist := stepCurve_dist_bounds hLip hPert hz hx hu
  rw [dist_eq_norm, dist_eq_norm, Real.dist_eq, hL, hB] at hdist
  have hU : Real.exp (F.state : ℝ) ≤
      ((expIntervalRounded (IntervalRat.singleton F.state)).hi : ℝ) :=
    (mem_expIntervalRounded (IntervalRat.mem_singleton F.state)).2
  have hnonneg : 0 ≤ (shortFlowStateSlope C : ℝ) := by
    apply Rat.cast_nonneg.mpr
    exact Finset.sum_nonneg fun m _ => (abs_nonneg _).trans (le_max_left _ _)
  have hbase : 0 ≤ ‖z.2 - x.2‖ + (F.parameter : ℝ) * |z.1 - x.1| := by
    rw [← hB]
    positivity
  refine (shortFlowCoefficient_sub_le hC).trans ?_
  calc
    _ ≤ (shortFlowStateSlope C : ℝ) *
        (((expIntervalRounded (IntervalRat.singleton F.state)).hi : ℝ) *
          (‖z.2 - x.2‖ + (F.parameter : ℝ) * |z.1 - x.1|)) +
          ((C.slope 0).maxAbs : ℝ) * |z.1 - x.1| :=
      add_le_add
        (mul_le_mul_of_nonneg_left (hdist.trans (mul_le_mul_of_nonneg_right hU hbase)) hnonneg) le_rfl
    _ = _ := by
      simp only [stateVariationCap, parameterVariationCap, Rat.cast_add, Rat.cast_mul]
      ring

private theorem mem_sumIntervals {A : Fin 3 → IntervalRat} {f : Fin 3 → ℝ}
    (h : ∀ j, f j ∈ A j) : (∑ j, f j) ∈ sumIntervals A := by
  rw [Fin.sum_univ_three, add_assoc]
  exact IntervalRat.mem_add (h 0) (IntervalRat.mem_add (h 1) (h 2))

private theorem mem_scaleInterval {q : ℚ} {A : IntervalRat} {x : ℝ} (h : x ∈ A) :
    (q : ℝ) * x ∈ scaleInterval q A :=
  IntervalRat.mem_mul (IntervalRat.mem_singleton q) h

private noncomputable def stepBasis (l : Fin 4) : ℝ × State :=
  Fin.cases (1, 0) (fun j => (0, Pi.single j 1)) l

private theorem stepDisplacement_axis (x : ℝ × State) (t : ℝ) (l : Fin 4) :
    let z := x + t • stepBasis l
    flowDisplacement (z.1 - x.1) (z.2 - x.2) = Pi.single l t := by
  have hs (j : Fin 3) : t • (Pi.single j (1 : ℝ) : State) = Pi.single j t := by
    ext m
    by_cases hm : m = j <;> simp [hm, Pi.single_eq_of_ne]
  refine Fin.cases ?_ (fun j => ?_) l
  · intro z
    funext m
    refine Fin.cases ?_ (fun a => ?_) m
    · simp [z, stepBasis, flowDisplacement, Prod.fst_add]
    · simp [z, stepBasis, flowDisplacement, Prod.snd_add]
  · intro z
    funext m
    refine Fin.cases ?_ (fun a => ?_) m
    · simp [z, stepBasis, flowDisplacement, Prod.fst_add]
    · by_cases ha : a = j <;>
        simp [z, stepBasis, flowDisplacement, Prod.snd_add, hs, ha,
          Pi.single_eq_of_ne]

private theorem stepRemainder_axis (k : ArcKind) (i : Fin k.count) (n : ℕ)
    {F : ShortFlowFieldBounds} (hF : stepJacobianField k i = some F)
    {R : AffineStateJets 4} (hR : stepTubeTaylor k i (n + 1) = some R)
    {x : ℝ × State} (hx : x ∈ stepInput k i) {t : ℝ} {l : Fin 4}
    (hz : x + t • stepBasis l ∈ stepInput k i) (j : Fin 3) :
    let C := AffineJet.read (R j) (n + 1)
    |stepRemainder k i n (x + t • stepBasis l) j - stepRemainder k i n x j| ≤
      (Fin.cases (parameterVariationCap F C) (fun _ => stateVariationCap F C) l : ℚ) * |t| := by
  intro C
  revert hz
  refine Fin.cases ?_ (fun m => ?_) l
  · intro hz
    simpa [stepBasis, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] using
      stepRemainder_variation k i n hF hR hx hz j
  · intro hz
    have hm : ‖(Pi.single m (1 : ℝ) : State)‖ = 1 := by
      rw [Pi.norm_single]
      simp
    simpa [stepBasis, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, norm_smul,
      Real.norm_eq_abs, hm] using stepRemainder_variation k i n hF hR hx hz j

private theorem stepJacobian_secant (k : ArcKind) (i : Fin k.count) (n : ℕ)
    {F : ShortFlowFieldBounds} (hF : stepJacobianField k i = some F)
    {J R : AffineStateJets 4} (hJ : stepInputTaylor k i n = some J)
    (hR : stepTubeTaylor k i (n + 1) = some R)
    {x : ℝ × State} (hx : x ∈ stepInput k i) {t : ℝ} (ht : t ≠ 0) (l : Fin 4)
    (hz : x + t • stepBasis l ∈ stepInput k i) (j : Fin 3) :
    slope (fun u => stepCurve k i (x + u • stepBasis l) 1 j) 0 t ∈ jacobianEntry J R F n j l := by
  let z := x + t • stepBasis l
  let C := AffineJet.read (R j) (n + 1)
  let cap : ℚ := Fin.cases (parameterVariationCap F C) (fun _ => stateVariationCap F C) l
  let f (z : ℝ × State) := stepCurve k i z 1 j
  let p (z : ℝ × State) := shortFlowPolynomial (stepCurve k i z) n j
  let r (z : ℝ × State) := stepRemainder k i n z j
  have hp := stepInputTaylor_sound k i hx hz hJ j
  rw [stepDisplacement_axis x t l] at hp
  obtain ⟨_, _, d, hd, he⟩ := hp
  have hpoly : p z - p x = d l * t := by
    rw [he, Finset.sum_eq_single l]
    · simp
    · intro m _ hm
      simp [Pi.single_eq_of_ne hm]
    · simp
  have hRr := stepRemainder_axis k i n hF hR hx hz j
  have hrem : (r z - r x) / t ∈ symmetricInterval cap := by
    rw [IntervalRat.mem_def, symmetricInterval, Rat.cast_neg, Rat.cast_abs, ← abs_le,
      abs_div, div_le_iff₀ (abs_pos.mpr ht)]
    exact hRr.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
  have hs : slope (fun u => stepCurve k i (x + u • stepBasis l) 1 j) 0 t =
      d l + (r z - r x) / t := by
    simp only [slope_def_field, sub_zero, zero_smul, add_zero]
    change (f z - f x) / t = _
    have h : f z - f x = (p z - p x) + (r z - r x) := by dsimp [r, stepRemainder, f, p]; ring
    rw [h, add_div, hpoly, mul_div_cancel_right₀ _ ht]
  rw [hs]
  exact IntervalRat.mem_add (hd l) hrem

private theorem stepInput_convex (k : ArcKind) (i : Fin k.count) :
    Convex ℝ (stepInput k i) :=
  (convex_Icc _ _).prod (convex_pi fun _ _ => convex_Icc _ _)

private theorem stepInput_interior_nonempty (k : ArcKind) (i : Fin k.count) :
    (interior (stepInput k i)).Nonempty := by
  have h : (0.5387308100335 : ℝ) ∈ interior parameterBox.toSet := by
    change (0.5387308100335 : ℝ) ∈ interior (Icc (0.5387308000335 : ℝ) 0.5387308200335)
    rw [interior_Icc]
    norm_num
  rw [stepInput, interior_prod_eq]
  obtain ⟨y, hy⟩ := stepInitial_interior_nonempty k i
  exact ⟨(0.5387308100335, y), h, hy⟩

private theorem stepInput_uniqueDiff (k : ArcKind) (i : Fin k.count) :
    UniqueDiffOn ℝ (stepInput k i) :=
  uniqueDiffOn_convex (stepInput_convex k i) (stepInput_interior_nonempty k i)

private theorem stepEndpoint_smooth {k : ArcKind} {i : Fin k.count} (h : StepFieldBounds k i) :
    ContDiffOn ℝ 1 (fun x => stepCurve k i x 1) (stepInput k i) :=
  (stepCurve_smooth_parameters h ⟨1, by norm_num⟩).of_le (by simp)

/-- Every checked interval contains the corresponding entry of the
Jacobian of the exact step on its input box. -/
private theorem stepJacobianEntry_mem (k : ArcKind) (i : Fin k.count) (n : ℕ)
    (hfield : StepFieldBounds k i) {F : ShortFlowFieldBounds} (hF : stepJacobianField k i = some F)
    {J R : AffineStateJets 4} (hJ : stepInputTaylor k i n = some J)
    (hR : stepTubeTaylor k i (n + 1) = some R)
    {x : ℝ × State} (hx : x ∈ stepInput k i) (j : Fin 3) (l : Fin 4) :
    fderivWithin ℝ (fun z => stepCurve k i z 1) (stepInput k i) x (stepBasis l) j ∈
      jacobianEntry J R F n j l := by
  let S := stepInput k i
  let f (z : ℝ × State) := stepCurve k i z 1
  let G (z : ℝ × State) := fderivWithin ℝ f S z (stepBasis l) j
  let I := jacobianEntry J R F n j l
  have hC : ContDiffOn ℝ 1 f S := stepEndpoint_smooth hfield
  have hI : ∀ z ∈ interior S, G z ∈ I := by
    intro z hz
    have hzn : S ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp hz
    let b := stepBasis l
    let p (u : ℝ) := z + u • b
    have hp : HasDerivAt p b 0 := by
      simpa [p] using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add z
    have hder := (hC.differentiableOn (by simp) _ (interior_subset hz)).hasFDerivWithinAt
    have h := hder.hasFDerivAt hzn
    have hbase : p 0 = z := by simp [p]
    have h' : HasFDerivAt f (fderivWithin ℝ f S z) (p 0) := by
      simpa only [hbase] using h
    have hpath : HasDerivAt (fun u => f (p u)) (fderivWithin ℝ f S z b) 0 := by
      simpa only [Function.comp_def] using h'.comp_hasDerivAt 0 hp
    let π : State →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hd : HasDerivAt (fun u => f (p u) j) (G z) 0 := π.hasFDerivAt.comp_hasDerivAt 0 hpath
    have hnear : ∀ᶠ u in 𝓝 (0 : ℝ), p u ∈ S := hp.continuousAt.eventually (hbase ▸ hzn)
    rw [IntervalRat.mem_def]
    apply isClosed_Icc.mem_of_tendsto hd.tendsto_slope_zero
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with t ht htS
    have hb := (IntervalRat.mem_def _ I).mp
      (stepJacobian_secant k i n hF hJ hR (interior_subset hz) ht l htS j)
    apply Set.mem_Icc.mpr
    simpa only [p, b, f, slope, vsub_eq_sub, sub_zero, zero_add] using hb
  have hclos : x ∈ closure (interior S) := by
    rw [(stepInput_convex k i).closure_interior_eq_closure_of_nonempty_interior
      (stepInput_interior_nonempty k i)]
    exact subset_closure hx
  let : NeBot (𝓝[interior S] x) := mem_closure_iff_nhdsWithin_neBot.mp hclos
  have hcon := hC.continuousOn_fderivWithin (stepInput_uniqueDiff k i) le_rfl
  have hG : ContinuousOn G S :=
    (continuous_apply j).comp_continuousOn ((ContinuousLinearMap.apply ℝ State (stepBasis l)).continuous.comp_continuousOn hcon)
  rw [IntervalRat.mem_def]
  apply isClosed_Icc.mem_of_tendsto ((hG x hx).mono interior_subset)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (IntervalRat.mem_def _ I).mp (hI z hz)

private theorem stepBasis_expansion (d : ℝ × State) :
    (∑ l : Fin 4, (flowDisplacement d.1 d.2 l) • stepBasis l) = d := by
  rw [Fin.sum_univ_succ]
  apply Prod.ext
  · simp [stepBasis, flowDisplacement, Prod.fst_add, Prod.fst_sum]
  · ext j
    have h : (∑ m : Fin 3, d.2 m * (Pi.single m (1 : ℝ) : State) j) = d.2 j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro m _ hm
        simp [Pi.single_eq_of_ne (Ne.symm hm)]
      · simp
    simpa [stepBasis, flowDisplacement, Prod.snd_add, Prod.snd_sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using h

private theorem apply_stepBasis (D : (ℝ × State) →L[ℝ] State) (d : ℝ × State) (j : Fin 3) :
    D d j = ∑ l : Fin 4, D (stepBasis l) j * flowDisplacement d.1 d.2 l := by
  conv_lhs => rw [← stepBasis_expansion d]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private noncomputable def matrixCLM (Q : RatMatrix) : State →L[ℝ] State :=
  (realMatrix Q).toLin'.toContinuousLinearMap

private theorem matrixCLM_apply (Q : RatMatrix) (v : State) :
    matrixCLM Q v = (realMatrix Q).mulVec v := rfl

private noncomputable def frameLift (Q : RatMatrix) : (ℝ × State) →L[ℝ] ℝ × State :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (matrixCLM Q)

private theorem frameLift_apply (Q : RatMatrix) (x : ℝ × State) :
    frameLift Q x = (x.1, (realMatrix Q).mulVec x.2) := rfl

private theorem framedJacobianEntry_mem {D : (ℝ × State) →L[ℝ] State}
    {A : Fin 3 → Fin 4 → IntervalRat} (hA : ∀ j l, D (stepBasis l) j ∈ A j l)
    (Q W : RatMatrix) (j : Fin 3) (l : Fin 4) :
    (matrixCLM W (D (frameLift Q (stepBasis l)))) j ∈ framedJacobianEntry A Q W j l := by
  change (∑ i : Fin 3, (W j i : ℝ) * D (frameLift Q (stepBasis l)) i) ∈ _
  apply mem_sumIntervals
  intro i
  apply mem_scaleInterval
  refine Fin.cases ?_ (fun m => ?_) l
  · have h : frameLift Q (stepBasis 0) = stepBasis 0 := by
      simp [stepBasis, frameLift_apply]
    rw [h]
    exact hA i 0
  · have h : frameLift Q (stepBasis m.succ) = (0, fun h => (Q h m : ℝ)) := by
      rw [stepBasis, Fin.cases_succ, frameLift_apply]
      refine Prod.ext rfl (funext fun k => ?_)
      simp [Matrix.mulVec_single, realMatrix]
    rw [h, apply_stepBasis, Fin.sum_univ_succ]
    simp only [flowDisplacement, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
    apply mem_sumIntervals
    intro k
    rw [mul_comm]
    exact mem_scaleInterval (hA i k.succ)

private theorem stepTubeRemainder_value (k : ArcKind) (i : Fin k.count) (n : ℕ)
    {x : ℝ × State} (hx : x ∈ stepInput k i)
    {R : AffineStateJets 4} (hR : stepTubeTaylor k i (n + 1) = some R) (j : Fin 3) :
    stepRemainder k i n x j ∈ (AffineJet.read (R j) (n + 1)).value := by
  unfold stepRemainder shortFlowPolynomial
  apply taylorRemainder_mem n _ (((contDiffOn_pi.mp (stepCurve_spec k i hx).2.2.1) j).of_le (by simp))
  intro u hu
  have h := Ioo_subset_Icc_self hu
  exact (stepWideJets_sound k i hx hx h (scaledTime_mem k i h)
    ((stepCurve_spec k i hx).2.1 h) ((stepCurve_spec k i hx).2.1 h) hR j (n + 1) le_rfl).2.1

private theorem stepNominal_mem (k : ArcKind) (i : Fin k.count) (n : ℕ)
    {N : StateJets} (hN : stepJacobianNominal k i n = some N)
    {R : AffineStateJets 4} (hR : stepTubeTaylor k i (n + 1) = some R) (j : Fin 3) :
    stepCurve k i (nominalStepInput k i) 1 j ∈ nominalBox N R n j := by
  let x := nominalStepInput k i
  let y := stepCurve k i x
  have hx := nominalStepInput_mem k i
  have he : x.1 ∈ IntervalRat.singleton referenceEpsilon := by
    rw [show x.1 = (referenceEpsilon : ℝ) from referenceEpsilon_eq.symm]
    exact IntervalRat.mem_singleton referenceEpsilon
  have hB : x.2 ∈ boxSet (fun j => IntervalRat.singleton ((k.reference i).node j)) := by
    intro l _
    exact IntervalRat.mem_singleton _
  have hpoly := stepPolynomial_mem k i hx he hB hN j
  have h := IntervalRat.mem_add hpoly (stepTubeRemainder_value k i n hx hR j)
  change shortFlowPolynomial y n j + (y 1 j - shortFlowPolynomial y n j) ∈
    nominalBox N R n j at h
  rwa [add_sub_cancel] at h

private theorem framedNominal_mem (k : ArcKind) (i : Fin k.count) (n : ℕ)
    {N : StateJets} (hN : stepJacobianNominal k i n = some N)
    {R : AffineStateJets 4} (hR : stepTubeTaylor k i (n + 1) = some R)
    (W : RatMatrix) (target : RatState) (j : Fin 3) :
    (matrixCLM W (stepCurve k i (nominalStepInput k i) 1 - realVector target)) j ∈
      framedNominalBox W target N R n j := by
  change (∑ l : Fin 3, (W j l : ℝ) * (stepCurve k i (nominalStepInput k i) 1 l - (target l : ℝ))) ∈ _
  apply mem_sumIntervals
  intro l
  apply mem_scaleInterval
  exact IntervalRat.mem_add (stepNominal_mem k i n hN hR l)
    (by simpa only [Rat.cast_neg] using IntervalRat.mem_singleton (-target l))

private theorem framed_increment_error (k : ArcKind) (i : Fin k.count) (n : ℕ)
    (hfield : StepFieldBounds k i) {F : ShortFlowFieldBounds} (hF : stepJacobianField k i = some F)
    {J R : AffineStateJets 4} (hJ : stepInputTaylor k i n = some J)
    (hR : stepTubeTaylor k i (n + 1) = some R)
    {δ : Parameter} {v : State} (hδ : ‖δ‖ ≤ matchingRadius) (hv : ‖v‖ ≤ matchingRadius)
    (W : RatMatrix) (j : Fin 3) (a : Fin 4 → ℚ) :
    let Q := (k.reference i).frame
    let A := jacobianEntry J R F n
    let f (z : ℝ × State) := (matrixCLM W (stepCurve k i z 1)) j
    let δ' := flowDisplacement (δ 0) v
    |f (displacedStepInput k i δ v) - f (nominalStepInput k i) -
        ∑ l, (a l : ℝ) * δ' l| ≤
      matchingRadius * ∑ l, (derivativeError (framedJacobianEntry A Q W j l) (a l) : ℝ) := by
  intro Q A f δ'
  let S := stepInput k i
  let x := nominalStepInput k i
  let d := frameLift Q (δ 0, v)
  let L : ℝ := ∑ l, (a l : ℝ) * δ' l
  let cap : ℝ := matchingRadius * ∑ l, (derivativeError (framedJacobianEntry A Q W j l) (a l) : ℝ)
  let π := (ContinuousLinearMap.proj j : State →L[ℝ] ℝ).comp (matrixCLM W)
  have hx := nominalStepInput_mem k i
  have hx' := displacedStepInput_mem k i hδ hv
  have hxd : x + d = displacedStepInput k i δ v := by
    rw [show d = (δ 0, (realMatrix Q).mulVec v) from frameLift_apply Q _]
    rfl
  have hseg : MapsTo (fun s : ℝ => x + s • d) (Icc 0 1) S := by
    intro s hs
    exact (stepInput_convex k i).add_smul_mem hx (hxd.symm ▸ hx') hs
  have hU := stepInput_uniqueDiff k i
  have hf₀ := stepEndpoint_smooth hfield
  have hf : ContDiffOn ℝ 1 f S := π.contDiff.comp_contDiffOn hf₀
  let G (s : ℝ) := fderivWithin ℝ f S (x + s • d) d
  have hh : ContinuousOn G (Icc (0 : ℝ) 1) := by
    apply (ContinuousLinearMap.apply ℝ ℝ d).continuous.comp_continuousOn
    apply (hf.continuousOn_fderivWithin hU le_rfl).comp _ hseg
    exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hd (l : Fin 4) : |δ' l| ≤ matchingRadius := by
    refine Fin.cases ?_ (fun m => ?_) l
    · simpa only [δ', flowDisplacement, Fin.cases_zero, Real.norm_eq_abs] using
        (norm_le_pi_norm δ 0).trans hδ
    · simpa only [δ', flowDisplacement, Fin.cases_succ, Real.norm_eq_abs] using
        (norm_le_pi_norm v m).trans hv
  have hbound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : |G s - L| ≤ cap := by
    let z := x + s • d
    have hz : z ∈ S := hseg hs
    let D := fderivWithin ℝ (fun y => stepCurve k i y 1) S z
    let WDF := (matrixCLM W).comp (D.comp (frameLift Q))
    have he : fderivWithin ℝ f S z = π.comp D := by
      exact (π.hasFDerivAt.comp_hasFDerivWithinAt z
        (hf₀.differentiableOn (by simp) _ hz).hasFDerivWithinAt).fderivWithin (hU z hz)
    have hG : G s = ∑ l : Fin 4, WDF (stepBasis l) j * δ' l := by
      change fderivWithin ℝ f S z d = _
      rw [he]
      exact apply_stepBasis WDF (δ 0, v) j
    have hW (l : Fin 4) :
        |WDF (stepBasis l) j - (a l : ℝ)| ≤
          (derivativeError (framedJacobianEntry A Q W j l) (a l) : ℝ) := by
      have h := framedJacobianEntry_mem (D := D) (A := A)
        (fun m l => stepJacobianEntry_mem k i n hfield hF hJ hR hz m l) Q W j l
      exact IntervalRat.abs_le_maxAbs (IntervalRat.mem_add h (by
        simpa only [Rat.cast_neg] using IntervalRat.mem_singleton (-a l)))
    dsimp only [L, cap]
    rw [hG, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro l _
    rw [← sub_mul, abs_mul, mul_comm matchingRadius]
    exact mul_le_mul (hW l) (hd l) (abs_nonneg _) ((abs_nonneg _).trans (hW l))
  have hFTC := finite_increments_on_segment hU hf hseg
  have he : f (displacedStepInput k i δ v) - f (nominalStepInput k i) - L =
      ∫ s in (0 : ℝ)..1, (G s - L) := by
    rw [← hxd, hFTC, intervalIntegral.integral_sub (hh.intervalIntegrable_of_Icc zero_le_one)
      intervalIntegrable_const, intervalIntegral.integral_const]
    simp [G, S]
  rw [he, ← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (f := fun s => G s - L) (C := cap) (by
      intro s hs
      rw [Real.norm_eq_abs]
      rw [uIoc_of_le zero_le_one] at hs
      exact hbound s (Ioc_subset_Icc_self hs))
  simpa only [sub_zero, abs_one, mul_one, one_mul] using h

/-- The framed short-flow row satisfies its certified defect bound by
integrating the checked exact Jacobian along the input segment. -/
theorem stepJacobianDefect_sound (k : ArcKind) (i : Fin k.count) (row : TransportRow) (n : ℕ)
    (hcheck : checkStepJacobian k i row n = true) {δ : Parameter} {v : State}
    (hδ : ‖δ‖ ≤ matchingRadius) (hv : ‖v‖ ≤ matchingRadius) (j : Fin 3) :
    let next := k.reference i.succ
    let out := stepCurve k i (displacedStepInput k i δ v) 1
    |(next.frameEquiv (k.reference_det_ne i.succ)).symm (out - realVector next.node) j -
        (realMatrix row.state).mulVec v j - (realMatrix row.parameter).mulVec δ j| ≤
      (row.localError j : ℝ) := by
  have hSome : ∃ K, stepJacobianBounds k i row n = some K := by
    cases h : stepJacobianBounds k i row n with
    | none => simp [checkStepJacobian, h] at hcheck
    | some K => exact ⟨K, rfl⟩
  obtain ⟨K, hK₀⟩ := hSome
  obtain ⟨F, hF, hK⟩ := Option.bind_eq_some_iff.mp hK₀
  have hFlt : F.state < 1 := by
    by_contra hf
    simp [hf] at hK
  simp only [hFlt, ite_true] at hK
  obtain ⟨N, hN, hK⟩ := Option.bind_eq_some_iff.mp hK
  obtain ⟨J, hJ, hK⟩ := Option.bind_eq_some_iff.mp hK
  obtain ⟨R, hR, hK⟩ := Option.bind_eq_some_iff.mp hK
  change some (stepJacobianBudget k i row n F N J R) = some K at hK
  have hK' := Option.some.inj hK
  have ht := List.all_eq_true.mp (show (List.finRange 3).all (fun j =>
      decide (stepJacobianBudget k i row n F N J R j ≤ row.localError j) &&
      decide (row.parameter j 1 = 0 ∧ row.parameter j 2 = 0)) = true by
    simpa only [checkStepJacobian, hK₀, Option.any_some, hK'] using hcheck) j (List.mem_finRange j)
  have hcols : row.parameter j 1 = 0 ∧ row.parameter j 2 = 0 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp ht).2
  let next := k.reference i.succ
  let W := frameInverse next.frame
  let p := nominalStepInput k i
  let z := displacedStepInput k i δ v
  let f (x : ℝ × State) := matrixCLM W (stepCurve k i x 1) j
  have hL : (∑ l, (rowSlope row j l : ℝ) * flowDisplacement (δ 0) v l) =
      (realMatrix row.state).mulVec v j + (realMatrix row.parameter).mulVec δ j := by
    rw [Fin.sum_univ_succ]
    simp [rowSlope, flowDisplacement, Matrix.mulVec, dotProduct, realMatrix, Fin.sum_univ_three,
      hcols.1, hcols.2, add_comm]
  have hnom := IntervalRat.abs_le_maxAbs (framedNominal_mem k i n hN hR W next.node j)
  have hField : StepFieldBounds k i := by
    obtain ⟨L, B, hL, _, hLip, hPert⟩ := stepSlope_lipschitz k i hF
    refine ⟨L, B, ?_, hLip, hPert⟩
    change (L : ℝ) < 1
    rw [hL]
    exact_mod_cast hFlt
  have hinc := framed_increment_error k i n hField hF hJ hR hδ hv W j (rowSlope row j)
  change |f z - f p - ∑ l, (rowSlope row j l : ℝ) * flowDisplacement (δ 0) v l| ≤ _ at hinc
  rw [hL] at hinc
  change |(next.frameEquiv _).symm (stepCurve k i z 1 - realVector next.node) j - _ - _| ≤ _
  rw [← frameInverse_apply]
  have he : (realMatrix W).mulVec (stepCurve k i z 1 - realVector next.node) j -
      (realMatrix row.state).mulVec v j - (realMatrix row.parameter).mulVec δ j =
    (matrixCLM W (stepCurve k i p 1 - realVector next.node)) j +
      (f z - f p - ((realMatrix row.state).mulVec v j + (realMatrix row.parameter).mulVec δ j)) := by
    simp only [← matrixCLM_apply, W, f, map_sub, Pi.sub_apply]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add hnom hinc).trans ?_)
  have htest : stepJacobianBudget k i row n F N J R j ≤ row.localError j :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
  simpa only [stepJacobianBudget, Rat.cast_add, Rat.cast_mul, Rat.cast_sum,
    show (((1 / 100000000 : ℚ)) : ℝ) = matchingRadius by norm_num [matchingRadius]] using
      (Rat.cast_le.mpr htest : (stepJacobianBudget k i row n F N J R j : ℝ) ≤ (row.localError j : ℝ))

theorem arcStepBounds_of_jacobians (k : ArcKind) (input : Parameter → State)
    (U : ArcTransportInput) (n : ℕ) (hcheck : ∀ i : Fin k.count, checkStepJacobian k i (U.row i) n = true) :
    ArcStepBounds (canonicalArc k input) U := by
  intro δ v hδ hv i j
  have h := stepJacobianDefect_sound k i (U.row i) n (hcheck i) hδ ((norm_le_pi_norm v i.castSucc).trans hv) j
  rw [canonicalArc_node]
  exact h

end ConstantViscosity
