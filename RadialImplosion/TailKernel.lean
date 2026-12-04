module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Function MeasureTheory Set

namespace RadialImplosion

noncomputable section

def tailKernel (κ : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  κ * ∫ z in Ioi (0 : ℝ), Real.exp (-κ * z) * g (s / (1 + s * z))

theorem tail_kernel_argument {s h z : ℝ} (hs : s ∈ Icc 0 h) (hz : 0 ≤ z) :
    s / (1 + s * z) ∈ Icc 0 h := by
  have hsz := mul_nonneg hs.1 hz
  exact ⟨div_nonneg hs.1 (by positivity),
    (div_le_self hs.1 (le_add_of_nonneg_right hsz)).trans hs.2⟩

theorem tail_kernel_weight_integral {κ : ℝ} (hκ : 0 < κ) :
    (∫ z in Ioi (0 : ℝ), Real.exp (-κ * z)) = 1 / κ := by
  simpa using integral_exp_mul_Ioi (neg_neg_of_pos hκ) 0

/-- The integral operator in the tail lemma has sup norm at most one. -/
theorem tail_kernel_bound {κ h s bound : ℝ} {g : ℝ → ℝ}
    (hκ : 0 < κ) (hs : s ∈ Icc 0 h) (hg : ∀ x ∈ Icc 0 h, |g x| ≤ bound) :
    |tailKernel κ g s| ≤ bound := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have he : Integrable (fun z : ℝ => Real.exp (-κ * z)) μ :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hκ) 0
  have hb : ∀ᵐ z ∂μ, ‖Real.exp (-κ * z) * g (s / (1 + s * z))‖ ≤
      Real.exp (-κ * z) * bound := by
    have hz : ∀ᵐ z ∂μ, z ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
    filter_upwards [hz] with z hz
    have hcoord := tail_kernel_argument hs (mem_Ioi.mp hz).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hg _ hcoord) (Real.exp_pos _).le
  have hbound := norm_integral_le_of_norm_le (he.mul_const bound) hb
  have hweight : (∫ z, Real.exp (-κ * z) * bound ∂μ) = (1 / κ) * bound := by
    rw [integral_mul_const, tail_kernel_weight_integral hκ]
  rw [tailKernel, abs_mul, abs_of_pos hκ, ← Real.norm_eq_abs]
  calc
    _ ≤ κ * (∫ z, Real.exp (-κ * z) * bound ∂μ) :=
      mul_le_mul_of_nonneg_left hbound hκ.le
    _ = bound := by rw [hweight, ← mul_assoc, mul_one_div_cancel hκ.ne', one_mul]

private theorem tail_integrand_bound {κ s z C : ℝ} {g : ℝ → ℝ}
    (hg : ∀ x, |g x| ≤ C) :
    ‖Real.exp (-κ * z) * g (s / (1 + s * z))‖ ≤ Real.exp (-κ * z) * C := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hg _) (Real.exp_pos _).le

private theorem tail_integrand_measurable {κ s : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    AEStronglyMeasurable (fun z => Real.exp (-κ * z) * g (s / (1 + s * z)))
      (volume.restrict (Ioi (0 : ℝ))) := by
  apply Measurable.aestronglyMeasurable
  exact (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
    (hg.measurable.comp (measurable_const.div
      (measurable_const.add (measurable_const.mul measurable_id))))

private theorem tail_integrand_integrable {κ s C : ℝ} {g : ℝ → ℝ} (hκ : 0 < κ)
    (hg : Continuous g) (hb : ∀ x, |g x| ≤ C) :
    IntegrableOn (fun z => Real.exp (-κ * z) * g (s / (1 + s * z))) (Ioi 0) := by
  have he : IntegrableOn (fun z : ℝ => Real.exp (-κ * z)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hκ) 0
  exact (he.mul_const C).mono' (tail_integrand_measurable hg)
    (ae_of_all _ fun z => tail_integrand_bound (z := z) hb)

theorem tail_kernel_continuousOn {κ h C : ℝ} {g : ℝ → ℝ}
    (hκ : 0 < κ) (hg : Continuous g) (hb : ∀ x, |g x| ≤ C) :
    ContinuousOn (tailKernel κ g) (Icc 0 h) := by
  have he : IntegrableOn (fun z : ℝ => Real.exp (-κ * z)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hκ) 0
  apply ContinuousOn.const_mul
  refine continuousOn_of_dominated (fun _ _ => tail_integrand_measurable hg)
    (fun _ _ => ae_of_all _ fun _ => tail_integrand_bound hb) (he.mul_const C) ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioi (a := (0 : ℝ)))] with z hz
  have hz' : 0 < z := hz
  have hd : ∀ s ∈ Icc (0 : ℝ) h, (1 + s * z) ≠ 0 := fun s hs =>
    (show 0 < 1 + s * z by linarith [mul_nonneg hs.1 hz'.le]).ne'
  have hfrac : ContinuousOn (fun x : ℝ => x / (1 + x * z)) (Icc 0 h) :=
    continuousOn_id.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) hd
  exact (hg.continuousOn.comp hfrac (mapsTo_univ _ _)).const_mul _

/-- The bounded tail inverse on the complete space of continuous functions
on the shooting interval, with the uniform norm. -/
def tailKernelMap {h : ℝ} (hh : 0 ≤ h) {κ : ℝ} (hκ : 0 < κ)
    (g : C(Icc (0 : ℝ) h, ℝ)) : C(Icc (0 : ℝ) h, ℝ) :=
  ⟨fun s => tailKernel κ (g ∘ projIcc 0 h hh) s,
    continuousOn_iff_continuous_domRestrict.mp (tail_kernel_continuousOn hκ
      (g.continuous.comp continuous_projIcc) (C := ‖g‖) (fun _ => by
        rw [← Real.norm_eq_abs]
        exact g.norm_coe_le_norm _))⟩

theorem tailKernelMap_nonexpansive {h : ℝ} (hh : 0 ≤ h) {κ : ℝ} (hκ : 0 < κ)
    (g₁ g₂ : C(Icc (0 : ℝ) h, ℝ)) :
    dist (tailKernelMap hh hκ g₁) (tailKernelMap hh hκ g₂) ≤ dist g₁ g₂ := by
  let g (f : C(Icc (0 : ℝ) h, ℝ)) : ℝ → ℝ := f ∘ projIcc 0 h hh
  have hcont (f : C(Icc (0 : ℝ) h, ℝ)) : Continuous (g f) :=
    f.continuous.comp continuous_projIcc
  have hbound (f : C(Icc (0 : ℝ) h, ℝ)) (x : ℝ) : |g f x| ≤ ‖f‖ := by
    rw [← Real.norm_eq_abs]
    exact f.norm_coe_le_norm _
  apply (ContinuousMap.dist_le dist_nonneg).mpr
  intro s
  rw [Real.dist_eq]
  change |tailKernel κ (g g₁) s - tailKernel κ (g g₂) s| ≤ dist g₁ g₂
  have heq : tailKernel κ (g g₁) s - tailKernel κ (g g₂) s =
      tailKernel κ (g (g₁ - g₂)) s := by
    unfold tailKernel
    rw [← mul_sub, ← integral_sub
      (tail_integrand_integrable (s := (s : ℝ)) hκ (hcont g₁) (hbound g₁))
      (tail_integrand_integrable (s := (s : ℝ)) hκ (hcont g₂) (hbound g₂))]
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    change Real.exp (-κ * z) * g g₁ _ - Real.exp (-κ * z) * g g₂ _ =
      Real.exp (-κ * z) * (g g₁ _ - g g₂ _)
    rw [mul_sub]
  rw [heq, dist_eq_norm]
  exact tail_kernel_bound hκ s.2 fun x _ => hbound (g₁ - g₂) x

/-- In the reciprocal coordinate the tail inverse is an exponential
integrating factor times a primitive with variable lower endpoint. -/
theorem tail_kernel_reciprocal {κ x : ℝ} {g : ℝ → ℝ} (hx : 0 < x) :
    tailKernel κ g x⁻¹ = κ * Real.exp (κ * x) * ∫ y in Ioi x, Real.exp (-κ * y) * g y⁻¹ := by
  let f (y : ℝ) := Real.exp (-κ * y) * g y⁻¹
  have htranslate := (measurePreserving_add_left (volume : Measure ℝ) x).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft x).measurableEmbedding f (Ioi x)
  change (∫ z in (fun z => x + z) ⁻¹' Ioi x, f (x + z)) = ∫ y in Ioi x, f y at htranslate
  have hset : (fun z => x + z) ⁻¹' Ioi x = Ioi 0 := by
    ext z
    simp
  rw [hset] at htranslate
  change tailKernel κ g x⁻¹ = κ * Real.exp (κ * x) * ∫ y in Ioi x, f y
  rw [tailKernel, mul_assoc, ← htranslate]
  apply congrArg (κ * ·)
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  have hz' : 0 < z := hz
  have hcoord : x⁻¹ / (1 + x⁻¹ * z) = (x + z)⁻¹ := by
    field_simp [hx.ne', (add_pos hx hz').ne']
  change Real.exp (-κ * z) * g (x⁻¹ / (1 + x⁻¹ * z)) =
    Real.exp (κ * x) * (Real.exp (-κ * (x + z)) * g (x + z)⁻¹)
  rw [hcoord, ← mul_assoc, ← Real.exp_add, show κ * x + -κ * (x + z) = -κ * z by ring]

/-- The kernel solves the singular linear equation at every positive
coordinate. Its boundedness at zero follows from `tail_kernel_bound`. -/
theorem tail_kernel_hasDerivAt {κ s C : ℝ} {g : ℝ → ℝ} (hκ : 0 < κ) (hs : 0 < s)
    (hg : Continuous g) (hb : ∀ x, |g x| ≤ C) :
    HasDerivAt (tailKernel κ g) (κ / s ^ 2 * (g s - tailKernel κ g s)) s := by
  let f (y : ℝ) := Real.exp (-κ * y) * g y⁻¹
  let F (y : ℝ) := ∫ z in Ioi y, f z
  have hF (y : ℝ) : IntegrableOn f (Ioi y) := by
    have he : IntegrableOn (fun z : ℝ => Real.exp (-κ * z)) (Ioi y) :=
      integrableOn_exp_mul_Ioi (neg_neg_of_pos hκ) y
    apply (he.mul_const C).mono'
    · exact measurable_const.mul measurable_id |>.exp |>.mul (hg.measurable.comp measurable_inv) |>.aestronglyMeasurable
    · apply ae_of_all
      intro z
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hb _) (Real.exp_pos _).le
  let x := s⁻¹
  have hx : 0 < x := inv_pos.mpr hs
  have hce : Continuous (fun y : ℝ => Real.exp (-κ * y)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hfc : ContinuousAt f x := hce.continuousAt.mul
    (hg.continuousAt.comp (continuousAt_inv₀ hx.ne'))
  have hInt : HasDerivAt F (-f x) x := by
    have hfmeas : Measurable f :=
      (measurable_const.mul measurable_id).exp.mul (hg.measurable.comp measurable_inv)
    have hint := intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_iff_integrableOn_Ioc_of_le le_rfl |>.mpr
        (show IntegrableOn f (Ioc x x) by simp))
      hfmeas.stronglyMeasurable.stronglyMeasurableAtFilter hfc
    apply (hint.const_sub (F x)).congr_of_eventuallyEq
    filter_upwards with y
    change F y = F x - ∫ z in x..y, f z
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hF x) (hF y)]
    ring
  have hExp : HasDerivAt (fun y => Real.exp (κ * y)) (Real.exp (κ * x) * κ) x := by
    simpa using ((hasDerivAt_id x).const_mul κ).exp
  have hEq (y : ℝ) (hy : 0 < y) : tailKernel κ g y⁻¹ = κ * Real.exp (κ * y) * F y :=
    tail_kernel_reciprocal hy
  have hDer : HasDerivAt (fun y => κ * Real.exp (κ * y) * F y)
      (κ * (tailKernel κ g x⁻¹ - g x⁻¹)) x := by
    convert (hExp.const_mul κ).mul hInt using 1
    rw [hEq x hx]
    change κ * (κ * Real.exp (κ * x) * F x - g x⁻¹) =
      κ * (Real.exp (κ * x) * κ) * F x + κ * Real.exp (κ * x) * -f x
    unfold f
    have hexp : Real.exp (κ * x) * Real.exp (-κ * x) = 1 := by
      rw [← Real.exp_add, show κ * x + -κ * x = 0 by ring, Real.exp_zero]
    linear_combination (κ * g x⁻¹) * hexp
  have hcomp := hDer.comp s (hasDerivAt_inv hs.ne')
  have hlocal : tailKernel κ g =ᶠ[nhds s] (fun y => κ * Real.exp (κ * y⁻¹) * F y⁻¹) := by
    filter_upwards [eventually_gt_nhds hs] with y hy
    have he := hEq y⁻¹ (inv_pos.mpr hy)
    rwa [inv_inv] at he
  apply (hcomp.congr_of_eventuallyEq hlocal).congr_deriv
  dsimp [x]
  rw [inv_inv]
  ring

/-- A residual bound at the seed and a contraction bound on its closed ball
give a bounded continuous solution of the tail integral equation. -/
theorem exists_tailKernel_fixedPoint {h : ℝ} (hh : 0 ≤ h) {κ : ℝ} (hκ : 0 < κ)
    (H : C(Icc (0 : ℝ) h, ℝ) → C(Icc (0 : ℝ) h, ℝ))
    (seed : C(Icc (0 : ℝ) h, ℝ)) {R δ : ℝ} {q : NNReal}
    (hR : 0 ≤ R) (hq : q < 1)
    (hH : LipschitzOnWith q H (Metric.closedBall seed R))
    (hδ : dist (tailKernelMap hh hκ (H seed)) seed ≤ δ)
    (hball : (q : ℝ) * R + δ ≤ R) :
    ∃! w, (tailKernelMap hh hκ (H w) = w) ∧ w ∈ Metric.closedBall seed R ∧
      dist w seed ≤ δ / (1 - (q : ℝ)) := by
  let f w := tailKernelMap hh hκ (H w)
  let S := Metric.closedBall seed R
  have hseed : seed ∈ S := Metric.mem_closedBall_self hR
  have hdist {v w} (hv : v ∈ S) (hw : w ∈ S) : dist (f v) (f w) ≤ (q : ℝ) * dist v w :=
    (tailKernelMap_nonexpansive hh hκ (H v) (H w)).trans (hH.dist_le_mul v hv w hw)
  have hmaps : MapsTo f S S := by
    intro w hw
    calc
      dist (f w) seed ≤ dist (f w) (f seed) + dist (f seed) seed := dist_triangle _ _ _
      _ ≤ (q : ℝ) * R + δ := add_le_add
        ((hdist hw hseed).trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hw) q.2)) hδ
      _ ≤ R := hball
  have hcomplete : IsComplete S := Metric.isClosed_closedBall.isComplete
  let _ : CompleteSpace S := hcomplete.completeSpace_coe
  let _ : Nonempty S := ⟨⟨seed, hseed⟩⟩
  let fOn (v : S) : S := ⟨f v.1, hmaps v.2⟩
  have hcontract : ContractingWith q fOn := ⟨hq,
    LipschitzWith.of_dist_le_mul fun v w => hdist v.2 w.2⟩
  let w := hcontract.fixedPoint
  have hfix : IsFixedPt fOn w := hcontract.fixedPoint_isFixedPt
  have hδ' : dist w.1 seed ≤ δ / (1 - (q : ℝ)) := by
    rw [dist_comm w.1 seed]
    refine (hcontract.dist_le_of_fixedPoint (⟨seed, hseed⟩ : S) hfix).trans ?_
    apply div_le_div_of_nonneg_right _ hcontract.one_sub_K_pos.le
    change dist seed (f seed) ≤ δ
    rwa [dist_comm]
  refine ⟨w.1, ⟨congrArg Subtype.val hfix.eq, w.2, hδ'⟩, fun v hv => ?_⟩
  have hvfix : IsFixedPt fOn (⟨v, hv.2.1⟩ : S) := by
    apply Subtype.ext
    exact hv.1
  exact congrArg Subtype.val (hcontract.fixedPoint_unique' hvfix hfix)

/-- The fixed point satisfies the differential equation on the open
shooting interval. Projection only serves to evaluate total functions. -/
theorem tailKernel_fixedPoint_hasDerivAt {h : ℝ} (hh : 0 ≤ h) {κ s : ℝ} (hκ : 0 < κ)
    {g w : C(Icc (0 : ℝ) h, ℝ)} (hw : tailKernelMap hh hκ g = w) (hs : s ∈ Ioo 0 h) :
    HasDerivAt (w ∘ projIcc 0 h hh)
      (κ / s ^ 2 * (g (projIcc 0 h hh s) - w (projIcc 0 h hh s))) s := by
  have he (x : ℝ) (hx : x ∈ Icc (0 : ℝ) h) :
      (w ∘ projIcc 0 h hh) x = tailKernel κ (g ∘ projIcc 0 h hh) x := by
    rw [Function.comp_apply, projIcc_of_mem hh hx, ← hw] <;> rfl
  have hlocal : (w ∘ projIcc 0 h hh) =ᶠ[nhds s] tailKernel κ (g ∘ projIcc 0 h hh) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
    exact he x ⟨hx.1.le, hx.2.le⟩
  have hbound (x : ℝ) : |(g ∘ projIcc 0 h hh) x| ≤ ‖g‖ := by
    rw [← Real.norm_eq_abs]
    exact g.norm_coe_le_norm _
  have hvalue : tailKernel κ (g ∘ projIcc 0 h hh) s = w (projIcc 0 h hh s) :=
    (he s ⟨hs.1.le, hs.2.le⟩).symm
  have hd := (tail_kernel_hasDerivAt hκ hs.1 (g.continuous.comp continuous_projIcc)
    hbound).congr_of_eventuallyEq hlocal
  simpa only [Function.comp_apply, hvalue] using hd

end

end RadialImplosion
