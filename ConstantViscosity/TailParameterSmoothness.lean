import ConstantViscosity.FixedPointSmoothness
import ConstantViscosity.TailFullInterval
import ConstantViscosity.TailSmoothMap
import Mathlib.Analysis.Calculus.Deriv.Prod

open Filter MeasureTheory Metric RadialImplosion Set
open scoped ContDiff Topology NNReal

namespace ConstantViscosity

noncomputable section

private theorem frozenTailMap_contracts {p : Parameter} (hp : p ∈ tailBox) :
    LipschitzOnWith 0.24 (fun u => frozenTailMap (tailStiffnessModel_pos hp) (p, u))
      (closedBall (tailSeed p) 1) := by
  letI : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
  have hb : 0 < b 0 := by norm_num [b_zero]
  have hd : (0 : ℝ) < 0.9069 := by norm_num
  have hD (u : TailFunctions) (hu : u ∈ closedBall (tailSeed p) 1) (s : ℝ) (hs : s ∈ Icc 0 tailH) :
      0.9069 ≤ tailMassDenominator 0 (tailArcSpeed tailH_pos.le (p 2) u) s :=
    (tailTube_denominator hp hu hs).le
  let N := tailNonlinearOperator (logA := p 1) tailH_pos.le hb hd (tailSeed p) hD
  have hN : LipschitzOnWith 0.24 N (closedBall (tailSeed p) 1) := by
    apply tailNonlinearOperator_lipschitz tailH_pos.le hb (by norm_num [beta_zero]) hd
      (Lw := 0.18) (Lψ := 2.3) (Lℓ := 12) (by norm_num) (by norm_num) (tailSeed p) hD
    · intro u hu v hv s hs
      exact tailTube_force hp hu hv hs
    · norm_num [tailH, beta_zero, b_zero]
  have he (v : TailFunctions) (hv : v ∈ closedBall (tailSeed p) 1) :
      frozenTailSource (tailStiffnessModel p) (p, v) = N v := by
    rw [show N v = _ from tailNonlinearOperator_eq_map tailH_pos.le hb hd hD hv]
    ext s
    have hκ : tailStiffness 0 (p 1) ≠ 0 := (tailStiffness_pos hb.ne').ne'
    rw [frozenTailSource_apply _ hp hv, tailNonlinearMap_apply, tailStiffnessModel_eq hp,
      div_self hκ, one_mul, add_sub_cancel]
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  simp only [frozenTailMap, tailKernelLinear_eq, he u hu, he v hv]
  exact (tailKernelMap_nonexpansive tailH_pos.le (tailStiffnessModel_pos hp) _ _).trans
    (hN.dist_le_mul u hu v hv)

private theorem closedTailProfiles_in_ball {w : Parameter → TailFunctions}
    (h : ClosedTailProfiles w) {p : Parameter} (hp : p ∈ tailBox) :
    w p ∈ closedBall (tailSeed p) 1 :=
  mem_closedBall.2 ((h p hp).1.le.trans (by norm_num))

private theorem frozenTailMap_exact_fixed {w : Parameter → TailFunctions}
    (h : ClosedTailProfiles w) {p : Parameter} (hp : p ∈ tailBox)
    {κ : ℝ} (hκ : 0 < κ) : frozenTailMap hκ (p, w p) = w p := by
  letI : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
  let W := tailExtend (w p)
  let D := Icc (0 : ℝ) tailH
  let W' := derivWithin W D
  let ψ := tailArcSpeed tailH_pos.le (p 2) (w p)
  let P := tailLogDensity 0 (p 1) ψ
  let Z := reconstructedTailState tailH_pos.le 0 (p 1) (p 2) (w p)
  let N := tailNonlinearValue tailH_pos.le 0 (p 1) (p 2) (w p)
  let g := frozenTailSource κ (p, w p)
  obtain ⟨_, _, _, _, _, _, _, _, hW, hField⟩ := h p hp
  have hW' : ContinuousOn W' D := hW.continuousOn_derivWithin (uniqueDiffOn_Icc tailH_pos) (by simp)
  have htr (r : ℝ) (hr : 0 < r) : -1 / (-1 / r) = r := by field_simp [hr.ne']
  have htrace (r : ℝ) (hr : 0 < r) :
      Z (-1 / r) = ![P r, ψ r, W r / 16] := by
    simp [Z, reconstructedTailState, P, ψ, W, tailExtend, tailArcSpeed, htr r hr]
  have hWtrace (r : ℝ) (hr : 0 < r) : W r = 16 * Z (-1 / r) 2 := by
    rw [htrace r hr]
    simp
    ring
  have hdiff (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) tailH) :
      HasDerivAt W ((tailStiffness 0 (p 1) * (N s - W s)) / s ^ 2) s := by
    have ht : -1 / s < -50 := by
      have h := neg_lt_neg (one_div_lt_one_div_of_lt hs.1 hs.2)
      simpa only [neg_div, tailH] using h.trans_le (by norm_num [tailH])
    have hZ : HasDerivAt Z (tailField 0 (-1 / s) (Z (-1 / s))) (-1 / s) :=
      (hField (-1 / s) ht.le).hasDerivAt (Iic_mem_nhds ht)
    have hinv : HasDerivAt (fun r : ℝ => -1 / r) (s ^ 2)⁻¹ s := by
      simpa only [neg_div, one_div, neg_neg, Pi.neg_def] using (hasDerivAt_inv hs.1.ne').neg
    have hchain := (((hasDerivAt_pi.mp hZ 2).comp s hinv).const_mul 16)
    refine (hchain.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hs.1] with r hr
      exact hWtrace r hr
    · rw [htrace s hs.1]
      have hF := tailRelativeForce_field (θ := 0) (logA := p 1) (s := s)
        (ℓ := P s - p 1) (ψ := ψ s) (w := W s) hs.1.ne'
      have hp₁ : p 1 + (P s - p 1) = P s := by ring
      rw [hp₁] at hF
      change 16 * (tailField 0 (-1 / s) ![P s, ψ s, W s / 16] 2 * (s ^ 2)⁻¹) = _
      rw [← mul_assoc, ← hF]
      rfl
  have hder (s : ℝ) (hs : s ∈ Ioo 0 tailH) : HasDerivAt W (W' s) s := by
    rw [show W' s = deriv W s from derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
    exact (hdiff s hs).differentiableAt.hasDerivAt
  have hsource (s : ℝ) (hs : s ∈ Ioo 0 tailH) :
      tailExtend g s = s ^ 2 * W' s / κ + W s := by
    have hs' : s ∈ D := Ioo_subset_Icc_self hs
    rw [tailExtend_apply_of_mem _ hs', frozenTailSource_apply κ hp (closedTailProfiles_in_ball h hp),
      ← tailExtend_apply_of_mem _ hs']
    rw [show W' s = deriv W s from derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2),
      (hdiff s hs).deriv]
    change W s + (tailStiffness 0 (p 1) / κ) * (N s - W s) =
      s ^ 2 * (tailStiffness 0 (p 1) * (N s - W s) / s ^ 2) / κ + W s
    field_simp [hκ.ne', hs.1.ne']
    ring
  let f := tailKernelMap tailH_pos.le hκ g
  have he : EqOn (tailExtend f) W (Ioo 0 tailH) := by
    intro s hs
    have hs' : s ∈ D := Ioo_subset_Icc_self hs
    rw [tailExtend_apply_of_mem _ hs']
    change tailKernel κ (tailExtend g) s = W s
    unfold tailKernel
    have hsub : Icc (0 : ℝ) s ⊆ D := Icc_subset_Icc_right hs.2.le
    have hh := tailKernelMap_of_deriv_on_segment hs.1.le hκ
      ((tailExtend_continuous (w p)).continuousOn)
      (fun r hr => hder r ⟨hr.1, hr.2.trans_lt hs.2⟩)
      (hW'.mono hsub) s (right_mem_Icc.2 hs.1.le)
    simp only [hs.1.ne', ite_false] at hh
    change _ = W s at hh
    rw [← hh]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hr := tail_kernel_argument (h := s) (right_mem_Icc.2 hs.1.le) hz.le
    have hz' : 0 ≤ z := hz.le
    have hrpos : 0 < s / (1 + s * z) :=
      div_pos hs.1 (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs.1.le hz'))
    rw [hsource _ ⟨hrpos, hr.2.trans_lt hs.2⟩]
  have hClosed : IsClosed {r : ℝ | tailExtend f r = W r} :=
    isClosed_eq (tailExtend_continuous f) (tailExtend_continuous (w p))
  have hs : Icc (0 : ℝ) tailH ⊆ {r : ℝ | tailExtend f r = W r} := by
    rw [← closure_Ioo (ne_of_lt tailH_pos)]
    exact closure_minimal he hClosed
  change f = w p
  ext r
  have heq : tailExtend f r = tailExtend (w p) r := hs r.2
  simpa only [tailExtend_apply_of_mem _ r.2] using heq

/-- The exact far-field family and its shooting endpoint are smooth in all
three parameters, including one-sided regularity at the boundary of the cube. -/
theorem exists_certified_tail_parameter_smooth :
    ∃ w : Parameter → TailFunctions,
      ContDiffOn ℝ ∞ w tailBox ∧ ContDiffOn ℝ ∞ (fun p => exactTailInput p (w p)) tailBox ∧
      ClosedTailProfiles w ∧
      ∀ p ∈ tailBox, ∃ E, ContDiffAt ℝ ∞ E p ∧ (fun q => exactTailInput q (w q)) =ᶠ[𝓝[tailBox] p] E := by
  obtain ⟨w, hw, h⟩ := exists_certified_tail_on_closed_interval
  have hg (p : Parameter) (hp : p ∈ tailBox) :
      ∃ η, ContDiffAt ℝ ∞ η p ∧ w =ᶠ[𝓝[tailBox] p] η := by
    have hM : ContDiffAt ℝ ∞ variableTailMap (p, w p) := variableTailMap_smoothAt
      (tailBox_eps_pos hp) (tailStiffnessModel_pos hp)
      (tailDenominatorModel_unit hp (closedTailProfiles_in_ball h hp))
    have hball : closedBall (tailSeed p) 1 ∈ 𝓝 (w p) :=
      closedBall_mem_nhds_of_mem (by
        exact mem_ball.2 ((h p hp).1.trans (by norm_num)))
    have hLip : LipschitzOnWith 0.24 (fun v => variableTailMap (p, v))
        (closedBall (tailSeed p) 1) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro u hu v hv
      simpa only [variableTailMap_eq_frozen hp] using (frozenTailMap_contracts hp).dist_le_mul u hu v hv
    exact exists_contDiffAt_of_contracting_fixedPoints (by simp) hp hM (hw p hp)
      (fun q hq => (variableTailMap_eq_frozen hq _).trans (frozenTailMap_exact_fixed h hq (tailStiffnessModel_pos hq)))
      hball hLip (by norm_num)
  have hE (p : Parameter) (hp : p ∈ tailBox) :
      ∃ E, ContDiffAt ℝ ∞ E p ∧ (fun q => exactTailInput q (w q)) =ᶠ[𝓝[tailBox] p] E := by
    obtain ⟨η, hη, heq⟩ := hg p hp
    have he := tailEndpointModel_smoothAt (tailDenominatorModel_unit hp (closedTailProfiles_in_ball h hp))
    refine ⟨fun q => tailEndpointModel (q, η q), ?_, ?_⟩
    · rw [heq.eq_of_nhdsWithin hp] at he
      exact he.comp p (contDiffAt_id.prodMk hη)
    · filter_upwards [self_mem_nhdsWithin, heq] with q hq hq'
      rw [← hq']
      exact (tailEndpointModel_eq hq (closedTailProfiles_in_ball h hq)).symm
  refine ⟨w, ?_, ?_, h, hE⟩
  · intro p hp
    obtain ⟨η, hη, heq⟩ := hg p hp
    exact hη.contDiffWithinAt.congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin hp)
  · intro p hp
    obtain ⟨E, hE, heq⟩ := hE p hp
    exact hE.contDiffWithinAt.congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin hp)

end

end ConstantViscosity
