import ConstantViscosity.CenterBranchProfile
import ConstantViscosity.MeshFlows
import ConstantViscosity.TailBranchProfile
import ConstantViscosity.Theorem1
import RadialImplosion.ProfileConversions

open Filter Metric RadialImplosion RadialImplosion.Center Set
open scoped ContDiff Topology

namespace ConstantViscosity

attribute [local irreducible] centerStart

private theorem center_parameters_near {x : MatchPoint} (hx : x ∈ closedBall 0 matchingRadius) :
    |(referenceParameter + x.1) 0 - centerEpsilonReference| ≤ 0.001 := by
  have hr := (norm_le_pi_norm x.1 0).trans (matchPoint_bounds hx).1
  rw [Real.norm_eq_abs] at hr
  have hmid : referenceParameter 0 = centerEpsilonReference := by
    norm_num [referenceParameter, centerEpsilonReference]
  rw [Pi.add_apply, hmid, add_sub_cancel_left]
  exact hr.trans (by norm_num [matchingRadius])

/-- A zero of the discrete matching system joins the exact center and
far-field branches. -/
theorem exists_matched_input_of_matching_zero {x : MatchPoint} (hx : x ∈ closedBall 0 matchingRadius)
    {tailInput : Parameter → State}
    (hroot : matchResidual (canonicalArc .center centerInput) (canonicalArc .tail tailInput)
      terminalMap referenceParameter x = 0)
    (he : (referenceParameter + x.1) 0 ∈ epsilonInterval)
    (hB : (referenceParameter + x.1) 2 < 0)
    (S : let p := referenceParameter + x.1
      letI : ProfileNormalization := ⟨p 0, (epsilon_pos_of_mem he)⟩
      ExactTailAt (p 1) (p 2))
    (hinput : let p := referenceParameter + x.1
      letI : ProfileNormalization := ⟨p 0, epsilon_pos_of_mem he⟩
      exactTailInput p S.w = tailInput p) :
    ∃ ν : ProfileNormalization, Nonempty (MatchedInput ν) := by
  let p := referenceParameter + x.1
  let _ : ProfileNormalization := ⟨p 0, epsilon_pos_of_mem he⟩
  let d : ℝ := 1 / 5
  let c := profileMatchRadius 0
  have hθ : (0 : ℝ) ∈ parameterInterval := RadialImplosion.zero_mem_parameterInterval
  have hd : 0 < d := by norm_num [d]
  have hdc : d < c := profileMatchRadius_gt hθ
  have hc : 0 < c := hd.trans hdc
  obtain ⟨hδ, hcenter, htail⟩ := matchPoint_bounds hx
  obtain ⟨hterm, hleft, hright⟩ := (match_residual_zero_iff
    (canonicalArc .center centerInput) (canonicalArc .tail tailInput) terminalMap referenceParameter x).mp hroot
  obtain ⟨Y, hY₀, hY₁, hYc, hYode, hYD⟩ :=
    mesh_flow_of_residual_zero .center centerInput hδ hcenter rfl hleft
  obtain ⟨Z, hZ₀, hZ₁, _, hZode, hZD⟩ :=
    mesh_flow_of_residual_zero .tail tailInput hδ htail rfl hright
  have hC₀ : (ArcKind.center.start : ℝ) = 0 := by norm_num [ArcKind.start]
  have hC₁ : (ArcKind.center.nodeTime ArcKind.center.count : ℝ) = 1 := by
    norm_num [ArcKind.nodeTime, ArcKind.start, ArcKind.count, ArcKind.step]
  have hT₀ : (ArcKind.tail.start : ℝ) = -50 := by norm_num [ArcKind.start]
  have hT₁ : (ArcKind.tail.nodeTime ArcKind.tail.count : ℝ) = -1 / matchS := by
    norm_num [ArcKind.nodeTime, ArcKind.start, ArcKind.count, ArcKind.step, matchS]
  simp only [hC₀, hC₁, field, transportDenominator] at hY₀ hY₁ hYc hYode hYD
  simp only [hT₀, hT₁, field, transportDenominator] at hZ₀ hZ₁ hZode hZD
  have hjoin : reconstructedTailState tailH_pos.le 0 (p 1) (p 2) S.w (-50) = Z (-50) :=
    (exactTailInput_eq_state p S.w).symm.trans (hinput.trans hZ₀.symm)
  obtain ⟨W, hWL, hWR, hWc, hWode, hWD⟩ := S.extend_to_match hjoin hZode hZD
  obtain ⟨φ, ψ, hφc, hψc, hφ₀, hψ₀, htrace⟩ := S.compactified_profiles hWc hWL
  obtain ⟨P, hP₀, hP₁⟩ := regularProfile_of_center_arc hθ hYc hYode hYD
  let q : Point := 0
  have hq : q 0 ∈ parameterInterval := hθ
  obtain ⟨Q, hQ, hQR, hQV⟩ := regularProfile_of_tail_arc (p := q) hq hWc hWode hWD
  have hlast : (-1 / matchS : ℝ) ∈ Icc (-50) (-1 / matchS) := ⟨by norm_num [matchS], le_rfl⟩
  have hPQ : profileState P.R P.V c = profileState Q.R Q.V c := by
    change profileState P.R P.V (profileMatchRadius 0) = profileState Q.R Q.V (profileMatchRadius (q 0))
    rw [hP₁, hQ, hWR hlast, hY₁, hZ₁]
    exact hterm.symm
  have heNear' : |p 0 - centerEpsilonReference| ≤ 0.001 := center_parameters_near hx
  have heNear : |epsilon - centerEpsilonReference| ≤ 0.001 := heNear'
  have hpc : (p 0 : ℂ) ∈ centerClosedDisk := by
    simpa only [centerClosedDisk, Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] using heNear'
  obtain ⟨G, R₀, V₀, hR₀, hV₀, hG0, hGR, hGV, hGRc, hGVc, hGd⟩ :=
    exists_regularProfile_center heNear
  have hGP : profileState G.R G.V d = profileState P.R P.V d := by
    change profileState G.R G.V (1 / 5) = profileState P.R P.V (1 / 5)
    rw [hP₀, hY₀, centerInput_eq hpc]
    exact hGd
  have hdI : d ∈ Ioo (0 : ℝ) c := ⟨hd, hdc⟩
  have hdcNear : Ioc (0 : ℝ) c ∈ 𝓝 d :=
    mem_of_superset (isOpen_Ioo.mem_nhds hdI) Ioo_subset_Ioc_self
  obtain ⟨L, hLR, hLV, hLP_R, hLP_V⟩ := glue_regular_profiles_on (D := Ioc 0 c) hθ
    hdcNear (uniqueDiffOn_Ioc 0 c) (fun _ hr => hr.1)
    (G.mono fun _ hr => ⟨hr.1.1, hr.2.trans (by norm_num [d])⟩)
    (P.mono fun _ hr => ⟨hr.2, hr.1.2⟩) hGP
  have hLc : profileState L.R L.V c = profileState P.R P.V c := by
    -- Both branches solve the regular ODE. On the left of the endpoint
    -- their values agree, which fixes the classical derivative at the endpoint.
    have h(R T : ℝ → ℝ) (hR : ContDiffAt ℝ ∞ R c) (hT : ContDiffAt ℝ ∞ T c)
        (heq : EqOn R T (Ioc d c)) : deriv R c = deriv T c := by
      have hd' : UniqueDiffWithinAt ℝ (Ioc d c) c :=
        (uniqueDiffOn_Ioc d c) c ⟨hdc, le_rfl⟩
      rw [← (hR.differentiableAt (by simp)).derivWithin hd',
        ← (hT.differentiableAt (by simp)).derivWithin hd']
      exact Filter.EventuallyEq.derivWithin_eq
        ((eventually_mem_nhdsWithin : ∀ᶠ r in 𝓝[Ioc d c] c, r ∈ Ioc d c).mono fun _ hr => heq hr)
        (heq ⟨hdc, le_rfl⟩)
    have hRe := hLP_R (show c ∈ Ioc 0 c ∩ Ici d from ⟨⟨hc, le_rfl⟩, hdc.le⟩)
    have hVe := hLP_V (show c ∈ Ioc 0 c ∩ Ici d from ⟨⟨hc, le_rfl⟩, hdc.le⟩)
    change L.R c = P.R c at hRe
    change L.V c = P.V c at hVe
    have hD := h L.V P.V (L.V_smooth c ⟨hc, le_rfl⟩) (P.V_smooth c ⟨hdc.le, le_rfl⟩)
      (fun r hr => hLP_V ⟨⟨hd.trans hr.1, hr.2⟩, hr.1.le⟩)
    simp only [profileState, hRe, hVe, hD]
  have hcont {F U V : ℝ → ℝ}
      (hU : ContinuousOn U (Icc 0 (1 / 4)))
      (hV : ContinuousOn V (Icc d c))
      (heU : EqOn F U (Iic d))
      (heV : EqOn F V (Ioc 0 c ∩ Ici d)) : ContinuousOn F (Icc 0 c) := by
    rw [← Icc_union_Icc_eq_Icc hd.le hdc.le]
    exact ((hU.mono (fun _ hr => ⟨hr.1, hr.2.trans (by norm_num [d])⟩)).congr
      (fun _ hr => heU hr.2)).union_of_isClosed
      (hV.congr (fun _ hr => heV ⟨⟨hd.trans_le hr.1, hr.2⟩, hr.1⟩)) isClosed_Icc isClosed_Icc
  have hcoord : c ^ (-(b 0)⁻¹) = matchS := tailCoordinate_at_profileMatchRadius hθ
  have hq₀ : q 0 = 0 := rfl
  have htailR (r : ℝ) (hr : c < r) : Q.R r = r ^ (-beta 0) * φ (r ^ (-(b 0)⁻¹)) := by
    have ht := (htrace _ (tailCoordinate_mem_of_ge hθ hr.le)).1
    rw [hQR hr.le, hq₀]
    unfold tailProfileDensity tailTimeOfRadius
    change _ = _ * φ (tailCoordinate 0 r)
    rw [ht]
  have htailV (r : ℝ) (hr : c < r) : Q.V r = r ^ (-sigma 0) * ψ (r ^ (-(b 0)⁻¹)) := by
    have ht := (htrace _ (tailCoordinate_mem_of_ge hθ hr.le)).2
    rw [hQV hr.le, hq₀]
    unfold tailProfileSpeed tailTimeOfRadius
    change _ = _ * ψ (tailCoordinate 0 r)
    rw [ht]
    have hpow : r * tailCoordinate 0 r = r ^ (-sigma 0) := by
      calc
        _ = r ^ (1 : ℝ) * r ^ (-(b 0)⁻¹) := by rw [Real.rpow_one]; rfl
        _ = _ := by
          rw [← Real.rpow_add (hc.trans hr)]
          congr 1
          norm_num [b_zero, sigma_zero]
    rw [hpow]
  refine ⟨inferInstance, ?_⟩
  exact matched_input_of_matching_branches hc hd hdc.le he L Q (hLc.trans hPQ)
    hR₀ hV₀ ((hLR (show 0 ∈ Iic d from hd.le)).trans hG0)
    (fun r hr => (hLR hr.2.le).trans (hGR r ⟨hr.1, hr.2.trans (by norm_num [d])⟩))
    (fun r hr => (hLV hr.2.le).trans (hGV r ⟨hr.1, hr.2.trans (by norm_num [d])⟩))
    (hcont hGRc (fun r hr => (P.R_smooth r hr).continuousAt.continuousWithinAt)
      hLR hLP_R)
    (hcont hGVc (fun r hr => (P.V_smooth r hr).continuousAt.continuousWithinAt)
      hLV hLP_V)
    (hcoord ▸ hφc) (hcoord ▸ hψc) (hφ₀.symm ▸ Real.exp_pos _) (hψ₀.symm ▸ hB) htailR htailV

end ConstantViscosity
