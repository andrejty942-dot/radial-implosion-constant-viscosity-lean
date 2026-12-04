import ConstantViscosity.ExactTail
import ConstantViscosity.MatchedTheorem1
import ConstantViscosity.StepChecks
import ConstantViscosity.TailParameterSmoothness
import ConstantViscosity.TailStartSecant

open Filter Metric RadialImplosion RadialImplosion.Numeric Set
open scoped Topology

namespace ConstantViscosity

/-- The exact endpoint and flow maps satisfy the printed self-map bound.
The zero also satisfies the three parameter intervals in the verification log. -/
theorem exact_shooting_certificate
    {w : Parameter → C(Icc (0 : ℝ) tailH, ℝ)}
    (hw : ∀ p ∈ tailBox, w p ∈ closedBall (tailSeed p) 1 ∧ dist (w p) (tailSeed p) < 1.43e-18)
    (hwc : ContinuousOn w tailBox)
    (hC : ArcStepBounds (canonicalArc .center centerInput) centerTransport)
    (hT : ∀ input : Parameter → RadialImplosion.State,
      ArcStepBounds (canonicalArc .tail input) tailTransport) :
    let input (p : Parameter) := exactTailInput p (w p)
    let F : MatchPoint → MatchPoint := matchResidual (canonicalArc .center centerInput) (canonicalArc .tail input)
      terminalMap referenceParameter
    ContinuousOn F (closedBall 0 matchingRadius) ∧
      (∀ U ∈ closedBall (0 : MatchPoint) matchingRadius,
        ‖canonicalMatchingEquiv.symm (F U - (canonicalMatchingEquiv U : MatchPoint))‖ < 1.118e-9) ∧
      ∃ U ∈ closedBall (0 : MatchPoint) matchingRadius, F U = 0 ∧
        (referenceParameter + U.1) 0 ∈ epsilonInterval ∧ (referenceParameter + U.1) 2 < 0 ∧
        publishedShootingIntervals (referenceParameter + U.1) := by
  let input (p : Parameter) := exactTailInput p (w p)
  have hcont : ContinuousOn input tailBox :=
    exactTailInput_continuousOn hwc (fun p hp => (hw p hp).1)
  have hstart (δ : Parameter) (hδ : ‖δ‖ ≤ matchingRadius) (j : Fin 3) :
      |input (referenceParameter + δ) j - realVector (ArcKind.tail.reference 0).node j -
          (realMatrix tailTransport.start).mulVec δ j| ≤ (tailTransport.startError j : ℝ) := by
    have hp : referenceParameter + δ ∈ tailBox := by
      simpa only [tailBox, mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hδ
    exact tail_start_defect_secants hδ (hw _ hp).1 (hw _ hp).2 j
  have hF := canonical_residual_continuousOn input hcont
  have hlocal := canonical_residual_defects input hstart hC (hT input)
  refine ⟨hF, fun U hU => ?_, match_of_local_bounds_and_log _ _ hF hlocal⟩
  obtain ⟨hc, ht, hg⟩ := hlocal U hU
  exact published_matching_defect_bound _ hc ht hg

/-- The local interval bounds on the two shooting meshes, together with the
exact endpoint branches, give the matched constant-viscosity profile. -/
theorem exists_matched_input_of_certified_arcs
    (hC : ArcStepBounds (canonicalArc .center centerInput) centerTransport)
    (hT : ∀ input : Parameter → RadialImplosion.State,
      ArcStepBounds (canonicalArc .tail input) tailTransport) :
    ∃ ν : ProfileNormalization, Nonempty (MatchedInput ν) := by
  obtain ⟨w, hwc, _, hclosed, _⟩ := exists_certified_tail_parameter_smooth
  have hw (p : Parameter) (hp : p ∈ tailBox) :
      w p ∈ closedBall (tailSeed p) 1 ∧ dist (w p) (tailSeed p) < 1.43e-18 :=
    ⟨mem_closedBall.2 ((hclosed p hp).1.le.trans (by norm_num)), (hclosed p hp).1⟩
  obtain ⟨_, _, x, hx, hroot, he, hB, _⟩ := exact_shooting_certificate hw hwc.continuousOn hC hT
  let p := referenceParameter + x.1
  have hp : p ∈ tailBox := by
    simpa only [tailBox, mem_closedBall, dist_eq_norm, p, add_sub_cancel_left] using (matchPoint_bounds hx).1
  let _ : ProfileNormalization := ⟨p 0, epsilon_pos_of_mem he⟩
  obtain ⟨_, _, _, _, _, hD, hP, hψ, _, hF⟩ := hclosed p hp
  have hzero : (0 : ℝ) ∈ Icc 0 tailH := ⟨le_rfl, tailH_pos.le⟩
  have hn : Icc (0 : ℝ) tailH ∈ 𝓝[Ici 0] 0 := by
    rw [← Ici_inter_Iic]
    exact inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (mem_of_superset (Iio_mem_nhds tailH_pos) Iio_subset_Iic_self))
  let S : ExactTailAt (p 1) (p 2) := ⟨w p, hD,
    ⟨(hP 0 hzero).mono_of_mem_nhdsWithin hn, (hψ 0 hzero).mono_of_mem_nhdsWithin hn⟩, by
      intro t ht
      have htneg : t < 0 := by
        rcases div_pos_iff.mp ht.1 with hpos | hneg
        · linarith [hpos.1]
        · exact hneg.2
      have h := (div_lt_iff_of_neg htneg).mp ht.2
      have hlt : t < (-50 : ℝ) := by norm_num [tailH] at h; linarith
      exact (hF t hlt.le).hasDerivAt
        (mem_of_superset (Iio_mem_nhds hlt) Iio_subset_Iic_self)⟩
  exact exists_matched_input_of_matching_zero hx hroot he hB S rfl

theorem theorem1_of_certified_arcs
    (hC : ArcStepBounds (canonicalArc .center centerInput) centerTransport)
    (hT : ∀ input : Parameter → RadialImplosion.State,
      ArcStepBounds (canonicalArc .tail input) tailTransport) :
    theorem1Statement := by
  obtain ⟨ν, ⟨p⟩⟩ := exists_matched_input_of_certified_arcs hC hT
  exact theorem1_of_matched_input p

/-- In the order-fourteen replay the two finite predicates certify the
local interval bounds for the published shooting meshes. -/
theorem theorem1_of_mesh_checks
    (hC : checkEntireMesh .center centerTransport = true)
    (hT : checkEntireMesh .tail tailTransport = true) :
    theorem1Statement :=
  theorem1_of_certified_arcs
    (arcStepBounds_of_checks .center centerInput centerTransport
      (checkEntireMesh_sound .center centerTransport (by decide) hC))
    (fun input => arcStepBounds_of_checks .tail input tailTransport
      (checkEntireMesh_sound .tail tailTransport (by decide) hT))

end ConstantViscosity
