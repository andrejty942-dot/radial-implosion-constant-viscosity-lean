import ConstantViscosity.CanonicalResidual
import ConstantViscosity.LocalSmoothExtension
import ConstantViscosity.MatchingCalculus
import ConstantViscosity.StepFlowSmoothness
import ConstantViscosity.TailParameterSmoothness

open Filter Metric RadialImplosion Set
open RadialImplosion.Center (centerEpsilonReference)
open scoped ContDiff

namespace ConstantViscosity

noncomputable section

theorem centerInput_smoothAt {p : Parameter} (hp : p ∈ closedBall referenceParameter matchingRadius) :
    ContDiffAt ℝ ∞ centerInput p := by
  have hg : (p 0 : ℂ) ∈ centerDisk := by
    have h := (norm_le_pi_norm (p - referenceParameter) 0).trans (mem_closedBall_iff_norm.mp hp)
    rw [centerDisk, mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq]
    rw [Real.norm_eq_abs, Pi.sub_apply] at h
    norm_num [referenceParameter, matchingRadius, centerEpsilonReference] at h ⊢
    linarith
  apply contDiffAt_pi.mpr
  intro j
  classical
  let g (e : ℂ) := if he : e ∈ centerClosedDisk then centerStartComplex e he j else 0
  have hD : DifferentiableOn ℂ g centerDisk := centerStartComplex_differentiableOn j
  have ha : ContDiffAt ℝ ∞ (fun e : ℝ => (g (e : ℂ)).re) (p 0) :=
    (hD.analyticAt (isOpen_ball.mem_nhds hg)).contDiffAt.real_of_complex
  have he : (fun q : Parameter => centerInput q j) = fun q => (g (q 0 : ℂ)).re := by
    funext q
    by_cases hq : (q 0 : ℂ) ∈ centerClosedDisk
    · simp [centerInput, centerStart, g, hq]
    · simp [centerInput, g, hq]
  rw [he]
  change ContDiffAt ℝ ∞ ((fun e : ℝ => (g (e : ℂ)).re) ∘ fun q : Parameter => q 0) p
  exact ha.comp p (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).contDiffAt

private theorem smooth_node {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (A : ShootingArc n) {v : X → Fin (n + 1) → State} (hv : ContDiff ℝ ∞ v)
    (i : Fin (n + 1)) : ContDiff ℝ ∞ (fun x => A.node (v x) i) :=
  contDiff_const.add ((A.frame i).toContinuousLinearEquiv.contDiff.comp
    ((contDiff_apply ℝ (fun _ : Fin (n + 1) => State) i).comp hv))

private theorem extension_arc_residual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {x : X} (hx : x ∈ D)
    {n : ℕ} (A : ShootingArc n) {p : X → Parameter} {v : X → Fin (n + 1) → State}
    (hv : ContDiff ℝ ∞ v) (hstart : SmoothExtensionAt (A.input ∘ p) D x)
    (hflow : ∀ i, SmoothExtensionAt (fun x => A.flow i (p x) (A.node (v x) i.castSucc)) D x) :
    SmoothExtensionAt (fun x => A.residual (p x) (v x)) D x := by
  apply smoothExtensionAt_pi
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [ShootingArc.residual, Fin.cases_zero]
    exact hstart.sub (SmoothExtensionAt.of_smooth (smooth_node A hv 0).contDiffAt)
  · simp only [ShootingArc.residual, Fin.cases_succ]
    exact ((hflow k).sub (SmoothExtensionAt.of_smooth (smooth_node A hv k.succ).contDiffAt)).map
      (A.frame k.succ).symm.toContinuousLinearEquiv.contDiff.contDiffAt hx

private theorem terminal_affine_smooth : ContDiff ℝ ∞ (terminalMap 0) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j <;> simp [terminalMap, tailTerminal] <;> fun_prop

/-- The exact multiple-shooting residual has a smooth local extension at
every point of the checked cube. -/
theorem canonical_residual_smoothAt (tailInput : Parameter → State)
    (htail : ∀ p ∈ tailBox, SmoothExtensionAt tailInput tailBox p)
    (hsteps : ∀ (k : ArcKind) (i : Fin k.count), StepFieldBounds k i)
    {x : MatchPoint} (hx : x ∈ closedBall 0 matchingRadius) :
    SmoothExtensionAt (matchResidual (canonicalArc .center centerInput) (canonicalArc .tail tailInput)
      terminalMap referenceParameter) (closedBall (0 : MatchPoint) matchingRadius) x := by
  let C := canonicalArc .center centerInput
  let T := canonicalArc .tail tailInput
  let D := closedBall (0 : MatchPoint) matchingRadius
  let p (x : MatchPoint) := referenceParameter + x.1
  let c (x : MatchPoint) := x.2.1
  let t (x : MatchPoint) := x.2.2
  let u : StepTime := ⟨1, zero_le_one, le_rfl⟩
  have hp : ContDiff ℝ ∞ p := by unfold p; fun_prop
  have hc : ContDiff ℝ ∞ c := by unfold c; fun_prop
  have ht : ContDiff ℝ ∞ t := by unfold t; fun_prop
  have hP : MapsTo p D tailBox := by
    intro x hx
    rw [tailBox, mem_closedBall, dist_eq_norm]
    simpa only [p, add_sub_cancel_left] using (matchPoint_bounds hx).1
  have hε : ContDiff ℝ ∞ (fun x => p x 0) :=
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).comp hp
  have hflow (k : ArcKind) (input : Parameter → State) (i : Fin k.count)
      (v : MatchPoint → Fin (k.count + 1) → State) (hv : ContDiff ℝ ∞ v)
      (hsmall : ∀ y ∈ D, ‖v y‖ ≤ matchingRadius) :
      SmoothExtensionAt (fun y => (canonicalArc k input).flow i (p y)
        ((canonicalArc k input).node (v y) i.castSucc)) D x := by
    let A := canonicalArc k input
    let z (y : MatchPoint) := (p y 0, A.node (v y) i.castSucc)
    have hZ : ContDiff ℝ ∞ z := hε.prodMk (smooth_node A hv _)
    have hmap : MapsTo z D (stepInput k i) := fun y hy =>
      canonicalArc_step_input k input (matchPoint_bounds hy).1 (hsmall y hy) i
    have he : SmoothExtensionAt (fun q => stepCurve k i q u) (stepInput k i) (z x) :=
      stepCurve_smooth_at (hsteps k i) (hmap hx) u
    exact he.comp (SmoothExtensionAt.of_smooth hZ.contDiffAt) hx hmap
  have hterminal : ContDiff ℝ ∞ (fun x => terminalMap (p x) (T.node (t x) (Fin.last 4096))) := by
    change ContDiff ℝ ∞ (fun x => terminalMap 0 (T.node (t x) (Fin.last 4096)))
    exact terminal_affine_smooth.comp (smooth_node T ht _)
  have hPₓ : SmoothExtensionAt p D x := SmoothExtensionAt.of_smooth hp.contDiffAt
  have hstartC : SmoothExtensionAt (C.input ∘ p) D x :=
    SmoothExtensionAt.of_smooth ((centerInput_smoothAt (hP hx)).comp x hp.contDiffAt)
  have hstartT : SmoothExtensionAt (T.input ∘ p) D x := (htail _ (hP hx)).comp hPₓ hx hP
  exact (SmoothExtensionAt.of_smooth (hterminal.sub (smooth_node C hc _)).contDiffAt).prodMk
    ((extension_arc_residual hx C hc hstartC (fun i => hflow .center centerInput i c hc
      (fun _ hy => (matchPoint_bounds hy).2.1))).prodMk
    (extension_arc_residual hx T ht hstartT (fun i => hflow .tail tailInput i t ht
      (fun _ hy => (matchPoint_bounds hy).2.2))))

theorem canonical_residual_neighborhood (tailInput : Parameter → State)
    (htail : ∀ p ∈ tailBox, SmoothExtensionAt tailInput tailBox p)
    (hsteps : ∀ (k : ArcKind) (i : Fin k.count), StepFieldBounds k i) :
    let F := matchResidual (canonicalArc .center centerInput) (canonicalArc .tail tailInput)
      terminalMap referenceParameter
    let D := closedBall (0 : MatchPoint) matchingRadius
    ∃ V, IsOpen V ∧ D ⊆ V ∧ ∃ G, ContDiffOn ℝ 1 G V ∧ EqOn G F D :=
  exists_C1_extension_of_compact (isCompact_closedBall _ _)
    (fun _ hx => canonical_residual_smoothAt tailInput htail hsteps hx)

end

end ConstantViscosity
