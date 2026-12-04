import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units

open Filter Metric Set
open scoped ContDiff Topology NNReal

namespace ConstantViscosity

/-- A continuous family of fixed points inherits the smoothness of its map
when the derivative in the fixed-point variable has norm below one. -/
theorem exists_contDiffAt_of_contracting_fixedPoints
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {n : ℕ∞ω} (hn : n ≠ 0) {F : E × Y → Y} {w : E → Y} {S : Set E} {p : E}
    (hp : p ∈ S) (hF : ContDiffAt ℝ n F (p, w p))
    (hw : ContinuousWithinAt w S p) (hFix : ∀ q ∈ S, F (q, w q) = w q)
    {D : Set Y} (hD : D ∈ 𝓝 (w p)) {c : ℝ≥0}
    (hLip : LipschitzOnWith c (fun y => F (p, y)) D) (hc : c < 1) :
    ∃ η, ContDiffAt ℝ n η p ∧ w =ᶠ[𝓝[S] p] η := by
  let R (z : E × Y) := z.2 - F z
  have hR : ContDiffAt ℝ n R (p, w p) := contDiffAt_snd.sub hF
  let A := fderiv ℝ F (p, w p) ∘L ContinuousLinearMap.inr ℝ E Y
  have hF' := (hF.differentiableAt hn).hasFDerivAt
  have hpath : HasFDerivAt (fun y : Y => (p, y)) (ContinuousLinearMap.inr ℝ E Y) (w p) :=
    hasFDerivAt_prodMk_right p (w p)
  have hA : ‖A‖ ≤ (c : ℝ) := by
    have h := (hF'.comp (w p) hpath).fderiv
    change ‖fderiv ℝ F (p, w p) ∘L ContinuousLinearMap.inr ℝ E Y‖ ≤ (c : ℝ)
    rw [← h]
    exact norm_fderiv_le_of_lipschitzOn ℝ hD hLip
  have hRA : fderiv ℝ R (p, w p) ∘L ContinuousLinearMap.inr ℝ E Y = 1 - A := by
    have hR' : HasFDerivAt R ((ContinuousLinearMap.snd ℝ E Y) - fderiv ℝ F (p, w p)) (p, w p) :=
      (ContinuousLinearMap.snd ℝ E Y).hasFDerivAt.sub hF'
    rw [hR'.fderiv]
    ext y
    rfl
  have hI : (fderiv ℝ R (p, w p) ∘L ContinuousLinearMap.inr ℝ E Y).IsInvertible := by
    rw [hRA]
    let u := Units.oneSub A (hA.trans_lt (by exact_mod_cast hc))
    refine ⟨ContinuousLinearEquiv.ofUnit u, ?_⟩
    ext y
    change (↑u : Y →L[ℝ] Y) y = (1 - A) y
    rw [Units.val_oneSub]
  let η := hR.implicitFunction hn hI
  have hη : ContDiffAt ℝ n η p := hR.contDiffAt_implicitFunction hn hI
  have hg : Tendsto (fun q => (q, w q)) (𝓝[S] p) (𝓝 (p, w p)) :=
    continuousWithinAt_id.prodMk hw
  have he : w =ᶠ[𝓝[S] p] η := by
    filter_upwards [hg.eventually (hR.eventually_apply_eq_iff_implicitFunction hn hI),
      self_mem_nhdsWithin] with q hq hqS
    have h : R (q, w q) = R (p, w p) := by simp [R, hFix q hqS, hFix p hp]
    exact (hq.1 h).symm
  exact ⟨η, hη, he⟩

end ConstantViscosity
