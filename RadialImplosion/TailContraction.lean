module

public import RadialImplosion.TailEndpointSmooth
import Mathlib.Tactic

@[expose] public section

open Metric Set
open scoped NNReal ContDiff Topology

namespace RadialImplosion

variable [ProfileNormalization]

noncomputable section

def tailArcSpeed {h : ℝ} (hh : 0 ≤ h) (B : ℝ) (w : C(Icc (0 : ℝ) h, ℝ)) : ℝ → ℝ :=
  tailSpeed B (w ∘ projIcc 0 h hh)

def tailArcLog {h : ℝ} (hh : 0 ≤ h) (θ logA B : ℝ)
    (w : C(Icc (0 : ℝ) h, ℝ)) (s : ℝ) : ℝ :=
  tailLogDensity θ logA (tailArcSpeed hh B w) s - logA

def tailNonlinearValue {h : ℝ} (hh : 0 ≤ h) (θ logA B : ℝ)
    (w : C(Icc (0 : ℝ) h, ℝ)) (s : ℝ) : ℝ :=
  tailRelativeForce θ logA s (tailArcLog hh θ logA B w s) (tailArcSpeed hh B w s)
    (w (projIcc 0 h hh s))

/-- The force evaluated on the exact mass reconstruction of a trial speed. -/
def tailNonlinearMap {h : ℝ} (hh : 0 ≤ h) {θ : ℝ} (hb : b θ ≠ 0) (logA B : ℝ)
    (w : C(Icc (0 : ℝ) h, ℝ))
    (hd : ∀ s ∈ Icc (0 : ℝ) h, tailMassDenominator θ (tailArcSpeed hh B w) s ≠ 0) :
    C(Icc (0 : ℝ) h, ℝ) := by
  let W := w ∘ projIcc 0 h hh
  let ψ := tailArcSpeed hh B w
  let ℓ := tailArcLog hh θ logA B w
  have hW : Continuous W := w.continuous.comp continuous_projIcc
  have hψ (s : ℝ) : HasDerivAt ψ (W s) s := tailSpeed_hasDerivAt hW
  have hψC : Continuous ψ := continuous_iff_continuousAt.mpr fun s => (hψ s).continuousAt
  have hcont : ContinuousOn (tailNonlinearValue hh θ logA B w) (Icc 0 h) := by
    intro s hs
    have hℓ : ContinuousAt ℓ s :=
      ((tailLogDensity_hasDerivAt (logA := logA) hs.1 hψC hb
        (fun x hx => hd x ⟨hx.1, hx.2.trans hs.2⟩) (hψ s)).sub_const logA).continuousAt
    have hψs : ContinuousAt ψ s := hψC.continuousAt
    have hWs : ContinuousAt W s := hW.continuousAt
    have hD : 1 + s * ψ s / b θ ≠ 0 := hd s hs
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun x => tailRelativeForce θ logA x (ℓ x) (ψ x) (W x)) s
    unfold tailRelativeForce tailF
    fun_prop (disch := first | exact hD | exact hb)
  exact ⟨fun z => tailNonlinearValue hh θ logA B w z, continuousOn_iff_continuous_restrict.mp hcont⟩

theorem tailNonlinearMap_apply {h : ℝ} (hh : 0 ≤ h) {θ : ℝ} (hb : b θ ≠ 0) (logA B : ℝ)
    (w : C(Icc (0 : ℝ) h, ℝ))
    (hd : ∀ s ∈ Icc (0 : ℝ) h, tailMassDenominator θ (tailArcSpeed hh B w) s ≠ 0)
    (s : Icc (0 : ℝ) h) :
    tailNonlinearMap hh hb logA B w hd s = tailNonlinearValue hh θ logA B w s := rfl

/-- Extend the nonlinear part from the ball, where the mass denominator
is bounded away from zero. -/
def tailNonlinearOperator {h θ logA B d R : ℝ} (hh : 0 ≤ h)
    (hb : 0 < b θ) (hd : 0 < d) (seed : C(Icc (0 : ℝ) h, ℝ))
    (hD : ∀ w ∈ closedBall seed R, ∀ s ∈ Icc (0 : ℝ) h, d ≤
      tailMassDenominator θ (tailArcSpeed hh B w) s) :
    C(Icc (0 : ℝ) h, ℝ) → C(Icc (0 : ℝ) h, ℝ) := by
  classical
  exact fun w => if hw : w ∈ closedBall seed R then
    tailNonlinearMap hh hb.ne' logA B w (fun s hs => (hd.trans_le (hD w hw s hs)).ne')
    else 0

theorem tailNonlinearOperator_eq_map {h θ logA B d R : ℝ} (hh : 0 ≤ h)
    (hb : 0 < b θ) (hd : 0 < d) {seed w : C(Icc (0 : ℝ) h, ℝ)}
    (hD : ∀ v ∈ closedBall seed R, ∀ s ∈ Icc (0 : ℝ) h, d ≤
      tailMassDenominator θ (tailArcSpeed hh B v) s)
    (hw : w ∈ closedBall seed R) :
    tailNonlinearOperator (logA := logA) hh hb hd seed hD w =
      tailNonlinearMap hh hb.ne' logA B w (fun s hs => (hd.trans_le (hD w hw s hs)).ne') := by
  classical
  exact dif_pos hw

/-- Two mass estimates and three force estimates give a Lipschitz bound
for the nonlinear part on its ball. -/
theorem tailNonlinearOperator_lipschitz {h θ logA B d R Lw Lψ Lℓ : ℝ}
    (hh : 0 ≤ h) (hb : 0 < b θ) (hβ : beta θ ≤ 3) (hd : 0 < d)
    (hψ : 0 ≤ Lψ) (hℓ : 0 ≤ Lℓ)
    (seed : C(Icc (0 : ℝ) h, ℝ)) {q : ℝ≥0}
    (hD : ∀ w ∈ closedBall seed R, ∀ s ∈ Icc (0 : ℝ) h, d ≤
      tailMassDenominator θ (tailArcSpeed hh B w) s)
    (hForce : ∀ w ∈ closedBall seed R, ∀ v ∈ closedBall seed R, ∀ s ∈ Icc (0 : ℝ) h,
      |tailNonlinearValue hh θ logA B w s - tailNonlinearValue hh θ logA B v s| ≤
        Lw * |w (projIcc 0 h hh s) - v (projIcc 0 h hh s)| +
        Lψ * |tailArcSpeed hh B w s - tailArcSpeed hh B v s| +
        Lℓ * |tailArcLog hh θ logA B w s - tailArcLog hh θ logA B v s|)
    (hLip : Lw ≥ 0 ∧
      Lw + h * Lψ + h ^ 2 * ((3 - beta θ) / (2 * d ^ 2) + 1 / (b θ * d)) * Lℓ ≤ (q : ℝ)) :
    LipschitzOnWith q (tailNonlinearOperator (logA := logA) hh hb hd seed hD) (closedBall seed R) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro w hw v hv
  rw [tailNonlinearOperator_eq_map hh hb hd hD hw, tailNonlinearOperator_eq_map hh hb hd hD hv]
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro s
  rw [Real.dist_eq, tailNonlinearMap_apply, tailNonlinearMap_apply]
  have hdist (t : ℝ) : |w (projIcc 0 h hh t) - v (projIcc 0 h hh t)| ≤ dist w v := by
    rw [dist_eq_norm, ← Real.norm_eq_abs, ← ContinuousMap.sub_apply]
    exact (w - v).norm_coe_le_norm _
  have hW : Continuous (w ∘ projIcc 0 h hh) := w.continuous.comp continuous_projIcc
  have hV : Continuous (v ∘ projIcc 0 h hh) := v.continuous.comp continuous_projIcc
  have hspeed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) h) :
      |tailArcSpeed hh B w t - tailArcSpeed hh B v t| ≤ t * dist w v :=
    tailSpeed_difference_bound ht hW hV (fun u _ => hdist u)
  let K := (3 - beta θ) / (2 * d ^ 2) + 1 / (b θ * d)
  have hK0 : 0 ≤ K := by
    dsimp [K]
    exact add_nonneg (div_nonneg (sub_nonneg.mpr hβ) (by positivity)) (by positivity)
  have hlog : |tailArcLog hh θ logA B w s - tailArcLog hh θ logA B v s| ≤
      (s : ℝ) ^ 2 * K * dist w v := by
    have hwc : Continuous (tailArcSpeed hh B w) := continuous_iff_continuousAt.mpr
      fun t => (tailSpeed_hasDerivAt (B := B) (s := t) hW).continuousAt
    have hvc : Continuous (tailArcSpeed hh B v) := continuous_iff_continuousAt.mpr
      fun t => (tailSpeed_hasDerivAt (B := B) (s := t) hV).continuousAt
    simpa only [tailArcLog, sub_sub_sub_cancel_right] using
      tailLogDensity_difference_bound (logA := logA) s.2 dist_nonneg hd hb hβ hwc hvc
        (hD w hw) (hD v hv) hspeed
  have hs1 : (s : ℝ) ≤ h := s.2.2
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hsq : (s : ℝ) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hs0 hs1 2
  calc
    _ ≤ _ := hForce w hw v hv s s.2
    _ ≤ Lw * dist w v + Lψ * (h * dist w v) + Lℓ * (h ^ 2 * K * dist w v) := by
      apply add_le_add
      · apply add_le_add (mul_le_mul_of_nonneg_left (hdist s) hLip.1)
        exact mul_le_mul_of_nonneg_left ((hspeed s s.2).trans
          (mul_le_mul_of_nonneg_right hs1 dist_nonneg)) hψ
      · exact mul_le_mul_of_nonneg_left (hlog.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hK0) dist_nonneg)) hℓ
    _ = (Lw + h * Lψ + h ^ 2 * K * Lℓ) * dist w v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hLip.2 dist_nonneg

/-- The kernel and the two mass estimates turn three scalar bounds into
one contraction on the whole interval, including its degenerate endpoint. -/
theorem exists_exact_tail_of_contraction_bounds {h θ logA B d R δ Lw Lψ Lℓ : ℝ}
    (hh : 0 ≤ h) (hb : 0 < b θ) (hβ : beta θ ≤ 3) (hd : 0 < d) (hR : 0 ≤ R)
    (hψ : 0 ≤ Lψ) (hℓ : 0 ≤ Lℓ)
    (seed : C(Icc (0 : ℝ) h, ℝ)) {q : ℝ≥0} (hq : q < 1)
    (hD : ∀ w ∈ closedBall seed R, ∀ s ∈ Icc (0 : ℝ) h, d ≤
      tailMassDenominator θ (tailArcSpeed hh B w) s)
    (hForce : ∀ w ∈ closedBall seed R, ∀ v ∈ closedBall seed R, ∀ s ∈ Icc (0 : ℝ) h,
      |tailNonlinearValue hh θ logA B w s - tailNonlinearValue hh θ logA B v s| ≤
        Lw * |w (projIcc 0 h hh s) - v (projIcc 0 h hh s)| +
        Lψ * |tailArcSpeed hh B w s - tailArcSpeed hh B v s| +
        Lℓ * |tailArcLog hh θ logA B w s - tailArcLog hh θ logA B v s|)
    (hLip : Lw ≥ 0 ∧
      Lw + h * Lψ + h ^ 2 * ((3 - beta θ) / (2 * d ^ 2) + 1 / (b θ * d)) * Lℓ ≤ (q : ℝ))
    (hδ : dist (tailKernelMap hh (tailStiffness_pos (logA := logA) hb.ne')
      (tailNonlinearMap hh hb.ne' logA B seed (fun s hs =>
        (hd.trans_le (hD seed (mem_closedBall_self hR) s hs)).ne'))) seed ≤ δ)
    (hball : (q : ℝ) * R + δ ≤ R) :
    ∃ w g : C(Icc (0 : ℝ) h, ℝ), w ∈ closedBall seed R ∧
      dist w seed ≤ δ / (1 - (q : ℝ)) ∧
      tailKernelMap hh (tailStiffness_pos (logA := logA) hb.ne') g = w ∧
      (∀ s ∈ Icc (0 : ℝ) h, d ≤ tailMassDenominator θ (tailArcSpeed hh B w) s) ∧
      ∀ s ∈ Icc (0 : ℝ) h, g (projIcc 0 h hh s) = tailNonlinearValue hh θ logA B w s := by
  classical
  let S := closedBall seed R
  have hseed : seed ∈ S := mem_closedBall_self hR
  let H := tailNonlinearOperator (logA := logA) hh hb hd seed hD
  have hK : LipschitzOnWith q H S :=
    tailNonlinearOperator_lipschitz hh hb hβ hd hψ hℓ seed hD hForce hLip
  have hH (v : C(Icc (0 : ℝ) h, ℝ)) (hv : v ∈ S) :
      H v = tailNonlinearMap hh hb.ne' logA B v
        (fun s hs => (hd.trans_le (hD v hv s hs)).ne') :=
    tailNonlinearOperator_eq_map hh hb hd hD hv
  have hseedError : dist (tailKernelMap hh (tailStiffness_pos (logA := logA) hb.ne') (H seed)) seed ≤ δ := by
    rw [hH seed hseed]
    exact hδ
  obtain ⟨w, ⟨hfix, hw, herr⟩, _⟩ :=
    exists_tailKernel_fixedPoint hh (tailStiffness_pos (logA := logA) hb.ne') H seed hR hq hK hseedError hball
  refine ⟨w, H w, hw, herr, hfix, hD w hw, ?_⟩
  intro s hs
  rw [hH w hw, tailNonlinearMap_apply, projIcc_of_mem hh hs]

end

end RadialImplosion
