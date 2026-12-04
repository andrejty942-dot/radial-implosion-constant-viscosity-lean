module

public import RadialImplosion.TailForcing
public import RadialImplosion.TailSingularSystem
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace RadialImplosion

variable [ProfileNormalization]

noncomputable section

/-- A bounded exact tail is smooth from the right at the compactified
endpoint. The negative derivative of its singular equation there is
the negative of the positive stiffness of the integrating factor. -/
theorem tailKernel_fixedPoint_smooth_at_zero {θ logA B h : ℝ} (hh : 0 < h) (hb : b θ ≠ 0)
    {g w : C(Icc (0 : ℝ) h, ℝ)}
    (hfix : tailKernelMap hh.le (tailStiffness_pos (logA := logA) hb) g = w)
    (hD : ∀ s ∈ Icc (0 : ℝ) h, tailMassDenominator θ (tailSpeed B (w ∘ projIcc 0 h hh.le)) s ≠ 0)
    (hforce : ∀ s ∈ Icc (0 : ℝ) h,
      g (projIcc 0 h hh.le s) = tailRelativeForce θ logA s
        (tailLogDensity θ logA (tailSpeed B (w ∘ projIcc 0 h hh.le)) s - logA)
        (tailSpeed B (w ∘ projIcc 0 h hh.le) s) (w (projIcc 0 h hh.le s))) :
    let W := w ∘ projIcc 0 h hh.le
    let ψ := tailSpeed B W
    let P := tailLogDensity θ logA ψ
    ContDiffWithinAt ℝ ∞ P (Ici 0) 0 ∧ ContDiffWithinAt ℝ ∞ ψ (Ici 0) 0 ∧
      ContDiffWithinAt ℝ ∞ W (Ici 0) 0 := by
  let W := w ∘ projIcc 0 h hh.le
  let ψ := tailSpeed B W
  let P := tailLogDensity θ logA ψ
  let Y (s : ℝ) := (P s - logA, ψ s)
  let F (q : ℝ × (ℝ × ℝ) × ℝ) : ℝ × ℝ := (tailF θ q.1 q.2.1.2 q.2.2, q.2.2)
  let G (q : ℝ × (ℝ × ℝ) × ℝ) : ℝ :=
    tailStiffness θ logA * (tailRelativeForce θ logA q.1 q.2.1.1 q.2.1.2 q.2.2 - q.2.2)
  have hW : Continuous W := w.continuous.comp continuous_projIcc
  have hψ (s : ℝ) : HasDerivAt ψ (W s) s := tailSpeed_hasDerivAt hW
  have hψC : Continuous ψ := continuous_iff_continuousAt.mpr fun s => (hψ s).continuousAt
  have hP (s : ℝ) (hs : s ∈ Icc (0 : ℝ) h) :
      HasDerivAt P (tailF θ s (ψ s) (W s)) s :=
    tailLogDensity_hasDerivAt hs.1 hψC hb
      (fun t ht => hD t ⟨ht.1, ht.2.trans hs.2⟩) (hψ s)
  have hPc : ContinuousAt P 0 := (hP 0 ⟨le_rfl, hh.le⟩).continuousAt
  have hY0 : Y 0 = (0, B) := by simp [Y, P, ψ]
  let q₀ : ℝ × (ℝ × ℝ) × ℝ := (0, Y 0, W 0)
  have hden : (1 + q₀.1 * q₀.2.1.2 / b θ : ℝ) ≠ 0 := by simp [q₀]
  have hF : ContDiffAt ℝ ∞ F q₀ := by
    unfold F tailF
    fun_prop (disch := first | exact hden | exact hb)
  have hG : ContDiffAt ℝ ∞ G q₀ := by
    unfold G tailRelativeForce tailF
    fun_prop (disch := first | exact hden | exact hb)
  have hrestoring : fderiv ℝ G q₀ (0, 0, 1) < 0 := by
    let line (v : ℝ) : ℝ × (ℝ × ℝ) × ℝ := (0, Y 0, v)
    have hline : HasDerivAt line (0, 0, 1) (W 0) :=
      (hasDerivAt_const (W 0) (0 : ℝ)).prodMk
        ((hasDerivAt_const (W 0) (Y 0)).prodMk (hasDerivAt_id (W 0)))
    have hcomp := (hG.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (W 0) hline
    let K := tailRelativeForce θ logA 0 0 B 0
    have hlineEq : G ∘ line = fun v => tailStiffness θ logA * (K - v) := by
      funext v
      simp [G, line, hY0, K, tailRelativeForce_at_zero]
    have hlin : HasDerivAt (fun v => tailStiffness θ logA * (K - v))
        (-tailStiffness θ logA) (W 0) := by
      simpa only [mul_neg, mul_one, id_eq] using
        (((hasDerivAt_id (W 0)).const_sub K).const_mul (tailStiffness θ logA))
    have he := hcomp.deriv
    rw [hlineEq, hlin.deriv] at he
    rw [← he]
    exact neg_neg_of_pos (tailStiffness_pos hb)
  have hODE : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      HasDerivAt Y (F (s, Y s, W s)) s ∧ HasDerivAt W (G (s, Y s, W s) / s ^ 2) s := by
    filter_upwards [(nhdsGT_basis (0 : ℝ)).mem_of_mem hh] with s hs
    have hs' : s ∈ Icc (0 : ℝ) h := ⟨hs.1.le, hs.2.le⟩
    refine ⟨((hP s hs').sub_const logA).prodMk (hψ s), ?_⟩
    have hd := tailKernel_fixedPoint_hasDerivAt hh.le (tailStiffness_pos (logA := logA) hb) hfix hs
    rw [hforce s hs'] at hd
    apply hd.congr_deriv
    change tailStiffness θ logA / s ^ 2 *
      (tailRelativeForce θ logA s (P s - logA) (ψ s) (W s) - W s) = _
    dsimp only [G, Y]
    ring
  let S : TailSingularSystem (ℝ × ℝ) :=
    ⟨Y, W, F, G, (hPc.sub continuousAt_const).continuousWithinAt.prodMk hψC.continuousWithinAt,
      hW.continuousWithinAt, hF, hG, hrestoring, hODE⟩
  obtain ⟨hY, hWs⟩ := S.smooth_at_zero
  change ContDiffWithinAt ℝ ∞ Y (Ici 0) 0 at hY
  change ContDiffWithinAt ℝ ∞ P (Ici 0) 0 ∧ ContDiffWithinAt ℝ ∞ ψ (Ici 0) 0 ∧ _
  refine ⟨?_, hY.snd, hWs⟩
  have hAdd : ContDiffWithinAt ℝ ∞ (fun s => (Y s).1 + logA) (Ici 0) 0 :=
    hY.fst.add contDiffWithinAt_const
  exact hAdd.congr_of_mem (fun s _ => (sub_add_cancel (P s) logA).symm)
    (show (0 : ℝ) ∈ Ici 0 from le_rfl)

end

end RadialImplosion
