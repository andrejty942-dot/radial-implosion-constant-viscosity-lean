module

public import RadialImplosion.TailSingularLimit
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace RadialImplosion

noncomputable section

universe u

/-- The coefficient of the singular variable in the linearization at the
endpoint is strictly negative. The regular variables have a nonsingular ODE. -/
structure TailSingularSystem (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  X : ℝ → E
  w : ℝ → ℝ
  F : ℝ × E × ℝ → E
  G : ℝ × E × ℝ → ℝ
  Xcontinuous : ContinuousWithinAt X (Ici 0) 0
  wcontinuous : ContinuousWithinAt w (Ici 0) 0
  Fsmooth : ContDiffAt ℝ ∞ F (0, X 0, w 0)
  Gsmooth : ContDiffAt ℝ ∞ G (0, X 0, w 0)
  restoring : fderiv ℝ G (0, X 0, w 0) (0, 0, 1) < 0
  ode : ∀ᶠ s in 𝓝[>] (0 : ℝ),
    HasDerivAt X (F (s, X s, w s)) s ∧ HasDerivAt w (G (s, X s, w s) / s ^ 2) s

namespace TailSingularSystem

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem insert_zero_Ioi : insert (0 : ℝ) (Ioi 0) = Ici 0 := by
  ext s
  simp only [mem_insert_iff, mem_Ioi, mem_Ici]
  rw [le_iff_lt_or_eq, or_comm, eq_comm]

private theorem contDiff_zero_of_rightDifferentiable {f : ℝ → E}
    (hf : ContinuousWithinAt f (Ici 0) 0)
    (hd : ∀ᶠ s in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ f s) :
    ContDiffWithinAt ℝ 0 f (Ici 0) 0 := by
  obtain ⟨δ, hδ, hsub⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hd
  apply (contDiffWithinAt_zero (show (0 : ℝ) ∈ Ici 0 from le_rfl)).mpr
  refine ⟨Iio δ, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ), ?_⟩
  intro s hs
  rcases eq_or_lt_of_le (show 0 ≤ s from hs.1) with he | hp
  · subst s
    exact hf.mono inter_subset_left
  · exact (hsub ⟨hp, hs.2⟩).continuousAt.continuousWithinAt

private theorem contDiff_succ_of_rightDerivative {f v : ℝ → E} {n : ℕ}
    (hf : ContinuousWithinAt f (Ici 0) 0)
    (hv : ContDiffWithinAt ℝ n v (Ici 0) 0)
    (hd : ∀ᶠ s in 𝓝[>] (0 : ℝ), HasDerivAt f (v s) s) :
    ContDiffWithinAt ℝ (n + 1 : ℕ) f (Ici 0) 0 := by
  have hvlim : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) := hv.continuousWithinAt.mono Ioi_subset_Ici_self
  have hlim : Tendsto (deriv f) (𝓝[>] 0) (𝓝 (v 0)) := hvlim.congr' (hd.mono fun s h => h.deriv.symm)
  have hp : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioi 0 := self_mem_nhdsWithin
  let J := {s | s ∈ Ioi 0 ∧ HasDerivAt f (v s) s}
  have hJ : J ∈ 𝓝[>] (0 : ℝ) := hp.and hd
  have h0 : HasDerivWithinAt f (v 0) (Ici 0) 0 :=
    hasDerivWithinAt_Ici_of_tendsto_deriv (s := J)
      (fun _ hs => hs.2.differentiableAt.differentiableWithinAt)
      (hf.mono fun _ hs => hs.1.le) hJ hlim
  let U := {s | s ∈ Ici 0 ∧ HasDerivWithinAt f (v s) (Ici 0) s}
  have hU : U ∈ 𝓝[Ici (0 : ℝ)] 0 := by
    rw [← insert_zero_Ioi, nhdsWithin_insert, Filter.mem_sup]
    exact ⟨⟨le_rfl, h0⟩, (hp.and hd).mono fun _ h =>
      ⟨h.1.le, h.2.hasDerivWithinAt⟩⟩
  rw [Nat.cast_succ, contDiffWithinAt_succ_iff_hasFDerivWithinAt' (by simp),
    insert_eq_of_mem (show (0 : ℝ) ∈ Ici 0 from le_rfl)]
  refine ⟨U, hU, fun _ hs => hs.1, by simp,
    fun s => ContinuousLinearMap.toSpanSingleton ℝ (v s),
    fun _ hs => hs.2.hasFDerivWithinAt, ?_⟩
  exact (ContinuousLinearMap.toSpanSingletonLIE ℝ E).toContinuousLinearEquiv.contDiff.contDiffAt
    |>.comp_contDiffWithinAt 0 hv

variable (S : TailSingularSystem E)

private def phase (s : ℝ) : ℝ × E × ℝ := (s, S.X s, S.w s)

private def fieldX (s : ℝ) : E := S.F (S.phase s)

private def a (s : ℝ) : ℝ := 2 * s - fderiv ℝ S.G (S.phase s) (0, 0, 1)

private def d (s : ℝ) : ℝ := fderiv ℝ S.G (S.phase s) (1, S.fieldX s, 0)

private def nextW (s : ℝ) : ℝ :=
  if s = 0 then S.d 0 / S.a 0 else S.G (S.phase s) / s ^ 2

private def nextX (s : ℝ) : E × ℝ × E := (S.X s, S.w s, S.fieldX s)

private def oldPhase (z : ℝ × (E × ℝ × E) × ℝ) : ℝ × E × ℝ :=
  (z.1, z.2.1.1, z.2.1.2.1)

private def tangent (z : ℝ × (E × ℝ × E) × ℝ) : ℝ × E × ℝ :=
  (1, z.2.1.2.2, z.2.2)

private def nextF (z : ℝ × (E × ℝ × E) × ℝ) : E × ℝ × E :=
  (z.2.1.2.2, z.2.2, fderiv ℝ S.F (oldPhase z) (tangent z))

private def nextG (z : ℝ × (E × ℝ × E) × ℝ) : ℝ :=
  fderiv ℝ S.G (oldPhase z) (tangent z) - 2 * z.1 * z.2.2

private theorem phase_continuous : ContinuousWithinAt S.phase (Ici 0) 0 :=
  continuousWithinAt_id.prodMk (S.Xcontinuous.prodMk S.wcontinuous)

private theorem fieldX_continuous : ContinuousWithinAt S.fieldX (Ici 0) 0 := by
  have hF : ContinuousAt S.F (S.phase 0) := S.Fsmooth.continuousAt
  exact hF.comp_continuousWithinAt (f := S.phase) S.phase_continuous

private theorem eventually_phase_deriv :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      HasDerivAt S.phase (1, S.fieldX s, S.nextW s) s := by
  filter_upwards [S.ode, self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with s hs ho
  have hne : s ≠ 0 := (show 0 < s from ho).ne'
  have hW : HasDerivAt S.w (S.nextW s) s := by
    rw [nextW, if_neg hne]
    exact hs.2
  exact (hasDerivAt_id s).prodMk (hs.1.prodMk hW)

private theorem eventually_next_ode :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      HasDerivAt S.nextX (S.nextF (s, S.nextX s, S.nextW s)) s ∧
      HasDerivAt S.nextW (S.nextG (s, S.nextX s, S.nextW s) / s ^ 2) s := by
  have hq : Tendsto S.phase (𝓝[>] 0) (𝓝 (S.phase 0)) :=
    S.phase_continuous.mono Ioi_subset_Ici_self
  have hF : ContDiffAt ℝ 1 S.F (S.phase 0) := S.Fsmooth.of_le (by simp)
  have hG : ContDiffAt ℝ 1 S.G (S.phase 0) := S.Gsmooth.of_le (by simp)
  filter_upwards [S.ode, S.eventually_phase_deriv, hq.eventually (hF.eventually (by simp)),
    hq.eventually (hG.eventually (by simp)),
    self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with s hode hphase hf hg hs
  have hn : s ≠ 0 := (show 0 < s from hs).ne'
  have hW : HasDerivAt S.w (S.nextW s) s := by
    rw [nextW, if_neg hn]
    exact hode.2
  have hf' := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hphase
  have hg' := (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hphase
  refine ⟨hode.1.prodMk (hW.prodMk hf'), ?_⟩
  have he : S.nextW =ᶠ[𝓝 s] fun t => S.G (S.phase t) / t ^ 2 := by
    filter_upwards [eventually_ne_nhds hn] with t ht
    simp [nextW, ht]
  have hdiv := hg'.fun_div ((hasDerivAt_id s).pow 2) (pow_ne_zero 2 hn)
  apply (hdiv.congr_of_eventuallyEq he).congr_deriv
  have hcompat : S.G (S.phase s) = s ^ 2 * S.nextW s := by
    rw [nextW, if_neg hn]
    field_simp [hn]
  dsimp only [Function.comp_apply, id_eq, nextG, oldPhase, nextX, tangent, fieldX]
  rw [hcompat]
  simp only [Pi.pow_apply, id_eq, phase]
  field_simp [hn]
  <;> ring

private theorem nextW_continuous : ContinuousWithinAt S.nextW (Ici 0) 0 := by
  have hDf : ContDiffAt ℝ ∞ (fderiv ℝ S.G) (S.phase 0) := S.Gsmooth.fderiv_right (by simp)
  have hDc : ContinuousWithinAt (fun s => fderiv ℝ S.G (S.phase s)) (Ici 0) 0 :=
    hDf.continuousAt.comp_continuousWithinAt (f := S.phase) S.phase_continuous
  have ha : ContinuousWithinAt S.a (Ici 0) 0 := by
    exact (continuousWithinAt_const.mul continuousWithinAt_id).sub
      (hDc.clm_apply continuousWithinAt_const)
  have hd : ContinuousWithinAt S.d (Ici 0) 0 := by
    exact hDc.clm_apply
      (continuousWithinAt_const.prodMk (S.fieldX_continuous.prodMk continuousWithinAt_const))
  have ha0 : 0 < S.a 0 := by
    simpa only [a, phase, mul_zero, zero_sub, neg_pos] using S.restoring
  let C := |S.G (S.phase 0)| + 1
  have hGc : ContinuousAt S.G (S.phase 0) := S.Gsmooth.continuousAt
  have hGlim : Tendsto (S.G ∘ S.phase) (𝓝[>] 0) (𝓝 (S.G (S.phase 0))) :=
    (hGc.comp_continuousWithinAt (f := S.phase) S.phase_continuous).mono Ioi_subset_Ici_self
  have hbound : ∀ᶠ s in 𝓝[>] (0 : ℝ), |S.G (S.phase s)| ≤ C := by
    filter_upwards [Metric.tendsto_nhds.mp hGlim 1 zero_lt_one] with s hs
    rw [Real.dist_eq, Function.comp_apply] at hs
    exact (abs_sub_abs_le_abs_sub _ _).trans hs.le |> fun hh => by dsimp [C]; linarith
  obtain ⟨δ, hδ, hsub⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp (S.eventually_next_ode.and hbound)
  have ht := singular_tail_derivative_tendsto (h := δ) (C := C) hδ ha0
    (ha.mono Ioi_subset_Ici_self) (hd.mono Ioi_subset_Ici_self) (y := S.nextW)
    (fun s hs => (hsub hs).1.2.congr_deriv (by
      dsimp only [nextG, oldPhase, nextX, tangent, d, a, phase]
      have hv : ((1, S.fieldX s, S.nextW s) : ℝ × E × ℝ) =
          (1, S.fieldX s, 0) + S.nextW s • (0, 0, 1) := by simp
      rw [hv, map_add, map_smul]
      simp only [smul_eq_mul]
      ring))
    (fun s hs => by
      have he : s ^ 2 * S.nextW s = S.G (S.phase s) := by
        rw [nextW, if_neg hs.1.ne']
        field_simp [hs.1.ne']
      rw [he]
      exact (hsub hs).2)
  rw [← insert_zero_Ioi, continuousWithinAt_insert_self]
  change Tendsto S.nextW (𝓝[>] 0) (𝓝 (S.nextW 0))
  rw [show S.nextW 0 = S.d 0 / S.a 0 by simp [nextW]]
  exact ht

private theorem nextF_smooth : ContDiffAt ℝ ∞ S.nextF (0, S.nextX 0, S.nextW 0) := by
  have hp : ContDiff ℝ ∞ (oldPhase : (ℝ × (E × ℝ × E) × ℝ) → ℝ × E × ℝ) := by
    unfold oldPhase
    fun_prop
  have ht : ContDiff ℝ ∞ (tangent : (ℝ × (E × ℝ × E) × ℝ) → ℝ × E × ℝ) := by
    unfold tangent
    fun_prop
  let z : ℝ × (E × ℝ × E) × ℝ := (0, S.nextX 0, S.nextW 0)
  have hf : ContDiffAt ℝ ∞ (fderiv ℝ S.F) (oldPhase z) :=
    S.Fsmooth.fderiv_right (by simp)
  have hd := (hf.comp z hp.contDiffAt).clm_apply ht.contDiffAt
  have hx : ContDiffAt ℝ ∞ (fun v : ℝ × (E × ℝ × E) × ℝ => v.2.1.2.2) z := by fun_prop
  have hw : ContDiffAt ℝ ∞ (fun v : ℝ × (E × ℝ × E) × ℝ => v.2.2) z := by fun_prop
  unfold nextF
  exact hx.prodMk (hw.prodMk hd)

private theorem nextG_smooth : ContDiffAt ℝ ∞ S.nextG (0, S.nextX 0, S.nextW 0) := by
  have hp : ContDiff ℝ ∞ (oldPhase : (ℝ × (E × ℝ × E) × ℝ) → ℝ × E × ℝ) := by
    unfold oldPhase
    fun_prop
  have ht : ContDiff ℝ ∞ (tangent : (ℝ × (E × ℝ × E) × ℝ) → ℝ × E × ℝ) := by
    unfold tangent
    fun_prop
  let z : ℝ × (E × ℝ × E) × ℝ := (0, S.nextX 0, S.nextW 0)
  have hg : ContDiffAt ℝ ∞ (fderiv ℝ S.G) (oldPhase z) :=
    S.Gsmooth.fderiv_right (by simp)
  have hd := (hg.comp z hp.contDiffAt).clm_apply ht.contDiffAt
  exact hd.sub (by fun_prop)

private theorem nextG_restoring :
    fderiv ℝ S.nextG (0, S.nextX 0, S.nextW 0) (0, 0, 1) < 0 := by
  let v : ℝ × E × ℝ := (0, 0, 1)
  let base : ℝ × E × ℝ := (1, S.fieldX 0, 0)
  let x := S.nextW 0
  let g := fderiv ℝ S.G (S.phase 0)
  have hline : HasDerivAt (fun t : ℝ => ((0 : ℝ), S.nextX 0, t)) (0, 0, 1) x :=
    (hasDerivAt_const x (0 : ℝ)).prodMk
      ((hasDerivAt_const x (S.nextX 0)).prodMk (hasDerivAt_id x))
  have hout := (S.nextG_smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x hline
  have harg : HasDerivAt (fun t : ℝ => base + t • v) v x := by
    simpa only [id_eq, one_smul] using (((hasDerivAt_id x).smul_const v).const_add base)
  have hlin := g.hasFDerivAt.comp_hasDerivAt x harg
  have he : S.nextG ∘ (fun t : ℝ => (0, S.nextX 0, t)) = g ∘ (fun t : ℝ => base + t • v) := by
    funext t
    have harg : base + t • v = (1, S.fieldX 0, t) := by simp [base, v]
    simp [harg, nextG, oldPhase, nextX, tangent, g, phase]
  have hh := hout.deriv
  rw [he, hlin.deriv] at hh
  rw [← hh]
  exact S.restoring

private def next : TailSingularSystem (E × ℝ × E) :=
  ⟨S.nextX, S.nextW, S.nextF, S.nextG,
    S.Xcontinuous.prodMk (S.wcontinuous.prodMk S.fieldX_continuous),
    S.nextW_continuous, S.nextF_smooth, S.nextG_smooth, S.nextG_restoring, S.eventually_next_ode⟩

private theorem smooth_nat (n : ℕ) :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (S : TailSingularSystem E),
      ContDiffWithinAt ℝ n S.X (Ici 0) 0 ∧ ContDiffWithinAt ℝ n S.w (Ici 0) 0 := by
  induction n with
  | zero =>
    intro E _ _ S
    exact ⟨contDiff_zero_of_rightDifferentiable S.Xcontinuous (S.ode.mono fun _ h => h.1.differentiableAt),
      contDiff_zero_of_rightDifferentiable S.wcontinuous (S.ode.mono fun _ h => h.2.differentiableAt)⟩
  | succ n ih =>
    intro E _ _ S
    have h := ih (E × ℝ × E) S.next
    have hf : ContDiffWithinAt ℝ n S.fieldX (Ici 0) 0 := h.1.snd.snd
    have hw : ContDiffWithinAt ℝ n S.nextW (Ici 0) 0 := h.2
    constructor
    · exact contDiff_succ_of_rightDerivative S.Xcontinuous hf (S.ode.mono fun _ h => h.1)
    · exact contDiff_succ_of_rightDerivative S.wcontinuous hw
        (S.eventually_phase_deriv.mono fun s hs => ((hs.snd).snd : HasDerivAt S.w (S.nextW s) s))

/-- One-sided smoothness at the singular endpoint follows from the sign
of the linearization in the degenerate direction. -/
theorem smooth_at_zero :
    ContDiffWithinAt ℝ ∞ S.X (Ici 0) 0 ∧ ContDiffWithinAt ℝ ∞ S.w (Ici 0) 0 :=
  ⟨contDiffWithinAt_infty.mpr fun n => (smooth_nat n E S).1,
    contDiffWithinAt_infty.mpr fun n => (smooth_nat n E S).2⟩

end TailSingularSystem

end

end RadialImplosion
