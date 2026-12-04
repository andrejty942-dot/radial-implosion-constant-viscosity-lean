import RadialImplosion.Matching
import RadialImplosion.Profile
import ConstantViscosity.Constants
import ConstantViscosity.Transport
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Metric Set

namespace RadialImplosion.Numeric

noncomputable section

private def extendTrace {n : ℕ} (v : Fin (n + 1) → State) (i : ℕ) : State :=
  if h : i < n + 1 then v ⟨i, h⟩ else 0

@[simp] private theorem extendTrace_at {n : ℕ} (v : Fin (n + 1) → State) (i : Fin (n + 1)) :
    extendTrace v i = v i := by simp [extendTrace, i.isLt]

@[simp] private theorem extendTrace_zero {n : ℕ} : extendTrace (0 : Fin (n + 1) → State) = 0 := by
  funext i
  unfold extendTrace
  split <;> rfl

def ArcTransportInput.linearBlock (A : ArcTransportInput) (n : ℕ) :
    (Parameter × (Fin (n + 1) → State)) →ₗ[ℝ] (Fin (n + 1) → State) :=
  let p := LinearMap.fst ℝ Parameter (Fin (n + 1) → State)
  let v := LinearMap.snd ℝ Parameter (Fin (n + 1) → State)
  LinearMap.pi (Fin.cases ((realMatrix A.start).toLin'.comp p - (LinearMap.proj 0).comp v)
    (fun i => (A.M i).toLin'.comp ((LinearMap.proj i.castSucc).comp v) + (A.N i).toLin'.comp p -
      (LinearMap.proj i.succ).comp v))

@[simp] theorem ArcTransportInput.linearBlock_zero (A : ArcTransportInput) {n : ℕ}
    (p : Parameter) (v : Fin (n + 1) → State) :
    A.linearBlock n (p, v) 0 = (realMatrix A.start).mulVec p - v 0 := by
  simp [ArcTransportInput.linearBlock, Matrix.toLin'_apply]

@[simp] theorem ArcTransportInput.linearBlock_succ (A : ArcTransportInput) {n : ℕ}
    (p : Parameter) (v : Fin (n + 1) → State) (i : Fin n) :
    A.linearBlock n (p, v) i.succ = (A.M i).mulVec (v i.castSucc) + (A.N i).mulVec p - v i.succ := by
  simp [ArcTransportInput.linearBlock, Matrix.toLin'_apply]

private theorem ArcTransportInput.correctedNode_zero (A : ArcTransportInput) (p : Parameter) (g : ℕ → State) :
    A.correctedNode p g 0 = (realMatrix A.start).mulVec p - g 0 := rfl

private theorem ArcTransportInput.correctedNode_succ (A : ArcTransportInput) (p : Parameter) (g : ℕ → State) (i : ℕ) :
    A.correctedNode p g (i + 1) = (A.M i).mulVec (A.correctedNode p g i) + (A.N i).mulVec p - g (i + 1) := by
  simp only [ArcTransportInput.correctedNode, ArcTransportInput.sensitivity, ArcTransportInput.nodeError,
    arcError, Matrix.toLin'_apply, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]
  abel

private theorem arc_solve_eq_correctedNode {A : ArcTransportInput} {n : ℕ}
    {p : Parameter} {v g : Fin (n + 1) → State} (h : A.linearBlock n (p, v) = g)
    (i : Fin (n + 1)) : v i = A.correctedNode p (extendTrace g) i := by
  induction i using Fin.induction with
  | zero =>
    have h₀ := congrFun h 0
    simp [ArcTransportInput.linearBlock, Matrix.toLin'_apply] at h₀
    rw [show (↑(0 : Fin (n + 1)) : ℕ) = 0 from rfl, A.correctedNode_zero]
    rw [← show extendTrace g (0 : Fin (n + 1)) = g 0 from extendTrace_at g 0] at h₀
    change (realMatrix A.start).mulVec p - v 0 = extendTrace g 0 at h₀
    rw [← h₀]
    abel
  | succ i ih =>
    have hi := congrFun h i.succ
    simp [ArcTransportInput.linearBlock, Matrix.toLin'_apply] at hi
    rw [Fin.val_succ, A.correctedNode_succ]
    rw [← show extendTrace g i.succ = g i.succ from extendTrace_at g i.succ] at hi
    change v i.castSucc = A.correctedNode p (extendTrace g) i.val at ih
    change (A.M i).mulVec (v i.castSucc) + (A.N i).mulVec p - v i.succ = extendTrace g (i.val + 1) at hi
    rw [← ih, ← hi]
    abel

private theorem extendTrace_bound {A : ArcTransportInput} {n : ℕ} {g : Fin (n + 1) → State}
    (hsize : A.rows.size = n) (hg : ∀ i : Fin (n + 1), ∀ j, |g i j| ≤ A.error i j) :
    ∀ i j, |extendTrace g i j| ≤ A.error i j := by
  intro i j
  by_cases hi : i < n + 1
  · simpa [extendTrace, hi] using hg ⟨i, hi⟩ j
  · cases i with
    | zero => omega
    | succ i =>
      have h : ¬ i < A.rows.size := by omega
      have hnone : A.rows[i]? = none := getElem?_neg A.rows i h
      simp [extendTrace, hi, ArcTransportInput.error, ArcTransportInput.row, hnone, realVector]

private theorem ArcTransportInput.correctedNode_zero_trace (A : ArcTransportInput) (p : Parameter) (i : ℕ) :
    A.correctedNode p 0 i = (A.sensitivity i).mulVec p := by
  have he : A.nodeError 0 i = 0 := by
    induction i with
    | zero => simp [ArcTransportInput.nodeError, arcError]
    | succ i ih =>
      change (A.M i).toLin' (A.nodeError 0 i) - 0 = 0
      simp [ih]
  simp [ArcTransportInput.correctedNode, he]

private abbrev Match := MatchVariable 768 4096

def matchingLinear (A B : ArcTransportInput) (D : SchurInput) (n m : ℕ) :
    MatchVariable n m →ₗ[ℝ] MatchVariable n m :=
  let p := LinearMap.fst ℝ Parameter ((Fin (n + 1) → State) × (Fin (m + 1) → State))
  let v := LinearMap.snd ℝ Parameter ((Fin (n + 1) → State) × (Fin (m + 1) → State))
  let c := (LinearMap.fst ℝ (Fin (n + 1) → State) (Fin (m + 1) → State)).comp v
  let t := (LinearMap.snd ℝ (Fin (n + 1) → State) (Fin (m + 1) → State)).comp v
  let terminal := (realMatrix D.center).toLin'.comp ((LinearMap.proj (Fin.last n)).comp c) +
    (realMatrix D.tail).toLin'.comp ((LinearMap.proj (Fin.last m)).comp t) +
    (realMatrix D.parameter).toLin'.comp p
  terminal.prod (((A.linearBlock n).comp (p.prod c)).prod
    ((B.linearBlock m).comp (p.prod t)))

private theorem matchingLinear_apply (A B : ArcTransportInput) (D : SchurInput) {n m : ℕ}
    (x : MatchVariable n m) : matchingLinear A B D n m x =
    ((realMatrix D.center).mulVec (x.2.1 (Fin.last n)) +
      (realMatrix D.tail).mulVec (x.2.2 (Fin.last m)) +
      (realMatrix D.parameter).mulVec x.1,
      A.linearBlock n (x.1, x.2.1), B.linearBlock m (x.1, x.2.2)) := by
  simp [matchingLinear, Matrix.toLin'_apply]

private theorem matchingLinear_injective {A B : ArcTransportInput} {D : SchurInput} {n m : ℕ}
    {cap : RatState} {nodeCap : ℚ} (h : TransportInequalities A B D n m cap nodeCap) :
    Function.Injective (matchingLinear A B D n m) := by
  have kernel {x : MatchVariable n m} (hx : matchingLinear A B D n m x = 0) : x = 0 := by
    rw [matchingLinear_apply] at hx
    have hc := arc_solve_eq_correctedNode (congrArg (fun z : MatchVariable n m => z.2.1) hx)
    have ht := arc_solve_eq_correctedNode (congrArg (fun z : MatchVariable n m => z.2.2) hx)
    have hc' (i : Fin (n + 1)) : x.2.1 i = (A.sensitivity i).mulVec x.1 := by
      simpa only [Prod.snd_zero, Prod.fst_zero, extendTrace_zero, ArcTransportInput.correctedNode_zero_trace] using hc i
    have ht' (i : Fin (m + 1)) : x.2.2 i = (B.sensitivity i).mulVec x.1 := by
      simpa only [Prod.snd_zero, extendTrace_zero, ArcTransportInput.correctedNode_zero_trace] using ht i
    have hs := congrArg Prod.fst hx
    change (realMatrix D.center).mulVec (x.2.1 (Fin.last n)) +
      (realMatrix D.tail).mulVec (x.2.2 (Fin.last m)) +
      (realMatrix D.parameter).mulVec x.1 = 0 at hs
    rw [hc', ht'] at hs
    have hzero : (D.matrix (A.sensitivity n)
        (B.sensitivity m)).mulVec x.1 = 0 := by
      simpa only [SchurInput.matrix, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Fin.val_last] using hs
    have hp : x.1 = 0 := (transport_schur_bijective h).1 (hzero.trans (Matrix.mulVec_zero _).symm)
    refine Prod.ext hp (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · rw [hc', hp, Matrix.mulVec_zero]
      rfl
    · rw [ht', hp, Matrix.mulVec_zero]
      rfl
  intro x y h
  apply sub_eq_zero.mp
  apply kernel
  rw [map_sub, h, sub_self]

def matchingEquiv {A B : ArcTransportInput} {D : SchurInput} {n m : ℕ}
    {cap : RatState} {nodeCap : ℚ} (h : TransportInequalities A B D n m cap nodeCap) :
    MatchVariable n m ≃L[ℝ] MatchVariable n m :=
  (LinearEquiv.ofInjectiveEndo (matchingLinear A B D n m) (matchingLinear_injective h)).toContinuousLinearEquiv

theorem matchingEquiv_apply {A B : ArcTransportInput} {D : SchurInput} {n m : ℕ}
    {cap : RatState} {nodeCap : ℚ} (h : TransportInequalities A B D n m cap nodeCap)
    (x : MatchVariable n m) : matchingEquiv h x =
    ((realMatrix D.center).mulVec (x.2.1 (Fin.last n)) +
      (realMatrix D.tail).mulVec (x.2.2 (Fin.last m)) +
      (realMatrix D.parameter).mulVec x.1,
      A.linearBlock n (x.1, x.2.1), B.linearBlock m (x.1, x.2.2)) :=
  matchingLinear_apply A B D x

theorem matching_inverse_all_bounds {A B : ArcTransportInput} {D : SchurInput} {n m : ℕ}
    {cap : RatState} {nodeCap : ℚ} (h : TransportInequalities A B D n m cap nodeCap)
    (hcap : ∀ j, cap j ≤ nodeCap) (g : MatchVariable n m)
    (hc : ∀ i : Fin (n + 1), ∀ j, |g.2.1 i j| ≤ A.error i j)
    (ht : ∀ i : Fin (m + 1), ∀ j, |g.2.2 i j| ≤ B.error i j)
    (hg : ∀ j, |g.1 j| ≤ (D.localError j : ℝ)) :
    ‖(matchingEquiv h).symm g‖ ≤ (nodeCap : ℝ) ∧
      ∀ j, |((matchingEquiv h).symm g).1 j| ≤ (cap j : ℝ) := by
  let x := (matchingEquiv h).symm g
  have hL : matchingLinear A B D n m x = g := (matchingEquiv h).apply_symm_apply g
  rw [matchingLinear_apply] at hL
  have hC := arc_solve_eq_correctedNode (congrArg (fun z : MatchVariable n m => z.2.1) hL)
  have hT := arc_solve_eq_correctedNode (congrArg (fun z : MatchVariable n m => z.2.2) hL)
  have hcSize := h.1
  have htSize := h.2.1
  have hterm := congrArg Prod.fst hL
  change (realMatrix D.center).mulVec (x.2.1 (Fin.last n)) +
    (realMatrix D.tail).mulVec (x.2.2 (Fin.last m)) +
    (realMatrix D.parameter).mulVec x.1 = g.1 at hterm
  rw [hC, hT] at hterm
  have hneg : ∀ j, |-g.1 j| ≤ (D.localError j : ℝ) := by simpa only [abs_neg] using hg
  have hzero := sub_eq_zero.mpr hterm
  rw [sub_eq_add_neg] at hzero
  change (realMatrix D.center).mulVec (A.correctedNode x.1 (extendTrace g.2.1) n) +
    (realMatrix D.tail).mulVec (B.correctedNode x.1 (extendTrace g.2.2) m) +
    (realMatrix D.parameter).mulVec x.1 + (-g.1) = 0 at hzero
  obtain ⟨hp, hleft, hright⟩ := transport_adjugate_bounds h
    (extendTrace_bound hcSize hc) (extendTrace_bound htSize ht) hneg hzero
  refine ⟨?_, hp⟩
  change ‖x‖ ≤ _
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le ?_ (max_le ?_ ?_)
  · apply (pi_norm_le_iff_of_nonempty _).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact (hp i).trans (Rat.cast_le.mpr (hcap i))
  · apply (pi_norm_le_iff_of_nonempty _).mpr
    intro i
    rw [hC]
    exact hleft i (Nat.le_of_lt_succ i.isLt)
  · apply (pi_norm_le_iff_of_nonempty _).mpr
    intro i
    rw [hT]
    exact hright i (Nat.le_of_lt_succ i.isLt)

def canonicalMatchingLinear : Match →ₗ[ℝ] Match :=
  matchingLinear centerTransport tailTransport terminalTransport 768 4096

def canonicalMatchingEquiv : Match ≃L[ℝ] Match :=
  matchingEquiv canonicalTransport_checked

theorem canonicalMatchingEquiv_apply (x : MatchVariable 768 4096) : canonicalMatchingEquiv x =
    ((realMatrix terminalTransport.center).mulVec (x.2.1 (Fin.last 768)) +
      (realMatrix terminalTransport.tail).mulVec (x.2.2 (Fin.last 4096)) +
      (realMatrix terminalTransport.parameter).mulVec x.1,
      centerTransport.linearBlock 768 (x.1, x.2.1), tailTransport.linearBlock 4096 (x.1, x.2.2)) :=
  matchingEquiv_apply canonicalTransport_checked x

theorem canonicalMatching_inverse_all_bounds (g : Match)
    (hc : ∀ i : Fin 769, ∀ j, |g.2.1 i j| ≤ centerTransport.error i j)
    (ht : ∀ i : Fin 4097, ∀ j, |g.2.2 i j| ≤ tailTransport.error i j)
    (hg : ∀ j, |g.1 j| ≤ (terminalTransport.localError j : ℝ)) :
    ‖canonicalMatchingEquiv.symm g‖ ≤ (transportNodeCap : ℝ) ∧
      ∀ j, |(canonicalMatchingEquiv.symm g).1 j| ≤ (transportParameterCap j : ℝ) :=
  matching_inverse_all_bounds canonicalTransport_checked (by
    intro j
    fin_cases j <;> norm_num [transportParameterCap, transportNodeCap]) g hc ht hg

theorem canonicalMatching_inverse_bounds (g : Match)
    (hc : ∀ i : Fin 769, ∀ j, |g.2.1 i j| ≤ centerTransport.error i j)
    (ht : ∀ i : Fin 4097, ∀ j, |g.2.2 i j| ≤ tailTransport.error i j)
    (hg : ∀ j, |g.1 j| ≤ (terminalTransport.localError j : ℝ)) :
    ‖canonicalMatchingEquiv.symm g‖ ≤ (transportNodeCap : ℝ) ∧
      |(canonicalMatchingEquiv.symm g).1 0| ≤ (transportParameterCap 0 : ℝ) :=
  let h := canonicalMatching_inverse_all_bounds g hc ht hg
  ⟨h.1, h.2 0⟩

end

end RadialImplosion.Numeric

open RadialImplosion RadialImplosion.Numeric

namespace ConstantViscosity

noncomputable section

def referenceParameter : Parameter := ![0.5387308100335, 4.134811022358, -3.403912974102]

def matchingRadius : ℝ := 1e-8

def terminalMap : Parameter → State → State :=
  fun _ => tailTerminal 0

/-- The narrower enclosure recorded by the main run, before rounding the
viscosity parameter out to the interval in Theorem 1. -/
def publishedShootingIntervals (p : Parameter) : Prop :=
  p 0 ∈ Icc 0.5387308099433038 0.5387308101236962 ∧
  p 1 ∈ Icc 4.1348110221213872 4.1348110225946128 ∧
  p 2 ∈ Icc (-3.4039129744797036) (-3.4039129737242964)

theorem publishedShootingIntervals_of_caps (x : MatchVariable 768 4096)
    (hx : ∀ j, |x.1 j| ≤ (transportParameterCap j : ℝ)) :
    publishedShootingIntervals (referenceParameter + x.1) := by
  have h₀ := abs_le.mp (hx 0)
  have h₁ := abs_le.mp (hx 1)
  have h₂ := abs_le.mp (hx 2)
  norm_num [transportParameterCap] at h₀ h₁ h₂
  change (0.5387308099433038 ≤ 0.5387308100335 + x.1 0 ∧
      0.5387308100335 + x.1 0 ≤ 0.5387308101236962) ∧
    (4.1348110221213872 ≤ 4.134811022358 + x.1 1 ∧
      4.134811022358 + x.1 1 ≤ 4.1348110225946128) ∧
    (-3.4039129744797036 ≤ -3.403912974102 + x.1 2 ∧
      -3.403912974102 + x.1 2 ≤ -3.4039129737242964)
  exact ⟨⟨by linarith [h₀.1], by linarith [h₀.2]⟩,
    ⟨by linarith [h₁.1], by linarith [h₁.2]⟩, ⟨by linarith [h₂.1], by linarith [h₂.2]⟩⟩

theorem published_matching_defect_bound (g : MatchVariable 768 4096)
    (hc : ∀ i : Fin 769, ∀ j, |g.2.1 i j| ≤ centerTransport.error i j)
    (ht : ∀ i : Fin 4097, ∀ j, |g.2.2 i j| ≤ tailTransport.error i j)
    (hg : ∀ j, |g.1 j| ≤ (terminalTransport.localError j : ℝ)) :
    ‖canonicalMatchingEquiv.symm g‖ < 1.118e-9 :=
  (canonicalMatching_inverse_bounds g hc ht hg).1.trans_lt (by norm_num [transportNodeCap])

/-- The checked linear transport gives a true root once the local bounds
are proved for the actual endpoint maps and short flows. -/
theorem match_of_local_bounds_and_log (center : ShootingArc 768) (tail : ShootingArc 4096)
    (hF : ContinuousOn (matchResidual center tail terminalMap referenceParameter)
      (closedBall 0 matchingRadius))
    (hlocal : ∀ x ∈ closedBall (0 : MatchVariable 768 4096) matchingRadius,
      let g := matchResidual center tail terminalMap referenceParameter x - canonicalMatchingEquiv x
      (∀ i : Fin 769, ∀ j, |g.2.1 i j| ≤ centerTransport.error i j) ∧
      (∀ i : Fin 4097, ∀ j, |g.2.2 i j| ≤ tailTransport.error i j) ∧
      (∀ j, |g.1 j| ≤ (terminalTransport.localError j : ℝ))) :
    ∃ x ∈ closedBall (0 : MatchVariable 768 4096) matchingRadius,
      matchResidual center tail terminalMap referenceParameter x = 0 ∧
        (referenceParameter + x.1) 0 ∈ epsilonInterval ∧
        (referenceParameter + x.1) 2 < 0 ∧ publishedShootingIntervals (referenceParameter + x.1) := by
  let F := matchResidual center tail terminalMap referenceParameter
  let L := canonicalMatchingEquiv
  have hdefect (x : MatchVariable 768 4096) (hx : x ∈ closedBall 0 matchingRadius) :
      ‖L.symm (F x - L x)‖ < matchingRadius := by
    obtain ⟨hc, ht, hg⟩ := hlocal x hx
    exact (published_matching_defect_bound _ hc ht hg).trans
      (by norm_num [matchingRadius])
  obtain ⟨x, hx, hz⟩ := exists_zero_of_defect_bound F L matchingRadius
    (by norm_num [matchingRadius]) hF hdefect
  obtain ⟨hc, ht, hg⟩ := hlocal x hx
  have hcaps := (canonicalMatching_inverse_all_bounds _ hc ht hg).2
  change ∀ j, |(L.symm (F x - L x)).1 j| ≤ (transportParameterCap j : ℝ) at hcaps
  have he : L.symm (F x - L x) = -x := by
    rw [hz, zero_sub, map_neg, ContinuousLinearEquiv.symm_apply_apply]
  rw [he] at hcaps
  have hp := publishedShootingIntervals_of_caps x (by simpa only [Prod.fst_neg, Pi.neg_apply, abs_neg] using hcaps)
  refine ⟨x, hx, hz, ?_, ?_, hp⟩
  · exact ⟨(by norm_num : (0.53873080994 : ℝ) ≤ 0.5387308099433038).trans hp.1.1,
      hp.1.2.trans (by norm_num)⟩
  · exact hp.2.2.2.trans_lt (by norm_num)

theorem match_of_local_bounds (center : ShootingArc 768) (tail : ShootingArc 4096)
    (hF : ContinuousOn (matchResidual center tail terminalMap referenceParameter)
      (closedBall 0 matchingRadius))
    (hlocal : ∀ x ∈ closedBall (0 : MatchVariable 768 4096) matchingRadius,
      let g := matchResidual center tail terminalMap referenceParameter x - canonicalMatchingEquiv x
      (∀ i : Fin 769, ∀ j, |g.2.1 i j| ≤ centerTransport.error i j) ∧
      (∀ i : Fin 4097, ∀ j, |g.2.2 i j| ≤ tailTransport.error i j) ∧
      (∀ j, |g.1 j| ≤ (terminalTransport.localError j : ℝ))) :
    ∃ x ∈ closedBall (0 : MatchVariable 768 4096) matchingRadius,
      matchResidual center tail terminalMap referenceParameter x = 0 ∧
        (referenceParameter + x.1) 0 ∈ epsilonInterval ∧
        (referenceParameter + x.1) 2 < 0 := by
  obtain ⟨x, hx, hr, hε, hB, _⟩ := match_of_local_bounds_and_log center tail hF hlocal
  exact ⟨x, hx, hr, hε, hB⟩

end

end ConstantViscosity

