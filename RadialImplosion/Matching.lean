module

public import RadialImplosion.Scaling
public import FixedPointTheorems.brouwer
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel

@[expose] public section

open Metric Set
open scoped Topology

namespace RadialImplosion

noncomputable section

/-- The box norm in the manuscript is the product sup norm. The strict
defect bound already implies that the Newton map preserves its closed ball. -/
theorem exists_zero_of_defect_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : E → E) (L : E ≃L[ℝ] E) (r : ℝ) (hr : 0 ≤ r)
    (hF : ContinuousOn F (closedBall 0 r))
    (hdefect : ∀ x ∈ closedBall 0 r, ‖L.symm (F x - L x)‖ < r) :
    ∃ x ∈ closedBall 0 r, F x = 0 := by
  let step : E → E := fun x => x - L.symm (F x)
  have hstep : ContinuousOn step (closedBall 0 r) :=
    continuous_id.continuousOn.sub (L.symm.continuous.comp_continuousOn hF)
  have hself : MapsTo step (closedBall 0 r) (closedBall 0 r) := by
    intro x hx
    have heq : step x = -L.symm (F x - L x) := by
      dsimp [step]
      rw [map_sub, L.symm_apply_apply, neg_sub]
    rw [mem_closedBall, dist_zero_right, heq, norm_neg]
    exact (hdefect x hx).le
  let g : C(closedBall (0 : E) r, closedBall (0 : E) r) :=
    ⟨fun x => ⟨step x, hself x.property⟩,
      (continuousOn_iff_continuous_domRestrict.mp hstep).subtype_mk
        (fun x => hself x.property)⟩
  obtain ⟨x, hx⟩ := brouwer_fixed_point (closedBall (0 : E) r) (convex_closedBall 0 r)
    (isCompact_closedBall 0 r) ⟨0, mem_closedBall_self hr⟩ g
  have heq : x.val - L.symm (F x.val) = x.val := congrArg Subtype.val hx
  refine ⟨x.val, x.property, L.symm.injective ?_⟩
  rw [map_zero]
  exact sub_eq_self.mp heq

abbrev State := Fin 3 → ℝ
abbrev Parameter := Fin 3 → ℝ

/-- Each short flow acts on the unframed coordinates. The QR computations
provide candidates for the frames, which are required to be invertible. -/
structure ShootingArc (n : ℕ) where
  input : Parameter → State
  center : Fin (n + 1) → State
  frame : Fin (n + 1) → State ≃ₗ[ℝ] State
  initial_frame : frame 0 = LinearEquiv.refl ℝ State
  flow : Fin n → Parameter → State → State

def ShootingArc.node {n : ℕ} (arc : ShootingArc n)
    (v : Fin (n + 1) → State) (i : Fin (n + 1)) : State :=
  arc.center i + arc.frame i (v i)

def ShootingArc.residual {n : ℕ} (arc : ShootingArc n) (p : Parameter)
    (v : Fin (n + 1) → State) : Fin (n + 1) → State :=
  Fin.cases (arc.input p - arc.node v 0)
    (fun i => (arc.frame i.succ).symm (arc.flow i p (arc.node v i.castSucc) - arc.node v i.succ))

theorem ShootingArc.residual_zero_iff {n : ℕ} (arc : ShootingArc n) (p : Parameter)
    (v : Fin (n + 1) → State) :
    arc.residual p v = 0 ↔ arc.input p = arc.node v 0 ∧
      ∀ i : Fin n, arc.flow i p (arc.node v i.castSucc) = arc.node v i.succ := by
  constructor
  · intro h
    have h₀ := congrFun h 0
    change arc.input p - arc.node v 0 = 0 at h₀
    refine ⟨sub_eq_zero.mp h₀, fun i => ?_⟩
    have hi := congrFun h i.succ
    change (arc.frame i.succ).symm
      (arc.flow i p (arc.node v i.castSucc) - arc.node v i.succ) = 0 at hi
    apply sub_eq_zero.mp
    apply (arc.frame i.succ).symm.injective
    rwa [map_zero]
  · rintro ⟨h₀, hi⟩
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp [ShootingArc.residual, h₀]
    · simp [ShootingArc.residual, hi i]

abbrev MatchVariable (nc nt : ℕ) :=
  Parameter × (Fin (nc + 1) → State) × (Fin (nt + 1) → State)

/-- The first component is the terminal equation; the two subsequent
components are the initial and short-flow equations for the two arcs. -/
def matchResidual {nc nt : ℕ} (center : ShootingArc nc) (tail : ShootingArc nt)
    (terminal : Parameter → State → State) (pStar : Parameter)
    (x : MatchVariable nc nt) : MatchVariable nc nt :=
  let p := pStar + x.1
  (terminal p (tail.node x.2.2 (Fin.last nt)) - center.node x.2.1 (Fin.last nc),
    center.residual p x.2.1, tail.residual p x.2.2)

theorem match_residual_zero_iff {nc nt : ℕ} (center : ShootingArc nc)
    (tail : ShootingArc nt) (terminal : Parameter → State → State) (pStar : Parameter)
    (x : MatchVariable nc nt) :
    matchResidual center tail terminal pStar x = 0 ↔
      terminal (pStar + x.1) (tail.node x.2.2 (Fin.last nt)) =
        center.node x.2.1 (Fin.last nc) ∧
      center.residual (pStar + x.1) x.2.1 = 0 ∧
      tail.residual (pStar + x.1) x.2.2 = 0 := by
  change (_, _, _) = ((0 : Parameter), 0, 0) ↔ _
  simp only [Prod.mk.injEq, sub_eq_zero]

/-- The existence step of §3, with the exact flow relations and terminal
matching in the conclusion. The tube and defect bounds remain hypotheses. -/
theorem exists_match_of_defect_bound {nc nt : ℕ} (center : ShootingArc nc)
    (tail : ShootingArc nt) (terminal : Parameter → State → State) (pStar : Parameter)
    (L : MatchVariable nc nt ≃L[ℝ] MatchVariable nc nt) {r : ℝ} (hr : 0 ≤ r)
    (hF : ContinuousOn (matchResidual center tail terminal pStar) (closedBall 0 r))
    (hdefect : ∀ x ∈ closedBall 0 r,
      ‖L.symm (matchResidual center tail terminal pStar x - L x)‖ < r) :
    ∃ x ∈ closedBall (0 : MatchVariable nc nt) r,
      let p := pStar + x.1
      (center.input p = center.node x.2.1 0) ∧
      (∀ i, center.flow i p (center.node x.2.1 i.castSucc) = center.node x.2.1 i.succ) ∧
      (tail.input p = tail.node x.2.2 0) ∧
      (∀ i, tail.flow i p (tail.node x.2.2 i.castSucc) = tail.node x.2.2 i.succ) ∧
      terminal p (tail.node x.2.2 (Fin.last nt)) = center.node x.2.1 (Fin.last nc) := by
  obtain ⟨x, hx, hroot⟩ :=
    exists_zero_of_defect_bound (matchResidual center tail terminal pStar) L r hr hF hdefect
  obtain ⟨hterminal, hc, ht⟩ := (match_residual_zero_iff center tail terminal pStar x).mp hroot
  obtain ⟨hc₀, hci⟩ := (center.residual_zero_iff _ _).mp hc
  obtain ⟨ht₀, hti⟩ := (tail.residual_zero_iff _ _).mp ht
  exact ⟨x, hx, hc₀, hci, ht₀, hti, hterminal⟩

/-- One block-elimination recurrence from equation (3.2). -/
def arcSensitivity (start : Parameter →ₗ[ℝ] State)
    (M : ℕ → State →ₗ[ℝ] State) (N : ℕ → Parameter →ₗ[ℝ] State) :
    ℕ → Parameter →ₗ[ℝ] State
  | 0 => start
  | i + 1 => (M i).comp (arcSensitivity start M N i) + N i

def arcError (M : ℕ → State →ₗ[ℝ] State) (g : ℕ → State) : ℕ → State
  | 0 => -g 0
  | i + 1 => M i (arcError M g i) - g (i + 1)

theorem arc_elimination (start : Parameter →ₗ[ℝ] State)
    (M : ℕ → State →ₗ[ℝ] State) (N : ℕ → Parameter →ₗ[ℝ] State)
    (g v : ℕ → State) (δp : Parameter) (h₀ : v 0 = start δp - g 0)
    (hstep : ∀ i, v (i + 1) = M i (v i) + N i δp - g (i + 1)) (i : ℕ) :
    v i = arcSensitivity start M N i δp + arcError M g i := by
  induction i with
  | zero => simpa [arcSensitivity, arcError, sub_eq_add_neg] using h₀
  | succ i ih =>
    rw [hstep, ih]
    simp only [arcSensitivity, arcError, LinearMap.add_apply, LinearMap.comp_apply, map_add]
    abel

theorem schur_elimination (Sc St : Parameter →ₗ[ℝ] State)
    (Jc Jt : State →ₗ[ℝ] State) (Jp : Parameter →ₗ[ℝ] State)
    (p : Parameter) (ec et g : State)
    (h : Jc (Sc p + ec) + Jt (St p + et) + Jp p + g = 0) :
    (Jc.comp Sc + Jt.comp St + Jp) p = -(g + Jc ec + Jt et) := by
  apply eq_neg_of_add_eq_zero_left
  simp only [LinearMap.add_apply, LinearMap.comp_apply]
  simp only [map_add] at h
  rw [← h]
  abel

end

end RadialImplosion
