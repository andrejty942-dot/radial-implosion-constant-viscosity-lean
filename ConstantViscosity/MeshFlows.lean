import ConstantViscosity.CanonicalResidual
import RadialImplosion.AffineMesh

open LeanCert.Core Metric RadialImplosion Set
open scoped ContDiff

namespace ConstantViscosity

noncomputable section

def transportDenominator (k : ArcKind) (t : ℝ) (z : State) : ℝ :=
  match k with
  | .center | .alternateCenter => b 0 + z 0 / 16
  | .tail | .alternateTail => 1 + (-1 / t) * z 1 / b 0

private theorem field_safe_at {k : ArcKind} {i : Fin k.count} {e t : ℝ} {z : State}
    (he : e ∈ parameterBox) (ht : t ∈ k.stepTime i) (hz : z ∈ boxSet (k.tubeRow i).tube)
    (j : Fin 3) : RadialImplosion.Numeric.expressionSafe
      (fun p : ℝ × State => realEnv e p.1 p.2) {(t, z)} (fieldExpr k j) :=
  fieldExpr_safe_on (k := k) (i := i) (fun _ _ => he)
    (fun p hp => by obtain rfl := mem_singleton_iff.mp hp; exact ht)
    (fun p hp => by obtain rfl := mem_singleton_iff.mp hp; exact hz) j

private theorem field_smooth_at [ProfileNormalization] {k : ArcKind} {i : Fin k.count}
    {t : ℝ} {z : State} (he : epsilon ∈ parameterBox)
    (ht : t ∈ k.stepTime i) (hz : z ∈ boxSet (k.tubeRow i).tube) :
    ContDiffAt ℝ ∞ (Function.uncurry (field k)) (t, z) := by
  have henv (j : ℕ) : ContDiffAt ℝ ∞ (fun p : ℝ × State => realEnv epsilon p.1 p.2 j) (t, z) := by
    rcases j with _ | _ | _ | _ | _ | _ | j <;> simp only [realEnv] <;> fun_prop
  apply contDiffAt_pi.mpr
  intro j
  simpa only [Function.uncurry, fieldExpr_eval] using RadialImplosion.Numeric.expression_contDiffAt
    (mem_singleton (t, z)) henv (fieldExpr k j) (field_safe_at he ht hz j)

private theorem transportDenominator_ne {k : ArcKind} {i : Fin k.count} {e t : ℝ} {z : State}
    (he : e ∈ parameterBox) (ht : t ∈ k.stepTime i) (hz : z ∈ boxSet (k.tubeRow i).tube) :
    transportDenominator k t z ≠ 0 := by
  have hc : k = .center ∨ k = .alternateCenter → b 0 + z 0 / 16 ≠ 0 := by
    rintro (rfl | rfl)
    all_goals
      have h := (field_safe_at he ht hz 2).1.2.2.2 (t, z) (mem_singleton _)
      change Expr.eval (realEnv e t z)
        (.add (.const (4 / 5)) (.mul (.var 2) (.inv (.const 16)))) ≠ 0 at h
      simpa [b_zero, realEnv, Expr.eval_add, Expr.eval_const,
        Expr.eval_var, Expr.eval_mul, Expr.eval_inv, div_eq_mul_inv] using h
  have hT : k = .tail ∨ k = .alternateTail → 1 + (-1 / t) * z 1 / b 0 ≠ 0 := by
    rintro (rfl | rfl)
    all_goals
      have h := (field_safe_at he ht hz 0).2.2.2 (t, z) (mem_singleton _)
      change Expr.eval (realEnv e t z)
        (.add (.const 1) (.mul (.mul (.mul (.const (-1)) (.inv (.var 1))) (.var 3))
          (.inv (.const (4 / 5))))) ≠ 0 at h
      simpa [b_zero, realEnv, Expr.eval_add, Expr.eval_const,
        Expr.eval_var, Expr.eval_mul, Expr.eval_inv, div_eq_mul_inv] using h
  cases k
  · exact hc (Or.inl rfl)
  · exact hT (Or.inl rfl)
  · exact hc (Or.inr rfl)
  · exact hT (Or.inr rfl)

private theorem glue_nonempty_mesh {m : ℕ} (hm : 0 < m) {start h : ℝ} (hh : 0 < h)
    {f : ℝ → State → State} (z : Fin m → ℝ → State)
    (hODE : ∀ (i : Fin m) u, u ∈ Icc (0 : ℝ) 1 →
      HasDerivWithinAt (z i) (h • f (start + h * (i : ℕ) + h * u) (z i u)) (Icc 0 1) u)
    (hjoin : ∀ i j : Fin m, j.val = i.val + 1 → z i 1 = z j 0)
    (hfield : ∀ (i : Fin m) u, u ∈ Icc (0 : ℝ) 1 →
      ContDiffAt ℝ ∞ (Function.uncurry f) (start + h * (i : ℕ) + h * u, z i u)) :
    ∃ y : ℝ → State,
      (∀ (i : Fin m) u, u ∈ Icc (0 : ℝ) 1 → y (start + h * (i : ℕ) + h * u) = z i u) ∧
      ContDiffOn ℝ ∞ y (Icc start (start + h * (m : ℝ))) ∧
      (∀ t ∈ Icc start (start + h * (m : ℝ)),
        HasDerivWithinAt y (f t (y t)) (Icc start (start + h * (m : ℝ))) t) ∧
      ∀ t ∈ Icc start (start + h * (m : ℝ)),
        ∃ (i : Fin m) (u : ℝ), u ∈ Icc (0 : ℝ) 1 ∧ t = start + h * (i : ℕ) + h * u := by
  cases m with
  | zero => omega
  | succ n =>
    obtain ⟨y, hs, hd, he⟩ := exists_smooth_solution_on_affine_mesh hh z hODE
      (fun i => hjoin i.castSucc i.succ rfl) hfield
    exact ⟨y, hs, hd, he, fun _ ht => mem_affine_mesh_step hh ht⟩

private theorem scaledTime_eq (k : ArcKind) (i : ℕ) (u : ℝ) :
    scaledTime k i u = (k.start : ℝ) + (k.step : ℝ) * (i : ℝ) + (k.step : ℝ) * u := by
  push_cast [scaledTime, ArcKind.nodeTime]
  ring

/-- A zero of the discrete trajectory equations joins the actual short
flows into a smooth solution across the whole mesh. -/
theorem mesh_flow_of_residual_zero [ProfileNormalization] (k : ArcKind) (input : Parameter → State)
    {δ : Parameter} {v : Fin (k.count + 1) → State} (hδ : ‖δ‖ ≤ matchingRadius)
    (hv : ‖v‖ ≤ matchingRadius) (he : epsilon = (referenceParameter + δ) 0)
    (hroot : (canonicalArc k input).residual (referenceParameter + δ) v = 0) :
    let start : ℝ := k.start
    let finish : ℝ := k.nodeTime k.count
    ∃ y : ℝ → State, y start = input (referenceParameter + δ) ∧
      y finish = (canonicalArc k input).node v (Fin.last k.count) ∧
      ContDiffOn ℝ ∞ y (Icc start finish) ∧
      (∀ t ∈ Icc start finish, HasDerivWithinAt y (field k t (y t)) (Icc start finish) t) ∧
      ∀ t ∈ Icc start finish, transportDenominator k t (y t) ≠ 0 := by
  let A := canonicalArc k input
  let p := referenceParameter + δ
  have hparam : epsilon ∈ parameterBox := he.symm ▸ parameter_mem_of_displacement hδ
  obtain ⟨hstart, hnodes⟩ := (A.residual_zero_iff p v).mp hroot
  let z (i : Fin k.count) := stepCurve k i (p 0, A.node v i.castSucc)
  have hz (i : Fin k.count) : IsStepCurve k i (p 0, A.node v i.castSucc) (z i) :=
    stepCurve_spec k i (canonicalArc_step_input k input hδ hv i)
  have hcount : 0 < k.count := by cases k <;> decide
  have hstep : 0 < (k.step : ℝ) := by cases k <;> norm_num [ArcKind.step]
  have hjoin (i j : Fin k.count) (hij : j.val = i.val + 1) : z i 1 = z j 0 := by
    have hidx : i.succ = j.castSucc := Fin.ext hij.symm
    rw [(hz j).1]
    exact (hnodes i).trans (congrArg (A.node v) hidx)
  obtain ⟨y, hy, hSmooth, hODE, hcover⟩ := glue_nonempty_mesh hcount hstep (f := field k)
    (start := (k.start : ℝ)) z (fun i u hu => by
      rw [← scaledTime_eq]
      have h := (hz i).2.2.2 u hu
      change HasDerivWithinAt (z i) (stepRhs k i ((referenceParameter + δ) 0) u (z i u))
        (Icc 0 1) u at h
      rw [← he, stepRhs_eq] at h
      exact h) hjoin (fun i u hu => by
        rw [← scaledTime_eq]
        exact field_smooth_at hparam (scaledTime_mem k i hu) ((hz i).2.1 hu))
  let i₀ : Fin k.count := ⟨0, hcount⟩
  let i₁ : Fin k.count := ⟨k.count - 1, Nat.sub_lt hcount (by decide)⟩
  have hlast : i₁.succ = Fin.last k.count := Fin.ext (Nat.sub_add_cancel (by omega))
  have hend : (k.start : ℝ) + (k.step : ℝ) * (k.count : ℝ) = (k.nodeTime k.count : ℝ) := by
    push_cast [ArcKind.nodeTime]
    ring
  rw [hend] at hSmooth hODE hcover
  have he₀ : y (k.start : ℝ) = z i₀ 0 := by simpa [i₀] using hy i₀ 0 (by norm_num)
  have he₁ : y (k.nodeTime k.count : ℝ) = z i₁ 1 := by
    have hcast : ((i₁ : ℕ) : ℝ) + 1 = k.count := by
      exact_mod_cast (show (i₁ : ℕ) + 1 = k.count from Nat.sub_add_cancel (by omega))
    have hf : (k.start : ℝ) + (k.step : ℝ) * (i₁ : ℕ) + (k.step : ℝ) * 1 =
        (k.nodeTime k.count : ℝ) := by rw [← hend, ← hcast]; ring
    simpa only [hf] using hy i₁ 1 (by norm_num)
  refine ⟨y, he₀.trans ((hz i₀).1.trans hstart.symm), he₁.trans ?_, hSmooth, hODE, ?_⟩
  · exact (hnodes i₁).trans (congrArg (A.node v) hlast)
  · intro t ht
    obtain ⟨i, u, hu, rfl⟩ := hcover t ht
    rw [hy i u hu, ← scaledTime_eq]
    exact transportDenominator_ne hparam (scaledTime_mem k i hu) ((hz i).2.1 hu)

end

end ConstantViscosity
