import ConstantViscosity.BanachScalarMaps
import RadialImplosionNumeric.JetExpressions

open LeanCert.Core RadialImplosion.Numeric Set
open scoped ContDiff

namespace ConstantViscosity

noncomputable section

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Evaluate the arithmetic expressions of the profile ODE in the
Banach algebra of continuous functions on the time interval. -/
def exprOnMaps (env : ℕ → C(K, ℝ)) : Expr → C(K, ℝ)
  | .const q => ContinuousMap.const K (q : ℝ)
  | .var n => env n
  | .add a b => exprOnMaps env a + exprOnMaps env b
  | .mul a b => exprOnMaps env a * exprOnMaps env b
  | .neg a => -exprOnMaps env a
  | .inv a => Ring.inverse (exprOnMaps env a)
  | .exp a => NormedSpace.exp (exprOnMaps env a)
  | _ => 0

theorem exprOnMaps_apply {env : ℕ → C(K, ℝ)} (e : Expr)
    (he : expressionSafe (fun s j => env j s) univ e) (s : K) :
    exprOnMaps env e s = Expr.eval (fun j => env j s) e := by
  induction e generalizing s
  case const => rfl
  case var => rfl
  case add a b ha hb =>
    simp only [exprOnMaps, ContinuousMap.add_apply, Expr.eval_add, ha he.1, hb he.2]
  case mul a b ha hb =>
    simp only [exprOnMaps, ContinuousMap.mul_apply, Expr.eval_mul, ha he.1, hb he.2]
  case neg a ha =>
    simp only [exprOnMaps, ContinuousMap.neg_apply, Expr.eval_neg, ha he]
  case inv a ha =>
    have hunit : IsUnit (exprOnMaps env a) := isUnit_of_pointwise_nonzero fun r => by
      rw [ha he.1 r]
      exact he.2 r (mem_univ _)
    simp only [exprOnMaps, ringInverse_apply hunit, Expr.eval_inv, ha he.1]
  case exp a ha =>
    simp only [exprOnMaps, normedExp_apply, Expr.eval_exp, ha he]
  all_goals contradiction

theorem exprOnMaps_smoothAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {env : E → ℕ → C(K, ℝ)} {x : E} (h : ∀ j, ContDiffAt ℝ ∞ (fun z => env z j) x)
    (e : Expr) (he : expressionSafe (fun s j => env x j s) univ e) :
    ContDiffAt ℝ ∞ (fun z => exprOnMaps (env z) e) x := by
  induction e
  case const => exact contDiffAt_const
  case var j => exact h j
  case add a b ha hb => exact (ha he.1).add (hb he.2)
  case mul a b ha hb => exact (ha he.1).mul (hb he.2)
  case neg a ha => exact (ha he).neg
  case inv a ha =>
    have hu : IsUnit (exprOnMaps (env x) a) := isUnit_of_pointwise_nonzero fun r => by
      rw [exprOnMaps_apply a he.1]
      exact he.2 r (mem_univ _)
    have hInv : ContDiffAt ℝ ∞ Ring.inverse (exprOnMaps (env x) a) := by
      obtain ⟨u, hu⟩ := hu
      rw [← hu]
      exact contDiffAt_ringInverse ℝ u
    exact hInv.comp x (ha he.1)
  case exp a ha => exact normedExp_smooth.contDiffAt.comp x (ha he)
  all_goals contradiction

end

end ConstantViscosity
