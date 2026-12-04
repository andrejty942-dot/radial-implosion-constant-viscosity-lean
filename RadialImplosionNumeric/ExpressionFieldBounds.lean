import RadialImplosionNumeric.StateBoxes
import LeanCert.Engine.AD.Dyadic
import Mathlib.Tactic

open LeanCert.Core LeanCert.Engine Set

namespace RadialImplosion.Numeric

private def derivativeConfig : DyadicConfig := { precision := -80, taylorDepth := 16 }

def fieldPartialBound (e : Expr) (B : IntervalEnv) (j : ℕ) : Option IntervalRat :=
  match derivIntervalDyadicCheckedOfRat e B j derivativeConfig with
  | .ok D => some D.toIntervalRat
  | .error _ => none

theorem fieldPartialBound_sound {e : Expr} {B : IntervalEnv} {ρ : ℕ → ℝ} {j : ℕ} {D : IntervalRat}
    (hρ : ∀ k, ρ k ∈ B k) (hD : fieldPartialBound e B j = some D) :
    deriv (Expr.evalAlong e ρ j) (ρ j) ∈ D := by
  unfold fieldPartialBound at hD
  cases he : derivIntervalDyadicCheckedOfRat e B j derivativeConfig with
  | error => simp [he] at hD
  | ok I =>
    simp only [he, Option.some.injEq] at hD
    rw [← hD]
    exact IntervalDyadic.mem_toIntervalRat.mp <|
      derivIntervalDyadicCheckedOfRat_correct e ρ B j derivativeConfig I (ρ j) (hρ j) hρ he

structure FieldRowBounds where
  state : Box
  parameter : IntervalRat

/-- One row of the linearization, including the parameter column. -/
def fieldRowBounds (e : Expr) (B : IntervalEnv) : Option FieldRowBounds := do
  let d₀ ← fieldPartialBound e B 2
  let d₁ ← fieldPartialBound e B 3
  let d₂ ← fieldPartialBound e B 4
  let dθ ← fieldPartialBound e B 0
  return ⟨![d₀, d₁, d₂], dθ⟩

theorem fieldRowBounds_sound {e : Expr} {B : IntervalEnv} {ρ : ℕ → ℝ} {D : FieldRowBounds}
    (hρ : ∀ k, ρ k ∈ B k) (hD : fieldRowBounds e B = some D) :
    (∀ j : Fin 3, deriv (Expr.evalAlong e ρ (2 + j.val)) (ρ (2 + j.val)) ∈ D.state j) ∧
      deriv (Expr.evalAlong e ρ 0) (ρ 0) ∈ D.parameter := by
  unfold fieldRowBounds at hD
  cases h₀ : fieldPartialBound e B 2 <;> simp [h₀] at hD
  cases h₁ : fieldPartialBound e B 3 <;> simp [h₁] at hD
  cases h₂ : fieldPartialBound e B 4 <;> simp [h₂] at hD
  cases hθ : fieldPartialBound e B 0 <;> simp [hθ] at hD
  subst D
  refine ⟨fun j => ?_, fieldPartialBound_sound hρ hθ⟩
  fin_cases j
  · exact fieldPartialBound_sound hρ h₀
  · exact fieldPartialBound_sound hρ h₁
  · exact fieldPartialBound_sound hρ h₂

def FieldRowBounds.stateNormBound (D : FieldRowBounds) : ℚ :=
  (D.state 0).maxAbs + (D.state 1).maxAbs + (D.state 2).maxAbs

theorem scaledStateRowNorm_le {e : Expr} {B : IntervalEnv} {ρ : ℕ → ℝ} {D : FieldRowBounds}
    {step : ℚ} (hstep : 0 ≤ step) (hρ : ∀ k, ρ k ∈ B k)
    (hD : fieldRowBounds e B = some D) (hnorm : step * D.stateNormBound ≤ 4) :
    ∑ j : Fin 3, |(step : ℝ) * deriv (Expr.evalAlong e ρ (2 + j.val)) (ρ (2 + j.val))| ≤ 4 := by
  have hstep' : 0 ≤ (step : ℝ) := by exact_mod_cast hstep
  have hb := (fieldRowBounds_sound hρ hD).1
  simp only [abs_mul, abs_of_nonneg hstep', ← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => IntervalRat.abs_le_maxAbs (hb j)) hstep').trans
  rw [Fin.sum_univ_three]
  exact_mod_cast hnorm

end RadialImplosion.Numeric
