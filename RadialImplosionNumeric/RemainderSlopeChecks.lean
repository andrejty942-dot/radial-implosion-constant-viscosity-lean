import RadialImplosionNumeric.ExpressionFieldBounds
import RadialImplosionNumeric.ShortFlowCoefficientEnclosures
import RadialImplosionNumeric.TransportEnclosure

open LeanCert.Core LeanCert.Engine Set
open scoped ContDiff

namespace RadialImplosion.Numeric

structure ShortFlowFieldBounds where
  state : ℚ
  parameter : ℚ

def shortFlowFieldBounds (e : Fin 3 → Expr) (env : IntervalEnv) (h : ℚ) :
    Option ShortFlowFieldBounds := do
  let a ← fieldRowBounds (e 0) env
  let b ← fieldRowBounds (e 1) env
  let c ← fieldRowBounds (e 2) env
  return ⟨h * max a.stateNormBound (max b.stateNormBound c.stateNormBound),
    h * max a.parameter.maxAbs (max b.parameter.maxAbs c.parameter.maxAbs)⟩

/-- The radius-independent bounds for variations of the integral
remainder, before applying the inverse output frame. -/
def shortFlowRemainderSlope (J : AffineStateJets 4) (n : ℕ)
    (F : ShortFlowFieldBounds) (i : Fin 3) : ℚ :=
  let B := AffineJet.read (J i) (n + 1)
  let U := (expIntervalRounded (IntervalRat.singleton F.state)).hi
  shortFlowStateSlope B * U * (2 + F.parameter) + (B.slope 0).maxAbs

def shortFlowRemainderSlopeBounds (e : Fin 3 → Expr) (T P aux : IntervalRat) (h : ℚ)
    (tube : Box) (env : IntervalEnv) (n : ℕ) : Option RatState := do
  let F ← shortFlowFieldBounds e env h
  let J ← shortFlowTubeJets e T P aux h tube (n + 1)
  return shortFlowRemainderSlope J n F

private def slopeRadiusInterval (C : ℚ) : IntervalRat :=
  let d := (1 / 10 ^ (8 : ℕ) : ℚ) * |C|
  ⟨-d, d, by dsimp [d]; exact neg_le_self (by positivity)⟩

def remainderWithSlope (R : StateJets) (D : RatState) (n : ℕ) : StateJets :=
  fun i => (Array.replicate (n + 1) (IntervalRat.singleton 0)).push
    ((readJet (R i) (n + 1)).add (slopeRadiusInterval (D i)))

theorem remainderWithSlope_maxAbs_le (R : StateJets) (D : RatState) (n : ℕ) (i : Fin 3) :
    (readJet (remainderWithSlope R D n i) (n + 1)).maxAbs ≤
      (readJet (R i) (n + 1)).maxAbs + (1 / 10 ^ (8 : ℕ) : ℚ) * |D i| := by
  let I := readJet (R i) (n + 1)
  let d := (1 / 10 ^ (8 : ℕ) : ℚ) * |D i|
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  simp only [remainderWithSlope, readJet, Array.getElem?_push, Array.size_replicate,
    ite_eq_left rfl, ite_true, Option.getD_some]
  change max (|I.lo + -d|) (|I.hi + d|) ≤ max (|I.lo|) (|I.hi|) + d
  apply max_le
  · exact (abs_add_le _ _).trans (by rw [abs_neg, abs_of_nonneg hd]; gcongr; exact le_max_left _ _)
  · exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hd]; gcongr; exact le_max_right _ _)

theorem remainderWithSlope_sound {R : StateJets} {D : RatState} {n : ℕ} {a b : ℝ}
    (i : Fin 3) (ha : a ∈ readJet (R i) (n + 1))
    (hb : |b - a| ≤ (D i : ℝ) * (1 / 10 ^ (8 : ℕ) : ℝ)) :
    b ∈ readJet (remainderWithSlope R D n i) (n + 1) := by
  have h : |b - a| ≤ |(D i : ℝ)| * (1 / 10 ^ (8 : ℕ) : ℝ) :=
    hb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by norm_num))
  simp only [remainderWithSlope, readJet, Array.getElem?_push, Array.size_replicate,
    ite_eq_left rfl, ite_true, Option.getD_some]
  have hb' : b - a ∈ slopeRadiusInterval (D i) := by
    rw [IntervalRat.mem_def, slopeRadiusInterval]
    push_cast
    rw [mul_comm (1 / 10 ^ (8 : ℕ) : ℝ)]
    exact abs_le.mp h
  have hmem := IntervalRat.mem_add ha hb'
  rwa [add_sub_cancel] at hmem

end RadialImplosion.Numeric
