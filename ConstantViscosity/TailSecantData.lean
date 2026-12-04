import ConstantViscosity.TailAffine

open LeanCert.Core RadialImplosion RadialImplosion.Numeric

namespace ConstantViscosity.TailSecantVerification

open TailStartVerification

def secantRadius : ℚ := 1 / 10 ^ 18
def radiusQ : ℚ := 1 / 100000000

def directionBox (j : Fin 3) : Dir :=
  ⟨diBox' (referenceTailParameter j) radiusQ, ⟨-diScale, diScale⟩, DI.zero⟩

def curvatureBound (j : Fin 3) : ℚ :=
  (tailDEndpoint (directionBox 0) (directionBox 1) (directionBox 2) j).e.toInterval.maxAbs

theorem directionBox_exp_bounds :
    (directionBox 1).neg.x.absMax ≤ 10 * diScale ∧
      ((Dir.const (2 / 3)).mul (directionBox 1)).x.absMax ≤ 10 * diScale := by
  decide +native

def directionSign (positive : Bool) : ℚ := if positive then secantRadius else -secantRadius

def shiftedParameter (j : Fin 3) (positive : Bool) (k : Fin 3) : ℚ :=
  referenceTailParameter k + if k = j then directionSign positive else 0

def pointBox (p : Fin 3 → ℚ) (j : Fin 3) : IntervalRat :=
  (tailDEndpoint (Dir.const (p 0)) (Dir.const (p 1)) (Dir.const (p 2)) j).x.toInterval

theorem shiftedParameter_exp_bounds (j : Fin 3) (b : Bool) :
    let L := Dir.const (shiftedParameter j b 1)
    L.neg.x.absMax ≤ 10 * diScale ∧ ((Dir.const (2 / 3)).mul L).x.absMax ≤ 10 * diScale := by
  cases b <;> fin_cases j <;> decide +native

def secantBox (i j : Fin 3) : IntervalRat :=
  (IntervalRat.singleton (1 / (2 * secantRadius))).mul
    ((pointBox (shiftedParameter j true) i).add (pointBox (shiftedParameter j false) i).neg)

def derivativeBox (i j : Fin 3) : IntervalRat :=
  let d := secantRadius * |curvatureBound i|
  (secantBox i j).add ⟨-d, d, neg_le_self (by dsimp [d, secantRadius]; positivity)⟩

def tailSecantBudget (i : Fin 3) : ℚ :=
  let offset := (tailReferenceEnclosure i).add (IntervalRat.singleton (- (ArcKind.tail.reference 0).node i))
  let slopeError j := ((derivativeBox i j).add (IntervalRat.singleton (-tailTransport.start i j))).maxAbs
  offset.maxAbs + radiusQ * (∑ j : Fin 3, slopeError j) +
    radiusQ ^ 2 * curvatureBound i + tailEndpointError i

set_option maxHeartbeats 0 in
theorem tailSecantBudget_checked : ∀ i, tailSecantBudget i ≤ tailTransport.startError i := by
  decide +native

end ConstantViscosity.TailSecantVerification
