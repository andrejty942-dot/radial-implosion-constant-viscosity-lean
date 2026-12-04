import ConstantViscosity.ShortFlowAffine

open LeanCert.Core RadialImplosion RadialImplosion.Numeric

namespace ConstantViscosity
def stepWideJets (k : ArcKind) (T : IntervalRat)
    (B : StateBox) (n : ℕ) : Option (AffineStateJets 4) :=
  shortFlowTubeJets (fieldExpr k) T parameterBox (roundJetInterval matchLogBox) k.step B n


def stepInputTaylor (k : ArcKind) (i : Fin k.count) (n : ℕ) :
    Option (AffineStateJets 4) :=
  stepWideJets k (IntervalRat.singleton (k.nodeTime i)) (k.tubeRow i).initial n

def stepTubeTaylor (k : ArcKind) (i : Fin k.count) (n : ℕ) :
    Option (AffineStateJets 4) :=
  stepWideJets k (k.stepTime i) (k.tubeRow i).tube n


def stateVariationCap (F : ShortFlowFieldBounds) (A : AffineBox 4) : ℚ :=
  shortFlowStateSlope A * (expIntervalRounded (IntervalRat.singleton F.state)).hi

def parameterVariationCap (F : ShortFlowFieldBounds) (A : AffineBox 4) : ℚ :=
  stateVariationCap F A * F.parameter + (A.slope 0).maxAbs


def symmetricInterval (r : ℚ) : IntervalRat := ⟨-|r|, |r|, neg_le_self (abs_nonneg r)⟩

def jacobianEntry (J R : AffineStateJets 4) (F : ShortFlowFieldBounds)
    (n : ℕ) (j : Fin 3) (l : Fin 4) : IntervalRat :=
  let C := AffineJet.read (R j) (n + 1)
  (statePolynomial J n j).slope l |>.add (symmetricInterval
    (Fin.cases (parameterVariationCap F C) (fun _ => stateVariationCap F C) l))

def sumIntervals (A : Fin 3 → IntervalRat) : IntervalRat :=
  (A 0).add ((A 1).add (A 2))


def scaleInterval (q : ℚ) (A : IntervalRat) : IntervalRat :=
  (IntervalRat.singleton q).mul A


def framedJacobianEntry (A : Fin 3 → Fin 4 → IntervalRat) (Q W : RatMatrix)
    (j : Fin 3) (l : Fin 4) : IntervalRat :=
  sumIntervals fun i => scaleInterval (W j i) (Fin.cases (A i 0)
    (fun m => sumIntervals fun h => scaleInterval (Q h m) (A i h.succ)) l)

def stepJacobianNominal (k : ArcKind) (i : Fin k.count) (n : ℕ) :
    Option StateJets :=
  stepStartJets k i (IntervalRat.singleton referenceEpsilon)
    (fun j => IntervalRat.singleton ((k.reference i).node j)) n

def nominalBox (N : StateJets) (R : AffineStateJets 4) (n : ℕ) (j : Fin 3) : IntervalRat :=
  (sumBoxes (readJet (N j)) (n + 1)).add (AffineJet.read (R j) (n + 1)).value

def framedNominalBox (W : RatMatrix) (target : RatState) (N : StateJets)
    (R : AffineStateJets 4) (n : ℕ) (j : Fin 3) : IntervalRat :=
  sumIntervals fun l => scaleInterval (W j l)
    ((nominalBox N R n l).add (IntervalRat.singleton (-target l)))

def rowSlope (row : TransportRow) (j : Fin 3) : Fin 4 → ℚ :=
  Fin.cases (row.parameter j 0) (fun m => row.state j m)

def derivativeError (A : IntervalRat) (l : ℚ) : ℚ :=
  (A.add (IntervalRat.singleton (-l))).maxAbs

def stepJacobianBudget (k : ArcKind) (i : Fin k.count) (row : TransportRow)
    (n : ℕ) (F : ShortFlowFieldBounds) (N : StateJets) (J R : AffineStateJets 4) (j : Fin 3) : ℚ :=
  let W := frameInverse (k.reference i.succ).frame
  let Q := (k.reference i).frame
  let A := jacobianEntry J R F n
  (framedNominalBox W (k.reference i.succ).node N R n j).maxAbs +
    (1 / 100000000 : ℚ) * ∑ l : Fin 4, derivativeError (framedJacobianEntry A Q W j l) (rowSlope row j l)

/-- Check the enclosure at the reference input and the derivative
intervals throughout the whole step input box before transporting errors. -/
def stepJacobianField (k : ArcKind) (i : Fin k.count) : Option ShortFlowFieldBounds :=
  shortFlowFieldBounds (fieldExpr k) (intervalEnv parameterBox (k.stepTime i) (k.tubeRow i).tube) k.step

def stepJacobianBounds (k : ArcKind) (i : Fin k.count) (row : TransportRow) (n : ℕ) :
    Option RatState := do
  let F ← stepJacobianField k i
  if F.state < 1 then
    let N ← stepJacobianNominal k i n
    let J ← stepInputTaylor k i n
    let R ← stepTubeTaylor k i (n + 1)
    return stepJacobianBudget k i row n F N J R
  else none

def checkStepJacobian (k : ArcKind) (i : Fin k.count) (row : TransportRow) (n : ℕ) : Bool :=
  (stepJacobianBounds k i row n).any fun B => (List.finRange 3).all fun j =>
    decide (B j ≤ row.localError j) &&
      decide (row.parameter j 1 = 0 ∧ row.parameter j 2 = 0)

end ConstantViscosity
