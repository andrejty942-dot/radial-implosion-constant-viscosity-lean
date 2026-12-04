import RadialImplosionNumeric.JetExpressions

open LeanCert.Core

namespace RadialImplosion.Numeric

theorem readJet_push_zero (J : TaylorJet) (I : IntervalRat) (hJ : J.size ≠ 0) :
    readJet (J.push I) 0 = readJet J 0 := by
  simp only [readJet, Array.getElem?_push, ite_eq_right (Ne.symm hJ)]

private theorem read_buildJet_zero (base : IntervalRat) (next : ℕ → (ℕ → IntervalRat) → IntervalRat)
    (n : ℕ) : readJet (buildJet base next n) 0 = roundJetInterval base := by
  induction n with
  | zero => rfl
  | succ n ih => rw [buildJet, readJet_push_zero _ _ (by simp), ih]

/-- Compute only the constant coefficient and the checks that can fail. -/
def expressionJetHead (input : ℕ → IntervalRat) : Expr → Option IntervalRat
  | .const q => some (roundJetInterval (IntervalRat.singleton q))
  | .var j => some (input j)
  | .add e f => do
    let a ← expressionJetHead input e
    let b ← expressionJetHead input f
    return roundJetInterval (a.add b)
  | .neg e => do
    let a ← expressionJetHead input e
    return roundJetInterval a.neg
  | .mul e f => do
    let a ← expressionJetHead input e
    let b ← expressionJetHead input f
    return roundJetInterval ((IntervalRat.singleton 0).add (a.mul b))
  | .inv e => do
    let a ← expressionJetHead input e
    if h : a.containsZero then none else some (roundJetInterval (IntervalRat.invNonzero ⟨a, h⟩))
  | .exp e => do
    let a ← expressionJetHead input e
    return roundJetInterval (expIntervalRounded a)
  | _ => none

/-- The success of a Taylor evaluation depends only on the constant terms
of the inputs. Its constant output is independent of the requested order. -/
theorem expressionJet_head_eq (input : ℕ → TaylorJet) (n : ℕ) (e : Expr) :
    (expressionJet input n e).map (fun A => readJet A 0) = expressionJetHead (fun j => readJet (input j) 0) e := by
  induction e
  case const q => simp [expressionJet, expressionJetHead, read_tabulateJet]
  case var j => rfl
  case add e f ihe ihf =>
    cases hA : expressionJet input n e <;> cases hB : expressionJet input n f <;>
      simp [expressionJet, expressionJetHead, ← ihe, ← ihf, hA, hB, read_tabulateJet]
  case neg e ihe =>
    cases hA : expressionJet input n e <;>
      simp [expressionJet, expressionJetHead, ← ihe, hA, read_tabulateJet]
  case mul e f ihe ihf =>
    cases hA : expressionJet input n e <;> cases hB : expressionJet input n f <;>
      simp [expressionJet, expressionJetHead, ← ihe, ← ihf, hA, hB, read_tabulateJet,
        productCoefficientBox, sumBoxes]
  case inv e ihe =>
    cases hA : expressionJet input n e with
    | none => simp [expressionJet, expressionJetHead, ← ihe, hA]
    | some A =>
      by_cases h : (readJet A 0).containsZero <;>
        simp [expressionJet, expressionJetHead, ← ihe, hA, invertJet, h, read_buildJet_zero]
  case exp e ihe =>
    cases hA : expressionJet input n e <;>
      simp [expressionJet, expressionJetHead, ← ihe, hA, expJet, read_buildJet_zero]
  all_goals rfl

end RadialImplosion.Numeric
