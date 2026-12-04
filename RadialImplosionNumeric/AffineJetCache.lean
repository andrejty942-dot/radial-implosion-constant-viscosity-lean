import RadialImplosionNumeric.AffineJetExpressions

open LeanCert.Core

namespace RadialImplosion.Numeric

private abbrev JetResult {d : ℕ} (input : ℕ → AffineJet d) (n : ℕ) (midpoint : Bool) (e : Expr) :=
  {v : Option (AffineJet d) // v = expressionAffineJetWith input n e midpoint}

/-- A cache for one degree and one set of input jets. The equality proofs
are erased when the arithmetic runs. -/
structure AffineJetCache {d : ℕ} (input : ℕ → AffineJet d) (n : ℕ) (midpoint : Bool := false) where
  entries : List (Expr × Option (AffineJet d))
  correct : ∀ e v, (e, v) ∈ entries → v = expressionAffineJetWith input n e midpoint

namespace AffineJetCache

variable {d : ℕ} {input : ℕ → AffineJet d} {n : ℕ} {midpoint : Bool}

def empty : AffineJetCache input n midpoint := ⟨[], by simp⟩

private def insert (c : AffineJetCache input n midpoint) (e : Expr)
    (r : JetResult input n midpoint e) : AffineJetCache input n midpoint where
  entries := (e, r.1) :: c.entries
  correct := by
    intro f v hv
    rcases List.mem_cons.mp hv with he | hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact r.2
    · exact c.correct _ _ hm

private def findIn (e : Expr) : (rows : List (Expr × Option (AffineJet d))) →
    (∀ f v, (f, v) ∈ rows → v = expressionAffineJetWith input n f midpoint) →
      Option (JetResult input n midpoint e)
  | [], _ => none
  | (f, v) :: rows, h =>
    if he : f = e then
      some ⟨v, he ▸ h f v List.mem_cons_self⟩
    else findIn e rows (fun f v hv => h f v (List.mem_cons_of_mem _ hv))

private def find (c : AffineJetCache input n midpoint) (e : Expr) : Option (JetResult input n midpoint e) :=
  findIn e c.entries c.correct

/-- Reuse common subexpressions while retaining the exact result of the
original affine evaluator. A cache can be shared by all components of a field. -/
def eval (e : Expr) (c : AffineJetCache input n midpoint) :
    JetResult input n midpoint e × AffineJetCache input n midpoint :=
  match c.find e with
  | some r => (r, c)
  | none =>
    let out : JetResult input n midpoint e × AffineJetCache input n midpoint := match e with
    | .add f g =>
      let (A, c₁) := eval f c
      let (B, c₂) := eval g c₁
      let r : Option (AffineJet d) := do
        let a ← A.1
        let b ← B.1
        return AffineJet.tabulate n fun j => (AffineJet.read a j).add (AffineJet.read b j)
      (⟨r, by simp only [r, A.2, B.2, expressionAffineJetWith]⟩, c₂)
    | .neg f =>
      let (A, c₁) := eval f c
      let r : Option (AffineJet d) := do
        let a ← A.1
        return AffineJet.tabulate n fun j => (AffineJet.read a j).neg
      (⟨r, by simp only [r, A.2, expressionAffineJetWith]⟩, c₁)
    | .mul f g =>
      let (A, c₁) := eval f c
      let (B, c₂) := eval g c₁
      let r : Option (AffineJet d) := do
        let a ← A.1
        let b ← B.1
        return AffineJet.tabulate n (AffineJet.productCoefficient (AffineJet.read a) (AffineJet.read b))
      (⟨r, by simp only [r, A.2, B.2, expressionAffineJetWith]⟩, c₂)
    | .inv f =>
      let (A, c₁) := eval f c
      let r : Option (AffineJet d) := do
        let a ← A.1
        AffineJet.invert a n
      (⟨r, by simp only [r, A.2, expressionAffineJetWith]⟩, c₁)
    | .exp f =>
      let (A, c₁) := eval f c
      let r : Option (AffineJet d) := do
        let a ← A.1
        return AffineJet.exponentialWith a n midpoint
      (⟨r, by simp only [r, A.2, expressionAffineJetWith]⟩, c₁)
    | f => (⟨expressionAffineJetWith input n f midpoint, rfl⟩, c)
    (out.1, out.2.insert e out.1)
  termination_by structural e

theorem eval_value (e : Expr) (c : AffineJetCache input n midpoint) :
    (eval e c).1.1 = expressionAffineJetWith input n e midpoint := (eval e c).1.2

end AffineJetCache

end RadialImplosion.Numeric
