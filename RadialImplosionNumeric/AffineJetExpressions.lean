import RadialImplosionNumeric.AffineTaylor

open LeanCert.Core Set
open scoped ContDiff

namespace RadialImplosion.Numeric

/-- Apply an expression to Taylor jets that carry an enclosure of the
difference between the reference and displaced coefficients. -/
def expressionAffineJetWith {d : ℕ} (input : ℕ → AffineJet d) (n : ℕ) (e : Expr)
    (midpoint : Bool) : Option (AffineJet d) := match e with
  | .const q => some (AffineJet.tabulate n fun j =>
      AffineBox.constant (IntervalRat.singleton (if j = 0 then q else 0)))
  | .var j => some (input j)
  | .add e f => do
    let A ← expressionAffineJetWith input n e midpoint
    let B ← expressionAffineJetWith input n f midpoint
    return AffineJet.tabulate n fun j => (AffineJet.read A j).add (AffineJet.read B j)
  | .neg e => do
    let A ← expressionAffineJetWith input n e midpoint
    return AffineJet.tabulate n fun j => (AffineJet.read A j).neg
  | .mul e f => do
    let A ← expressionAffineJetWith input n e midpoint
    let B ← expressionAffineJetWith input n f midpoint
    return AffineJet.tabulate n (AffineJet.productCoefficient (AffineJet.read A) (AffineJet.read B))
  | .inv e => do
    let A ← expressionAffineJetWith input n e midpoint
    AffineJet.invert A n
  | .exp e => do
    let A ← expressionAffineJetWith input n e midpoint
    return AffineJet.exponentialWith A n midpoint
  | _ => none
  termination_by structural e

abbrev expressionAffineJet {d : ℕ} (input : ℕ → AffineJet d) (n : ℕ) (e : Expr) :
    Option (AffineJet d) := expressionAffineJetWith input n e false

theorem expression_contDiffOn {ρ : ℝ → ℕ → ℝ} {S : Set ℝ}
    (hsmooth : ∀ j, ContDiffOn ℝ ∞ (fun u => ρ u j) S)
    (e : Expr) (he : expressionSafe ρ S e) : ContDiffOn ℝ ∞ (fun u => Expr.eval (ρ u) e) S := by
  induction e
  case const => exact contDiffOn_const
  case var j => exact hsmooth j
  case add e f ihe ihf => exact (ihe he.1).add (ihf he.2)
  case neg e ihe => exact (ihe he).neg
  case mul e f ihe ihf => exact (ihe he.1).mul (ihf he.2)
  case inv e ihe => exact (ihe he.1).inv he.2
  case exp e ihe => exact Real.contDiff_exp.comp_contDiffOn (ihe he)
  all_goals contradiction

theorem expressionAffineJetWith_sound {d : ℕ} {ρ τ : ℝ → ℕ → ℝ} {S : Set ℝ} {x : ℝ}
    {n : ℕ} {δ : Fin d → ℝ} {input : ℕ → AffineJet d} {midpoint : Bool}
    (hs : UniqueDiffOn ℝ S) (hx : x ∈ S)
    (hρ : ∀ j, ContDiffOn ℝ ∞ (fun u => ρ u j) S)
    (hτ : ∀ j, ContDiffOn ℝ ∞ (fun u => τ u j) S)
    (hinput : ∀ j k, k ≤ n → (AffineJet.read (input j) k).Encloses
      (timeCoefficient S x (fun u => ρ u j) k)
      (timeCoefficient S x (fun u => τ u j) k) δ)
    (e : Expr) (hSafeR : expressionSafe ρ S e) (hSafeT : expressionSafe τ S e)
    {D : AffineJet d} (hD : expressionAffineJetWith input n e midpoint = some D) :
    ∀ k ≤ n, (AffineJet.read D k).Encloses
      (timeCoefficient S x (fun u => Expr.eval (ρ u) e) k)
      (timeCoefficient S x (fun u => Expr.eval (τ u) e) k) δ := by
  induction e generalizing D
  case const q =>
    simp only [expressionAffineJetWith, Option.some.injEq] at hD
    subst D
    simp only [Expr.eval_const]
    intro k hk
    rw [AffineJet.read_tabulate _ hk]
    apply AffineBox.encloses_round
    cases k with
    | zero => simpa [timeCoefficient_zero] using
        AffineBox.encloses_constant (δ := δ) (IntervalRat.mem_singleton q)
    | succ k => simpa [timeCoefficient_const_succ] using
        AffineBox.encloses_constant (δ := δ) (I := IntervalRat.singleton 0) (x := 0) (by
          norm_num [IntervalRat.mem_def, IntervalRat.singleton])
  case var j =>
    simp only [expressionAffineJetWith, Option.some.injEq] at hD
    subst D
    exact hinput j
  case add e f ihe ihf =>
    cases hA : expressionAffineJetWith input n e midpoint <;>
      cases hB : expressionAffineJetWith input n f midpoint <;>
      simp [expressionAffineJetWith, hA, hB] at hD
    subst D
    intro k hk
    rw [AffineJet.read_tabulate _ hk]
    apply AffineBox.encloses_round
    have h (ν : ℝ → ℕ → ℝ) (hν : ∀ j, ContDiffOn ℝ ∞ (fun u => ν u j) S)
        (h : expressionSafe ν S e ∧ expressionSafe ν S f) :
        timeCoefficient S x (fun u => Expr.eval (ν u) (.add e f)) k =
          timeCoefficient S x (fun u => Expr.eval (ν u) e) k +
            timeCoefficient S x (fun u => Expr.eval (ν u) f) k :=
      timeCoefficient_add hs hx
        (((expression_contDiffOn hν e h.1).of_le (by simp)).contDiffWithinAt hx)
        (((expression_contDiffOn hν f h.2).of_le (by simp)).contDiffWithinAt hx)
    rw [h ρ hρ hSafeR, h τ hτ hSafeT]
    exact AffineBox.encloses_add (ihe hSafeR.1 hSafeT.1 hA k hk) (ihf hSafeR.2 hSafeT.2 hB k hk)
  case neg e ihe =>
    cases hA : expressionAffineJetWith input n e midpoint <;> simp [expressionAffineJetWith, hA] at hD
    subst D
    intro k hk
    rw [AffineJet.read_tabulate _ hk]
    apply AffineBox.encloses_round
    change AffineBox.Encloses _ (timeCoefficient S x (-(fun u => Expr.eval (ρ u) e)) k)
      (timeCoefficient S x (-(fun u => Expr.eval (τ u) e)) k) δ
    rw [timeCoefficient_neg, timeCoefficient_neg]
    exact AffineBox.encloses_neg (ihe hSafeR hSafeT hA k hk)
  case mul e f ihe ihf =>
    cases hA : expressionAffineJetWith input n e midpoint <;>
      cases hB : expressionAffineJetWith input n f midpoint <;>
      simp [expressionAffineJetWith, hA, hB] at hD
    subst D
    intro k hk
    rw [AffineJet.read_tabulate _ hk]
    apply AffineBox.encloses_round
    exact AffineJet.encloses_productCoefficient hs hx
      (((expression_contDiffOn hρ e hSafeR.1).of_le (by simp)).contDiffWithinAt hx)
      (((expression_contDiffOn hρ f hSafeR.2).of_le (by simp)).contDiffWithinAt hx)
      (((expression_contDiffOn hτ e hSafeT.1).of_le (by simp)).contDiffWithinAt hx)
      (((expression_contDiffOn hτ f hSafeT.2).of_le (by simp)).contDiffWithinAt hx)
      (fun j hj => ihe hSafeR.1 hSafeT.1 hA j (hj.trans hk))
      (fun j hj => ihf hSafeR.2 hSafeT.2 hB j (hj.trans hk))
  case inv e ihe =>
    cases hA : expressionAffineJetWith input n e midpoint <;> simp [expressionAffineJetWith, hA] at hD
    exact AffineJet.encloses_invert hs hx (expression_contDiffOn hρ e hSafeR.1)
      (expression_contDiffOn hτ e hSafeT.1) hSafeR.2 hSafeT.2 (ihe hSafeR.1 hSafeT.1 hA) hD
  case exp e ihe =>
    cases hA : expressionAffineJetWith input n e midpoint <;> simp [expressionAffineJetWith, hA] at hD
    subst D
    exact AffineJet.encloses_exponentialWith hs hx (expression_contDiffOn hρ e hSafeR)
      (expression_contDiffOn hτ e hSafeT) (ihe hSafeR hSafeT hA)
  all_goals contradiction

theorem expressionAffineJet_sound {d : ℕ} {ρ τ : ℝ → ℕ → ℝ} {S : Set ℝ} {x : ℝ}
    {n : ℕ} {δ : Fin d → ℝ} {input : ℕ → AffineJet d}
    (hs : UniqueDiffOn ℝ S) (hx : x ∈ S)
    (hρ : ∀ j, ContDiffOn ℝ ∞ (fun u => ρ u j) S)
    (hτ : ∀ j, ContDiffOn ℝ ∞ (fun u => τ u j) S)
    (hinput : ∀ j k, k ≤ n → (AffineJet.read (input j) k).Encloses
      (timeCoefficient S x (fun u => ρ u j) k)
      (timeCoefficient S x (fun u => τ u j) k) δ)
    (e : Expr) (hSafeR : expressionSafe ρ S e) (hSafeT : expressionSafe τ S e)
    {D : AffineJet d} (hD : expressionAffineJet input n e = some D) :
    ∀ k ≤ n, (AffineJet.read D k).Encloses
      (timeCoefficient S x (fun u => Expr.eval (ρ u) e) k)
      (timeCoefficient S x (fun u => Expr.eval (τ u) e) k) δ :=
  expressionAffineJetWith_sound hs hx hρ hτ hinput e hSafeR hSafeT hD

end RadialImplosion.Numeric
