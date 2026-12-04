import RadialImplosionNumeric.JetArrays
import LeanCert.Core.Expr

open LeanCert.Core
open scoped ContDiff

namespace RadialImplosion.Numeric

/-- Evaluate the coefficients of the arithmetic expressions used by the profile.
The evaluation fails for an unsupported operation or an unsafe division. -/
def expressionJet (input : ℕ → TaylorJet) (n : ℕ) : Expr → Option TaylorJet
  | .const q => some (tabulateJet n fun j => IntervalRat.singleton (if j = 0 then q else 0))
  | .var j => some (input j)
  | .add e f => do
    let A ← expressionJet input n e
    let B ← expressionJet input n f
    return tabulateJet n fun j => (readJet A j).add (readJet B j)
  | .neg e => do
    let A ← expressionJet input n e
    return tabulateJet n fun j => (readJet A j).neg
  | .mul e f => do
    let A ← expressionJet input n e
    let B ← expressionJet input n f
    return tabulateJet n (productCoefficientBox (readJet A) (readJet B))
  | .inv e => do
    let A ← expressionJet input n e
    invertJet A n
  | .exp e => do
    let A ← expressionJet input n e
    return expJet A n
  | _ => none

/-- Domain conditions for differentiating each subexpression on `S`. -/
def expressionSafe {α : Type*} (ρ : α → ℕ → ℝ) (S : Set α) : Expr → Prop
  | .const _ | .var _ => True
  | .add e f | .mul e f => expressionSafe ρ S e ∧ expressionSafe ρ S f
  | .neg e | .exp e => expressionSafe ρ S e
  | .inv e => expressionSafe ρ S e ∧ ∀ u ∈ S, Expr.eval (ρ u) e ≠ 0
  | _ => False

theorem expression_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : E → ℕ → ℝ} {S : Set E} {x : E} {n : WithTop ℕ∞} (hx : x ∈ S)
    (hρ : ∀ j, ContDiffAt ℝ n (fun u => ρ u j) x)
    (e : Expr) (he : expressionSafe ρ S e) :
    ContDiffAt ℝ n (fun u => Expr.eval (ρ u) e) x := by
  induction e
  case const q => exact contDiffAt_const
  case var j => exact hρ j
  case add e f ihe ihf => exact (ihe he.1).add (ihf he.2)
  case neg e ihe => exact (ihe he).neg
  case mul e f ihe ihf => exact (ihe he.1).mul (ihf he.2)
  case inv e ihe => exact (ihe he.1).inv (he.2 x hx)
  case exp e ihe => exact Real.contDiff_exp.contDiffAt.comp x (ihe he)
  all_goals contradiction

theorem expressionJet_sound {ρ : ℝ → ℕ → ℝ} {S : Set ℝ} {x : ℝ} {n : ℕ}
    {input : ℕ → TaylorJet} (hs : UniqueDiffOn ℝ S) (hx : x ∈ S)
    (hsmooth : ∀ j, ContDiffOn ℝ ∞ (fun u => ρ u j) S)
    (hinput : ∀ j k, k ≤ n → timeCoefficient S x (fun u => ρ u j) k ∈ readJet (input j) k)
    (e : Expr) (hsafe : expressionSafe ρ S e) {K : TaylorJet}
    (hK : expressionJet input n e = some K) :
    ContDiffOn ℝ ∞ (fun u => Expr.eval (ρ u) e) S ∧
      ∀ k ≤ n, timeCoefficient S x (fun u => Expr.eval (ρ u) e) k ∈ readJet K k := by
  induction e generalizing K
  case const q =>
    simp only [expressionJet, Option.some.injEq] at hK
    subst K
    simp only [Expr.eval_const]
    refine ⟨contDiffOn_const, fun k hk => ?_⟩
    rw [read_tabulateJet _ hk]
    apply mem_roundJetInterval
    cases k with
    | zero => simpa using IntervalRat.mem_singleton q
    | succ k => simpa [timeCoefficient_const_succ] using IntervalRat.mem_singleton 0
  case var j =>
    simp only [expressionJet, Option.some.injEq] at hK
    subst K
    exact ⟨hsmooth j, hinput j⟩
  case add e f ihe ihf =>
    cases hA : expressionJet input n e <;> cases hB : expressionJet input n f <;>
      simp [expressionJet, hA, hB] at hK
    subst K
    have he := ihe hsafe.1 hA
    have hf := ihf hsafe.2 hB
    refine ⟨he.1.add hf.1, fun k hk => ?_⟩
    rw [read_tabulateJet _ hk]
    apply mem_roundJetInterval
    change timeCoefficient S x ((fun u => Expr.eval (ρ u) e) + (fun u => Expr.eval (ρ u) f)) k ∈ _
    rw [timeCoefficient_add hs hx ((he.1.of_le (by simp)).contDiffWithinAt hx)
      ((hf.1.of_le (by simp)).contDiffWithinAt hx)]
    exact IntervalRat.mem_add (he.2 k hk) (hf.2 k hk)
  case neg e ihe =>
    cases hA : expressionJet input n e <;> simp [expressionJet, hA] at hK
    subst K
    have he := ihe hsafe hA
    refine ⟨he.1.neg, fun k hk => ?_⟩
    rw [read_tabulateJet _ hk]
    apply mem_roundJetInterval
    change timeCoefficient S x (-(fun u => Expr.eval (ρ u) e)) k ∈ _
    rw [timeCoefficient_neg]
    exact IntervalRat.mem_neg (he.2 k hk)
  case mul e f ihe ihf =>
    cases hA : expressionJet input n e <;> cases hB : expressionJet input n f <;>
      simp [expressionJet, hA, hB] at hK
    subst K
    have he := ihe hsafe.1 hA
    have hf := ihf hsafe.2 hB
    refine ⟨he.1.mul hf.1, fun k hk => ?_⟩
    rw [read_tabulateJet _ hk]
    apply mem_roundJetInterval
    exact productCoefficientBox_sound hs hx ((he.1.of_le (by simp)).contDiffWithinAt hx)
      ((hf.1.of_le (by simp)).contDiffWithinAt hx)
      (fun j hj => he.2 j (hj.trans hk)) (fun j hj => hf.2 j (hj.trans hk))
  case inv e ihe =>
    cases hA : expressionJet input n e <;> simp [expressionJet, hA] at hK
    have he := ihe hsafe.1 hA
    exact ⟨he.1.inv hsafe.2, invertJet_sound hs hx he.1 hsafe.2 he.2 hK⟩
  case exp e ihe =>
    cases hA : expressionJet input n e <;> simp [expressionJet, hA] at hK
    subst K
    have he := ihe hsafe hA
    exact ⟨Real.contDiff_exp.comp_contDiffOn he.1, expJet_sound hs hx he.1 he.2⟩
  all_goals contradiction

/-- A successful value evaluation on a whole tube proves the domain
conditions needed for differentiating anywhere in that tube. -/
theorem expressionSafe_of_zeroJet {α : Type*} {ρ : α → ℕ → ℝ} {S : Set α}
    {input : ℕ → TaylorJet} (hinput : ∀ u ∈ S, ∀ j, ρ u j ∈ readJet (input j) 0)
    (e : Expr) {K : TaylorJet} (hK : expressionJet input 0 e = some K) :
    expressionSafe ρ S e ∧ ∀ u ∈ S, Expr.eval (ρ u) e ∈ readJet K 0 := by
  induction e generalizing K
  case const q =>
    simp only [expressionJet, Option.some.injEq] at hK
    subst K
    refine ⟨trivial, fun u hu => ?_⟩
    rw [read_tabulateJet _ le_rfl, Expr.eval_const]
    exact mem_roundJetInterval (IntervalRat.mem_singleton q)
  case var j =>
    simp only [expressionJet, Option.some.injEq] at hK
    subst K
    exact ⟨trivial, fun u hu => hinput u hu j⟩
  case add e f ihe ihf =>
    cases hA : expressionJet input 0 e <;> cases hB : expressionJet input 0 f <;>
      simp [expressionJet, hA, hB] at hK
    subst K
    have he := ihe hA
    have hf := ihf hB
    refine ⟨⟨he.1, hf.1⟩, fun u hu => ?_⟩
    rw [read_tabulateJet _ le_rfl, Expr.eval_add]
    exact mem_roundJetInterval (IntervalRat.mem_add (he.2 u hu) (hf.2 u hu))
  case neg e ihe =>
    cases hA : expressionJet input 0 e <;> simp [expressionJet, hA] at hK
    subst K
    have he := ihe hA
    refine ⟨he.1, fun u hu => ?_⟩
    rw [read_tabulateJet _ le_rfl, Expr.eval_neg]
    exact mem_roundJetInterval (IntervalRat.mem_neg (he.2 u hu))
  case mul e f ihe ihf =>
    cases hA : expressionJet input 0 e <;> cases hB : expressionJet input 0 f <;>
      simp [expressionJet, hA, hB] at hK
    subst K
    have he := ihe hA
    have hf := ihf hB
    refine ⟨⟨he.1, hf.1⟩, fun u hu => ?_⟩
    rw [read_tabulateJet _ le_rfl, Expr.eval_mul]
    apply mem_roundJetInterval
    simpa only [Rat.cast_zero, zero_add, productCoefficientBox, sumBoxes, Nat.sub_zero] using
      IntervalRat.mem_add (IntervalRat.mem_singleton 0) (IntervalRat.mem_mul (he.2 u hu) (hf.2 u hu))
  case inv e ihe =>
    cases hA : expressionJet input 0 e <;> simp [expressionJet, hA] at hK
    have he := ihe hA
    unfold invertJet at hK
    split at hK
    · contradiction
    · rename_i A hnz
      have hne (u : α) (hu : u ∈ S) : Expr.eval (ρ u) e ≠ 0 := by
        intro h
        have h0 := he.2 u hu
        rw [h] at h0
        exact hnz ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2⟩
      injection hK with hK
      subst K
      refine ⟨⟨he.1, hne⟩, fun u hu => ?_⟩
      exact mem_roundJetInterval (IntervalRat.mem_invNonzero (he.2 u hu) (hne u hu))
  case exp e ihe =>
    cases hA : expressionJet input 0 e <;> simp [expressionJet, hA] at hK
    subst K
    have he := ihe hA
    exact ⟨he.1, fun u hu => mem_roundJetInterval (mem_expIntervalRounded (he.2 u hu))⟩
  all_goals contradiction

end RadialImplosion.Numeric
