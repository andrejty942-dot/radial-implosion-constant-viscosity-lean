import RadialImplosionNumeric.AffineJetCache
import RadialImplosionNumeric.VectorJets

open LeanCert.Core Set
open scoped ContDiff

namespace RadialImplosion.Numeric

abbrev AffineStateJets (d : ℕ) := Fin 3 → AffineJet d

def fieldAffineJetsWith {d : ℕ} (e : Fin 3 → Expr) (input : ℕ → AffineJet d) (n : ℕ) (midpoint : Bool) :
    Option (AffineStateJets d) := do
  let (r₀, cache₀) := AffineJetCache.eval (e 0)
    (AffineJetCache.empty (input := input) (n := n) (midpoint := midpoint))
  let A ← r₀.1
  let (r₁, cache₁) := AffineJetCache.eval (e 1) cache₀
  let B ← r₁.1
  let C ← (AffineJetCache.eval (e 2) cache₁).1.1
  return ![A, B, C]

theorem fieldAffineJetsWith_spec {d : ℕ} {e : Fin 3 → Expr} {input : ℕ → AffineJet d}
    {n : ℕ} {midpoint : Bool} {F : AffineStateJets d}
    (hF : fieldAffineJetsWith e input n midpoint = some F)
    (i : Fin 3) : expressionAffineJetWith input n (e i) midpoint = some (F i) := by
  simp only [fieldAffineJetsWith, AffineJetCache.eval_value] at hF
  cases h₀ : expressionAffineJetWith input n (e 0) midpoint <;> simp [h₀] at hF
  cases h₁ : expressionAffineJetWith input n (e 1) midpoint <;> simp [h₁] at hF
  cases h₂ : expressionAffineJetWith input n (e 2) midpoint <;> simp [h₂] at hF
  subst F
  fin_cases i <;> assumption

abbrev fieldAffineJets {d : ℕ} (e : Fin 3 → Expr) (input : ℕ → AffineJet d) (n : ℕ) :
    Option (AffineStateJets d) := fieldAffineJetsWith e input n false

theorem fieldAffineJets_spec {d : ℕ} {e : Fin 3 → Expr} {input : ℕ → AffineJet d}
    {n : ℕ} {F : AffineStateJets d} (hF : fieldAffineJets e input n = some F) (i : Fin 3) :
    expressionAffineJet input n (e i) = some (F i) :=
  fieldAffineJetsWith_spec hF i

private def advanceAffineState {d : ℕ} (h : ℚ) (n : ℕ) (J F : AffineStateJets d) :
    Vector (AffineJet d) 3 :=
  let advance i := (J i).push ((AffineJet.scale (h / (n + 1 : ℚ)) (AffineJet.read (F i) n)).round)
  #v[advance 0, advance 1, advance 2]

private theorem advanceAffineState_apply {d : ℕ} (h : ℚ) (n : ℕ) (J F : AffineStateJets d)
    (i : Fin 3) :
    (advanceAffineState h n J F).get i =
      (J i).push ((AffineJet.scale (h / (n + 1 : ℚ)) (AffineJet.read (F i) n)).round) := by
  fin_cases i <;> rfl

def stateAffineJets {d : ℕ} (e : Fin 3 → Expr)
    (inputs : AffineStateJets d → ℕ → ℕ → AffineJet d)
    (h : ℚ) (initial : Fin 3 → AffineBox d) : ℕ → Option (AffineStateJets d)
  | 0 => some (fun i => #[(initial i).round])
  | n + 1 => do
    let J ← stateAffineJets e inputs h initial n
    let F ← fieldAffineJets e (inputs J n) n
    return (advanceAffineState h n J F).get

/-- The same finite recurrence propagates the affine enclosure for any
pair of exact trajectories on the checked unit time interval. -/
theorem stateAffineJets_sound {d : ℕ} {e : Fin 3 → Expr}
    {inputs : AffineStateJets d → ℕ → ℕ → AffineJet d} {h : ℚ}
    {initial : Fin 3 → AffineBox d} {y z : ℝ → State} {ρ τ : ℝ → ℕ → ℝ} {x : ℝ} {δ : Fin d → ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (h0 : ∀ i, (initial i).Encloses (y x i) (z x i) δ)
    (hy : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y
      ((h : ℝ) • fun i => Expr.eval (ρ u) (e i)) (Icc 0 1) u)
    (hz : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z
      ((h : ℝ) • fun i => Expr.eval (τ u) (e i)) (Icc 0 1) u)
    (hρ : ∀ j, ContDiffOn ℝ ∞ (fun u => ρ u j) (Icc 0 1))
    (hτ : ∀ j, ContDiffOn ℝ ∞ (fun u => τ u j) (Icc 0 1))
    (hSafeR : ∀ i, expressionSafe ρ (Icc 0 1) (e i))
    (hSafeT : ∀ i, expressionSafe τ (Icc 0 1) (e i))
    (hinput : ∀ n J, (∀ i j, j ≤ n → (AffineJet.read (J i) j).Encloses
      (timeCoefficient (Icc 0 1) x (fun u => y u i) j)
      (timeCoefficient (Icc 0 1) x (fun u => z u i) j) δ) →
      ∀ j k, k ≤ n → (AffineJet.read (inputs J n j) k).Encloses
      (timeCoefficient (Icc 0 1) x (fun u => ρ u j) k)
      (timeCoefficient (Icc 0 1) x (fun u => τ u j) k) δ)
    {n : ℕ} {J : AffineStateJets d} (hJ : stateAffineJets e inputs h initial n = some J) :
    ∀ i, (J i).size = n + 1 ∧ ∀ j ≤ n, (AffineJet.read (J i) j).Encloses
      (timeCoefficient (Icc 0 1) x (fun u => y u i) j)
      (timeCoefficient (Icc 0 1) x (fun u => z u i) j) δ := by
  have hs := uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num)
  induction n generalizing J with
  | zero =>
    simp only [stateAffineJets, Option.some.injEq] at hJ
    subst J
    intro i
    refine ⟨rfl, fun j hj => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    rw [timeCoefficient_zero, timeCoefficient_zero]
    exact AffineBox.encloses_round (h0 i)
  | succ n ih =>
    simp only [stateAffineJets] at hJ
    cases hprev : stateAffineJets e inputs h initial n with
    | none => simp [hprev] at hJ
    | some prev =>
      cases hF : fieldAffineJets e (inputs prev n) n with
      | none => simp [hprev, hF] at hJ
      | some F =>
        simp [hprev, hF] at hJ
        subst J
        have hp := ih hprev
        intro i
        rw [advanceAffineState_apply]
        refine ⟨by simp [(hp i).1], fun j hj => ?_⟩
        rw [AffineJet.read, Array.getElem?_push, (hp i).1]
        by_cases he : j = n + 1
        · subst j
          rw [ite_eq_left rfl]
          apply AffineBox.encloses_round
          have hfield := expressionAffineJet_sound hs hx hρ hτ (hinput n prev fun k => (hp k).2)
            (e i) (hSafeR i) (hSafeT i) (fieldAffineJets_spec hF i) n le_rfl
          let π : State →L[ℝ] ℝ := ContinuousLinearMap.proj i
          have hY (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt (fun t => y t i)
              ((h : ℝ) * Expr.eval (ρ u) (e i)) (Icc 0 1) u :=
            π.hasFDerivAt.comp_hasDerivWithinAt u (hy u hu)
          have hZ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt (fun t => z t i)
              ((h : ℝ) * Expr.eval (τ u) (e i)) (Icc 0 1) u :=
            π.hasFDerivAt.comp_hasDerivWithinAt u (hz u hu)
          rw [timeCoefficient_flow_succ n hs hx hY, timeCoefficient_flow_succ n hs hx hZ]
          have he (q : ℝ) : (h : ℝ) * q / ((n : ℝ) + 1) = ((h / (n + 1 : ℚ) : ℚ) : ℝ) * q := by
            push_cast
            ring
          rw [he, he]
          exact AffineJet.encloses_scale (c := h / (n + 1 : ℚ)) hfield
        · rw [ite_eq_right he]
          exact (hp i).2 j (by omega)

def statePolynomial {d : ℕ} (J : AffineStateJets d) (n : ℕ) (i : Fin 3) : AffineBox d :=
  AffineJet.sum (AffineJet.read (J i)) (n + 1)

theorem statePolynomial_sound {d : ℕ} {J : AffineStateJets d} {y z : ℝ → State}
    {δ : Fin d → ℝ} {n : ℕ}
    (hJ : ∀ i j, j ≤ n → (AffineJet.read (J i) j).Encloses
      (timeCoefficient (Icc 0 1) 0 (fun t => y t i) j)
      (timeCoefficient (Icc 0 1) 0 (fun t => z t i) j) δ)
    (i : Fin 3) :
    (statePolynomial J n i).Encloses
      (taylorWithinEval (fun t => y t i) n (Icc 0 1) 0 1)
      (taylorWithinEval (fun t => z t i) n (Icc 0 1) 0 1) δ := by
  rw [taylorAtOne_eq_sum, taylorAtOne_eq_sum]
  exact AffineJet.encloses_sum _ _ _ _ (fun j hj => hJ i j (Nat.le_of_lt_succ hj))

end RadialImplosion.Numeric
