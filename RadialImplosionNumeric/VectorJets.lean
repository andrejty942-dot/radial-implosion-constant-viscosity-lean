import RadialImplosionNumeric.StateBoxes
import RadialImplosionNumeric.JetHeads

open LeanCert.Core Set
open scoped ContDiff

namespace RadialImplosion.Numeric

abbrev StateJets := Fin 3 → TaylorJet

def fieldJets (e : Fin 3 → Expr) (input : ℕ → TaylorJet) (n : ℕ) : Option StateJets := do
  let A ← expressionJet input n (e 0)
  let B ← expressionJet input n (e 1)
  let C ← expressionJet input n (e 2)
  return ![A, B, C]

theorem fieldJets_spec {e : Fin 3 → Expr} {input : ℕ → TaylorJet} {n : ℕ} {F : StateJets}
    (hF : fieldJets e input n = some F) (i : Fin 3) : expressionJet input n (e i) = some (F i) := by
  unfold fieldJets at hF
  cases h₀ : expressionJet input n (e 0) <;> simp [h₀] at hF
  cases h₁ : expressionJet input n (e 1) <;> simp [h₁] at hF
  cases h₂ : expressionJet input n (e 2) <;> simp [h₂] at hF
  subst F
  fin_cases i <;> assumption

theorem fieldJets_computed {e : Fin 3 → Expr} {input : ℕ → TaylorJet} {n : ℕ}
    (h : ∀ i, (expressionJet input n (e i)).isSome = true) : (fieldJets e input n).isSome = true := by
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp (h 0)
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp (h 1)
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp (h 2)
  simp [fieldJets, hA, hB, hC]

def baseStateJets (Y : Box) : StateJets := fun i => #[Y i]

@[simp]
theorem read_baseStateJets (Y : Box) (i : Fin 3) : readJet (baseStateJets Y i) 0 = Y i := rfl

/-- Store the three coefficient arrays before the next field evaluation. -/
def advanceStateJets (h : ℚ) (n : ℕ) (A F : StateJets) : Vector TaylorJet 3 :=
  let advance i := (A i).push (roundJetInterval (scaleBox (h / (n + 1 : ℚ)) (readJet (F i) n)))
  #v[advance 0, advance 1, advance 2]

theorem advanceStateJets_apply (h : ℚ) (n : ℕ) (A F : StateJets) (i : Fin 3) :
    (advanceStateJets h n A F).get i =
      (A i).push (roundJetInterval (scaleBox (h / (n + 1 : ℚ)) (readJet (F i) n))) := by
  fin_cases i <;> rfl

def stateJets (e : Fin 3 → Expr) (inputs : StateJets → ℕ → ℕ → TaylorJet) (h : ℚ) (Y : Box) :
    ℕ → Option StateJets
  | 0 => some (baseStateJets Y)
  | n + 1 => do
    let A ← stateJets e inputs h Y n
    let F ← fieldJets e (inputs A n) n
    return (advanceStateJets h n A F).get

theorem stateJets_computed {e : Fin 3 → Expr} {inputs : StateJets → ℕ → ℕ → TaylorJet}
    {h : ℚ} {Y : Box} (h₀ : (fieldJets e (inputs (baseStateJets Y) 0) 0).isSome = true)
    (hhead : ∀ n A, (∀ i, readJet (A i) 0 = Y i) →
      (fun j => readJet (inputs A n j) 0) = fun j => readJet (inputs (baseStateJets Y) 0 j) 0)
    (n : ℕ) : (stateJets e inputs h Y n).isSome = true := by
  obtain ⟨F, hF⟩ := Option.isSome_iff_exists.mp h₀
  have hA (k : ℕ) : ∃ A, stateJets e inputs h Y k = some A ∧
      ∀ i, (A i).size = k + 1 ∧ readJet (A i) 0 = Y i := by
    induction k with
    | zero => exact ⟨baseStateJets Y, rfl, fun i => ⟨rfl, read_baseStateJets Y i⟩⟩
    | succ k ih =>
      obtain ⟨A, hA, hdata⟩ := ih
      have hex : (fieldJets e (inputs A k) k).isSome = true := by
        apply fieldJets_computed
        intro i
        have hc := congrArg Option.isSome (expressionJet_head_eq (inputs A k) k (e i))
        rw [Option.isSome_map, hhead k A (fun j => (hdata j).2),
          ← expressionJet_head_eq (inputs (baseStateJets Y) 0) 0,
          fieldJets_spec hF i] at hc
        exact hc
      obtain ⟨G, hG⟩ := Option.isSome_iff_exists.mp hex
      refine ⟨(advanceStateJets h k A G).get, by simp [stateJets, hA, hG],
        fun i => ⟨by simp [advanceStateJets_apply, (hdata i).1], ?_⟩⟩
      have hsize : (A i).size ≠ 0 := by rw [(hdata i).1]; omega
      simpa only [advanceStateJets_apply, readJet_push_zero _ _ hsize] using (hdata i).2
  obtain ⟨A, hA, _⟩ := hA n
  simp [hA]

/-- The vector recurrence encloses the ordinary Taylor coefficients of
any smooth solution of the given rescaled expression field. -/
theorem stateJets_sound {e : Fin 3 → Expr} {inputs : StateJets → ℕ → ℕ → TaylorJet}
    {h : ℚ} {Y : Box} {y : ℝ → State} {ρ : ℝ → ℕ → ℝ} {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hY : y x ∈ boxSet Y)
    (hODE : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y
      ((h : ℝ) • fun i => Expr.eval (ρ u) (e i)) (Icc 0 1) u)
    (hSafe : ∀ i, expressionSafe ρ (Icc 0 1) (e i))
    (hsmooth : ∀ j, ContDiffOn ℝ ∞ (fun u => ρ u j) (Icc 0 1))
    (hinput : ∀ n A, (∀ i j, j ≤ n → timeCoefficient (Icc 0 1) x (fun u => y u i) j ∈ readJet (A i) j) →
      ∀ v j, j ≤ n → timeCoefficient (Icc 0 1) x (fun u => ρ u v) j ∈ readJet (inputs A n v) j)
    {n : ℕ} {A : StateJets} (hA : stateJets e inputs h Y n = some A) :
    ∀ i, (A i).size = n + 1 ∧
      ∀ j ≤ n, timeCoefficient (Icc 0 1) x (fun u => y u i) j ∈ readJet (A i) j := by
  have hs := uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num)
  induction n generalizing A with
  | zero =>
    simp only [stateJets, Option.some.injEq] at hA
    subst A
    refine fun i => ⟨rfl, fun j hj => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    rw [read_baseStateJets, timeCoefficient_zero]
    exact hY i (mem_univ i)
  | succ n ih =>
    simp only [stateJets] at hA
    cases hprev : stateJets e inputs h Y n with
    | none => simp [hprev] at hA
    | some prev =>
      cases hF : fieldJets e (inputs prev n) n with
      | none => simp [hprev, hF] at hA
      | some F =>
        simp [hprev, hF] at hA
        subst A
        have hp := ih hprev
        intro i
        rw [advanceStateJets_apply]
        refine ⟨by simp [(hp i).1], fun j hj => ?_⟩
        rw [readJet, Array.getElem?_push, (hp i).1]
        by_cases hlast : j = n + 1
        · subst j
          rw [ite_eq_left rfl]
          apply mem_roundJetInterval
          have hfield := (expressionJet_sound hs hx hsmooth (hinput n prev fun j => (hp j).2)
            (e i) (hSafe i) (fieldJets_spec hF i)).2 n le_rfl
          have hy (u : ℝ) (hu : u ∈ Icc 0 1) : HasDerivWithinAt (fun t => y t i)
              ((h : ℝ) * Expr.eval (ρ u) (e i)) (Icc 0 1) u := by
            let π : State →L[ℝ] ℝ := ContinuousLinearMap.proj i
            exact π.hasFDerivAt.comp_hasDerivWithinAt u (hODE u hu)
          rw [timeCoefficient_flow_succ n hs hx hy]
          simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_inv, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
            div_eq_mul_inv, mul_right_comm] using mem_scaleBox (q := h / (n + 1 : ℚ)) hfield
        · rw [ite_eq_right hlast]
          exact (hp i).2 j (by omega)

end RadialImplosion.Numeric
