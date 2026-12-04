import RadialImplosionNumeric.AffineStateJets

open LeanCert.Core Set
open scoped ContDiff

namespace RadialImplosion.Numeric

/-- The four independent directions are the equation parameter and the three coordinates
in the input frame of the step. -/
def flowDisplacement (dθ : ℝ) (v : State) : Fin 4 → ℝ := Fin.cases dθ v

private def constantAffJet (n : ℕ) (B : IntervalRat) : AffineJet 4 :=
  AffineJet.tabulate n fun j =>
    AffineBox.constant (if j = 0 then B else IntervalRat.singleton 0)

private theorem constantAffJet_sound {S : Set ℝ} {x u : ℝ} {B : IntervalRat}
    {δ : Fin 4 → ℝ} {n k : ℕ} (h : u ∈ B) (hk : k ≤ n) :
    (AffineJet.read (constantAffJet n B) k).Encloses
      (timeCoefficient S x (fun _ => u) k) (timeCoefficient S x (fun _ => u) k) δ := by
  rw [constantAffJet, AffineJet.read_tabulate _ hk]
  apply AffineBox.encloses_round
  cases k with
  | zero =>
    rw [timeCoefficient_zero, ite_eq_left rfl]
    exact AffineBox.encloses_constant h
  | succ k =>
    simp only [Nat.succ_ne_zero, ite_false, timeCoefficient_const_succ]
    exact AffineBox.encloses_constant (by norm_num [IntervalRat.mem_def, IntervalRat.singleton])

def flowAffineInputsFor (reference t h : ℚ) (P aux : IntervalRat) (J : AffineStateJets 4) (n : ℕ) :
    ℕ → AffineJet 4
  | 0 => AffineJet.tabulate n fun k =>
    if k = 0 then AffineBox.variableBox (IntervalRat.singleton reference) P 0
    else AffineBox.constant (IntervalRat.singleton 0)
  | 1 => AffineJet.tabulate n fun k => AffineBox.constant
    (IntervalRat.singleton (if k = 0 then t else if k = 1 then h else 0))
  | 2 => J 0
  | 3 => J 1
  | 4 => J 2
  | 5 => constantAffJet n aux
  | _ => constantAffJet n (IntervalRat.singleton 0)

def flowRealInputs (θ aux t : ℝ) (Y : State) : ℕ → ℝ
  | 0 => θ
  | 1 => t
  | 2 => Y 0
  | 3 => Y 1
  | 4 => Y 2
  | 5 => aux
  | _ => 0

def flowStepTime (t h : ℚ) (x : ℝ) : ℝ := t + (h : ℝ) * x

private theorem stepTime_coefficient (t h : ℚ) (n : ℕ) :
    timeCoefficient (Icc 0 1) 0 (flowStepTime t h) n =
      if n = 0 then (t : ℝ) else if n = 1 then (h : ℝ) else 0 := by
  cases n with
  | zero => simp [flowStepTime]
  | succ n =>
    have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) :=
      uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num)
    have hx : (0 : ℝ) ∈ Icc 0 1 := by simp
    have h₁ := timeCoefficient_flow_succ (h := (h : ℝ)) (F := fun _ => 1)
      (y := flowStepTime t h) n hs hx (fun u _ => by
        change HasDerivWithinAt (fun x : ℝ => (t : ℝ) + (h : ℝ) * x)
          ((h : ℝ) * 1) (Icc 0 1) u
        exact (((hasDerivAt_id u).const_mul (h : ℝ)).const_add (t : ℝ)).hasDerivWithinAt)
    rw [h₁]
    cases n <;> simp [timeCoefficient_const_succ]

theorem flowAffineInputsFor_sound {reference t h : ℚ} {P aux : IntervalRat} {c : ℝ}
    {y z : ℝ → State} {δ : Fin 4 → ℝ} {n : ℕ} {J : AffineStateJets 4}
    (hc : c ∈ aux) (hθ : (reference : ℝ) + δ 0 ∈ P)
    (hJ : ∀ i k, k ≤ n → (AffineJet.read (J i) k).Encloses
      (timeCoefficient (Icc 0 1) 0 (fun u => y u i) k)
      (timeCoefficient (Icc 0 1) 0 (fun u => z u i) k) δ)
    (j k : ℕ) (hk : k ≤ n) :
    (AffineJet.read (flowAffineInputsFor reference t h P aux J n j) k).Encloses
      (timeCoefficient (Icc 0 1) 0
        (fun u => flowRealInputs (reference : ℝ) c (flowStepTime t h u) (y u) j) k)
      (timeCoefficient (Icc 0 1) 0
        (fun u => flowRealInputs ((reference : ℝ) + δ 0) c (flowStepTime t h u) (z u) j) k) δ := by
  rcases j with _ | _ | _ | _ | _ | _ | j
  · rw [flowAffineInputsFor, AffineJet.read_tabulate _ hk]
    apply AffineBox.encloses_round
    cases k with
    | zero =>
      simp only [timeCoefficient_zero, flowRealInputs]
      exact AffineBox.encloses_variable 0 (IntervalRat.mem_singleton _) hθ
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false, flowRealInputs, timeCoefficient_const_succ]
      exact AffineBox.encloses_constant (by norm_num [IntervalRat.mem_def, IntervalRat.singleton])
  · rw [flowAffineInputsFor, AffineJet.read_tabulate _ hk]
    apply AffineBox.encloses_round
    change AffineBox.Encloses _
      (timeCoefficient (Icc 0 1) 0 (flowStepTime t h) k)
      (timeCoefficient (Icc 0 1) 0 (flowStepTime t h) k) δ
    rw [stepTime_coefficient]
    apply AffineBox.encloses_constant
    split_ifs <;> simp [IntervalRat.mem_def, IntervalRat.singleton]
  · exact hJ 0 k hk
  · exact hJ 1 k hk
  · exact hJ 2 k hk
  · exact constantAffJet_sound hc hk
  · exact constantAffJet_sound (δ := δ) (u := 0)
      (by norm_num [IntervalRat.mem_def, IntervalRat.singleton]) hk

theorem flowRealInputs_smooth {θ c : ℝ} {t h : ℚ} {y : ℝ → State}
    (hy : ContDiffOn ℝ ∞ y (Icc (0 : ℝ) 1)) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun u => flowRealInputs θ c (flowStepTime t h u) (y u) j) (Icc 0 1) := by
  have hp (i : Fin 3) : ContDiffOn ℝ ∞ (fun u => y u i) (Icc 0 1) := by
    let π : State →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact π.contDiff.comp_contDiffOn hy
  rcases j with _ | _ | _ | _ | _ | _ | j
  · exact contDiffOn_const
  · change ContDiffOn ℝ ∞ (flowStepTime t h) (Icc 0 1)
    unfold flowStepTime
    fun_prop
  · exact hp 0
  · exact hp 1
  · exact hp 2
  · exact contDiffOn_const
  · exact contDiffOn_const

end RadialImplosion.Numeric
