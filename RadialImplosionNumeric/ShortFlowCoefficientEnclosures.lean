import RadialImplosionNumeric.AffineFlowCoordinates
import Mathlib.Analysis.Calculus.Deriv.Slope

open LeanCert.Core Filter Set
open scoped ContDiff Topology

namespace RadialImplosion.Numeric

private def tubeConstant (n : ℕ) (A : AffineBox 4) : AffineJet 4 :=
  AffineJet.tabulate n fun k => if k = 0 then A else .constant (IntervalRat.singleton 0)

private theorem tubeConstant_sound {x a b : ℝ} {δ : Fin 4 → ℝ} {A : AffineBox 4}
    {n k : ℕ} (hA : A.Encloses a b δ) (hk : k ≤ n) :
    (AffineJet.read (tubeConstant n A) k).Encloses
      (timeCoefficient (Icc 0 1) x (fun _ => a) k)
      (timeCoefficient (Icc 0 1) x (fun _ => b) k) δ := by
  rw [tubeConstant, AffineJet.read_tabulate _ hk]
  apply AffineBox.encloses_round
  cases k with
  | zero => simpa only [timeCoefficient_zero, ite_true] using hA
  | succ k =>
    simp only [timeCoefficient_const_succ, Nat.succ_ne_zero, ite_false]
    exact AffineBox.encloses_constant (by norm_num [IntervalRat.mem_def, IntervalRat.singleton])

private def tubeAffineInputs (time θ aux : IntervalRat) (h : ℚ) (J : AffineStateJets 4)
    (n : ℕ) : ℕ → AffineJet 4
  | 0 => tubeConstant n (.variableBox θ θ 0)
  | 1 => AffineJet.tabulate n fun k =>
      .constant (if k = 0 then time else IntervalRat.singleton (if k = 1 then h else 0))
  | 2 => J 0
  | 3 => J 1
  | 4 => J 2
  | 5 => tubeConstant n (.constant aux)
  | _ => tubeConstant n (.constant (IntervalRat.singleton 0))

private theorem stepTime_coefficient_on_tube (t h : ℚ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (n : ℕ) :
    timeCoefficient (Icc 0 1) x (flowStepTime t h) n =
      if n = 0 then flowStepTime t h x else if n = 1 then (h : ℝ) else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
    have hh := timeCoefficient_flow_succ (h := (h : ℝ)) (F := fun _ => 1)
      (y := flowStepTime t h) n hs hx (fun u _ => by
        change HasDerivWithinAt (fun x : ℝ => (t : ℝ) + (h : ℝ) * x) ((h : ℝ) * 1) (Icc 0 1) u
        exact (((hasDerivAt_id u).const_mul (h : ℝ)).const_add (t : ℝ)).hasDerivWithinAt)
    rw [hh]
    cases n <;> simp [timeCoefficient_const_succ]

private theorem tubeAffineInputs_sound {t h : ℚ} {T P aux : IntervalRat}
    {x θ η c : ℝ} {y z : ℝ → State} {δ : Fin 4 → ℝ} {n : ℕ} {J : AffineStateJets 4}
    (hx : x ∈ Icc (0 : ℝ) 1) (ht : flowStepTime t h x ∈ T)
    (hc : c ∈ aux) (hθ : θ ∈ P) (hη : η ∈ P) (hδ : η = θ + δ 0)
    (hJ : ∀ i k, k ≤ n → (AffineJet.read (J i) k).Encloses
      (timeCoefficient (Icc 0 1) x (fun u => y u i) k)
      (timeCoefficient (Icc 0 1) x (fun u => z u i) k) δ)
    (j k : ℕ) (hk : k ≤ n) :
    (AffineJet.read (tubeAffineInputs T P aux h J n j) k).Encloses
      (timeCoefficient (Icc 0 1) x
        (fun u => flowRealInputs θ c (flowStepTime t h u) (y u) j) k)
      (timeCoefficient (Icc 0 1) x
        (fun u => flowRealInputs η c (flowStepTime t h u) (z u) j) k) δ := by
  rcases j with _ | _ | _ | _ | _ | _ | j
  · have he : (AffineBox.variableBox P P 0).Encloses θ η δ := by
      rw [hδ] at hη ⊢
      exact AffineBox.encloses_variable 0 hθ hη
    exact tubeConstant_sound he hk
  · change (AffineJet.read (AffineJet.tabulate n fun j =>
      AffineBox.constant (if j = 0 then T else IntervalRat.singleton (if j = 1 then h else 0)))
        k).Encloses (timeCoefficient (Icc 0 1) x (flowStepTime t h) k)
          (timeCoefficient (Icc 0 1) x (flowStepTime t h) k) δ
    rw [AffineJet.read_tabulate _ hk, stepTime_coefficient_on_tube _ _ hx]
    apply AffineBox.encloses_round
    split_ifs
    · exact AffineBox.encloses_constant ht
    · exact AffineBox.encloses_constant (IntervalRat.mem_singleton h)
    · exact AffineBox.encloses_constant (by norm_num [IntervalRat.mem_def, IntervalRat.singleton])
  · exact hJ 0 k hk
  · exact hJ 1 k hk
  · exact hJ 2 k hk
  · exact tubeConstant_sound (AffineBox.encloses_constant hc) hk
  · exact tubeConstant_sound (AffineBox.encloses_constant (I := IntervalRat.singleton 0)
      (x := 0) (by norm_num [IntervalRat.mem_def, IntervalRat.singleton])) hk

/-- Coefficients based at any point in the checked tube. The four slopes
correspond to the parameter and the three independent state coordinates. -/
def shortFlowTubeJets (e : Fin 3 → Expr) (T P aux : IntervalRat) (h : ℚ)
    (B : Box) (n : ℕ) : Option (AffineStateJets 4) :=
  stateAffineJets e (tubeAffineInputs T P aux h) h
    (fun i => AffineBox.variableBox (B i) (B i) i.succ) n

theorem shortFlowTubeJets_sound {e : Fin 3 → Expr} {t h : ℚ} {T P aux : IntervalRat} {B : Box}
    {x θ η c : ℝ} {y z : ℝ → State} (hx : x ∈ Icc (0 : ℝ) 1) (ht : flowStepTime t h x ∈ T)
    (hc : c ∈ aux) (hθ : θ ∈ P) (hη : η ∈ P) (hY : y x ∈ boxSet B) (hZ : z x ∈ boxSet B)
    (hy : ContDiffOn ℝ ∞ y (Icc (0 : ℝ) 1)) (hz : ContDiffOn ℝ ∞ z (Icc (0 : ℝ) 1))
    (hSafeY : ∀ i, expressionSafe (fun u => flowRealInputs θ c (flowStepTime t h u) (y u))
      (Icc 0 1) (e i))
    (hSafeZ : ∀ i, expressionSafe (fun u => flowRealInputs η c (flowStepTime t h u) (z u))
      (Icc 0 1) (e i))
    (hODEY : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y
      ((h : ℝ) • fun i => Expr.eval (flowRealInputs θ c (flowStepTime t h u) (y u)) (e i))
      (Icc 0 1) u)
    (hODEZ : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z
      ((h : ℝ) • fun i => Expr.eval (flowRealInputs η c (flowStepTime t h u) (z u)) (e i))
      (Icc 0 1) u)
    {n : ℕ} {J : AffineStateJets 4} (hJ : shortFlowTubeJets e T P aux h B n = some J) :
    ∀ i k, k ≤ n → (AffineJet.read (J i) k).Encloses
      (timeCoefficient (Icc 0 1) x (fun u => y u i) k)
      (timeCoefficient (Icc 0 1) x (fun u => z u i) k)
        (flowDisplacement (η - θ) (z x - y x)) := by
  let δ := flowDisplacement (η - θ) (z x - y x)
  have hδ : η = θ + δ 0 := by change η = θ + (η - θ); ring
  have h0 (i : Fin 3) : (AffineBox.variableBox (B i) (B i) i.succ).Encloses (y x i) (z x i) δ := by
    have he : y x i + δ i.succ = z x i := by change y x i + (z x i - y x i) = _; ring
    rw [← he]
    exact AffineBox.encloses_variable i.succ (hY i (mem_univ _)) (he.symm ▸ hZ i (mem_univ _))
  have h := stateAffineJets_sound hx h0 hODEY hODEZ
    (flowRealInputs_smooth hy) (flowRealInputs_smooth hz) hSafeY hSafeZ
    (fun _ _ hin => tubeAffineInputs_sound hx ht hc hθ hη hδ hin) hJ
  exact fun i => (h i).2

def shortFlowStateSlope (A : AffineBox 4) : ℚ := ∑ j : Fin 3, (A.slope j.succ).maxAbs

/-- For a variation in one input coordinate, a checked slope interval
also contains the partial derivative of the coefficient. -/
theorem shortFlowCoefficient_partialDerivative_mem {A : AffineBox 4} {j : Fin 4}
    {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 0)
    (hA : ∀ᶠ t in 𝓝[≠] (0 : ℝ), A.Encloses (f 0) (f t) (Pi.single j t)) :
    d ∈ A.slope j := by
  rw [IntervalRat.mem_def]
  apply isClosed_Icc.mem_of_tendsto hd.tendsto_slope_zero
  filter_upwards [hA, self_mem_nhdsWithin] with t ht ht₀
  have ht₀' : t ≠ (0 : ℝ) := ht₀
  obtain ⟨_, _, w, hw, hEq⟩ := ht
  have htEq : f t - f 0 = w j * t := by
    rw [hEq, Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  have hs : t⁻¹ * (w j * t) = w j := by
    rw [mul_comm (w j) t, ← mul_assoc, inv_mul_cancel₀ ht₀', one_mul]
  have hw' : w j ∈ Icc (((A.slope j).lo : ℚ) : ℝ) ((A.slope j).hi : ℝ) :=
    (IntervalRat.mem_def (w j) (A.slope j)).mp (hw j)
  simpa only [zero_add, smul_eq_mul, htEq, hs] using hw'

theorem shortFlowCoefficient_sub_le {A : AffineBox 4} {a b d : ℝ} {v : State}
    (h : A.Encloses a b (flowDisplacement d v)) :
    |b - a| ≤ (shortFlowStateSlope A : ℝ) * ‖v‖ + ((A.slope 0).maxAbs : ℝ) * |d| := by
  obtain ⟨_, _, w, hw, he⟩ := h
  rw [he, Fin.sum_univ_succ]
  change |w 0 * d + ∑ j : Fin 3, w j.succ * v j| ≤ _
  calc
    _ ≤ |w 0 * d| + |∑ j : Fin 3, w j.succ * v j| := abs_add_le ..
    _ ≤ ((A.slope 0).maxAbs : ℝ) * |d| +
        ∑ j : Fin 3, ((A.slope j.succ).maxAbs : ℝ) * ‖v‖ := by
      apply add_le_add
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (IntervalRat.abs_le_maxAbs (hw 0)) (abs_nonneg _)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (IntervalRat.abs_le_maxAbs (hw j.succ))
          (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j)
          (abs_nonneg _) ((abs_nonneg _).trans (IntervalRat.abs_le_maxAbs (hw j.succ)))
    _ = _ := by rw [shortFlowStateSlope, Rat.cast_sum, Finset.sum_mul, add_comm]

end RadialImplosion.Numeric
