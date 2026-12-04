import ConstantViscosity.CanonicalArcs
import RadialImplosionNumeric.TaylorEndpoint
import RadialImplosionNumeric.VectorJets

open LeanCert.Core RadialImplosion RadialImplosion.Numeric Set
open scoped ContDiff

namespace ConstantViscosity

private def inputJet (n : ℕ) (f : ℕ → IntervalRat) : TaylorJet :=
  Array.ofFn fun j : Fin (n + 1) => f j

private theorem read_inputJet {n j : ℕ} (f : ℕ → IntervalRat) (hj : j ≤ n) :
    readJet (inputJet n f) j = f j := by
  simp [readJet, inputJet, Nat.lt_succ_of_le hj]

private def stepInputJets (E T : IntervalRat) (h : ℚ) (A : StateJets) (n : ℕ) : ℕ → TaylorJet
  | 0 => inputJet n fun j => if j = 0 then E else IntervalRat.singleton 0
  | 1 => inputJet n fun j => if j = 0 then T else IntervalRat.singleton (if j = 1 then h else 0)
  | 2 => A 0
  | 3 => A 1
  | 4 => A 2
  | 5 => inputJet n fun j =>
      if j = 0 then roundJetInterval matchLogBox else IntervalRat.singleton 0
  | _ + 6 => inputJet n fun _ => IntervalRat.singleton 0

private theorem stepInputJets_head (E T : IntervalRat) (h : ℚ) (B : StateBox)
    (A : StateJets) (n : ℕ) (hA : ∀ i, readJet (A i) 0 = B i) :
    (fun j => readJet (stepInputJets E T h A n j) 0) = intervalEnv E T B := by
  funext j
  rcases j with _ | _ | _ | _ | _ | _ | j <;>
    simp [stepInputJets, intervalEnv, read_inputJet, hA]

private theorem stepTimeCoefficient_succ (k : ArcKind) (i : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (n : ℕ) :
    timeCoefficient (Icc 0 1) x (scaledTime k i) (n + 1) = if n = 0 then (k.step : ℝ) else 0 := by
  have h := timeCoefficient_flow_succ (h := (k.step : ℝ)) (F := fun _ => 1)
    (y := scaledTime k i) n (uniqueDiffOn_Icc (by norm_num)) hx (fun u _ => by
      change HasDerivWithinAt (fun v : ℝ => (k.nodeTime i : ℝ) + (k.step : ℝ) * v)
        ((k.step : ℝ) * 1) (Icc 0 1) u
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id u).const_mul (k.step : ℝ)).const_add (k.nodeTime i : ℝ)).hasDerivWithinAt)
  rw [h]
  cases n <;> simp [timeCoefficient_const_succ]

private theorem stepInputJets_sound {k : ArcKind} {i : ℕ} {e x : ℝ} {y : ℝ → RadialImplosion.State}
    {E T : IntervalRat} (he : e ∈ E) (hx : x ∈ Icc (0 : ℝ) 1) (hT : scaledTime k i x ∈ T)
    (n : ℕ) (A : StateJets)
    (hA : ∀ l j, j ≤ n → timeCoefficient (Icc 0 1) x (fun u => y u l) j ∈ readJet (A l) j)
    (v j : ℕ) (hj : j ≤ n) :
    timeCoefficient (Icc 0 1) x (fun u => realEnv e (scaledTime k i u) (y u) v) j ∈
      readJet (stepInputJets E T k.step A n v) j := by
  rcases v with _ | _ | _ | _ | _ | _ | v
  · rw [stepInputJets, read_inputJet _ hj]
    cases j with
    | zero => simpa [realEnv] using he
    | succ j => simpa [realEnv, timeCoefficient_const_succ] using IntervalRat.mem_singleton 0
  · rw [stepInputJets, read_inputJet _ hj]
    rcases j with _ | _ | j
    · simpa [realEnv] using hT
    · simpa [realEnv, stepTimeCoefficient_succ k i hx 0] using IntervalRat.mem_singleton k.step
    · simpa [realEnv, stepTimeCoefficient_succ k i hx (j + 1)] using IntervalRat.mem_singleton 0
  · exact hA 0 j hj
  · exact hA 1 j hj
  · exact hA 2 j hj
  · rw [stepInputJets, read_inputJet _ hj]
    cases j with
    | zero => simpa [realEnv] using mem_roundJetInterval matchLog_mem
    | succ j => simpa [realEnv, timeCoefficient_const_succ] using IntervalRat.mem_singleton 0
  · rw [stepInputJets, read_inputJet _ hj]
    cases j <;> simpa [realEnv, timeCoefficient_const_succ] using IntervalRat.mem_singleton 0

private theorem curveEnv_smooth {k : ArcKind} {i : ℕ} {e : ℝ} {y : ℝ → RadialImplosion.State}
    (hy : ContDiffOn ℝ ∞ y (Icc 0 1)) (v : ℕ) :
    ContDiffOn ℝ ∞ (fun u => realEnv e (scaledTime k i u) (y u) v) (Icc 0 1) := by
  have hc (j : Fin 3) : ContDiffOn ℝ ∞ (fun u => y u j) (Icc 0 1) := by
    let π : RadialImplosion.State →L[ℝ] ℝ := ContinuousLinearMap.proj j
    exact π.contDiff.comp_contDiffOn hy
  rcases v with _ | _ | _ | _ | _ | _ | v
  · exact contDiffOn_const
  · change ContDiffOn ℝ ∞ (scaledTime k i) (Icc 0 1)
    unfold scaledTime
    fun_prop
  · exact hc 0
  · exact hc 1
  · exact hc 2
  · exact contDiffOn_const
  · exact contDiffOn_const

/-- Taylor coefficients at an arbitrary point of a checked short-flow tube. -/
def stepTubeJets (k : ArcKind) (i : Fin k.count) (n : ℕ) : Option StateJets :=
  stateJets (fieldExpr k) (stepInputJets parameterBox (k.stepTime i) k.step) k.step (k.tubeRow i).tube n

theorem stepTubeJets_computed (k : ArcKind) (i : Fin k.count) (n : ℕ) :
    (stepTubeJets k i n).isSome = true := by
  let B := (k.tubeRow i).tube
  let inputs := stepInputJets parameterBox (k.stepTime i) k.step
  have hhead (m : ℕ) (A : StateJets) (hA : ∀ j, readJet (A j) 0 = B j) :
      (fun j => readJet (inputs A m j) 0) = intervalEnv parameterBox (k.stepTime i) B :=
    stepInputJets_head _ _ _ _ _ _ hA
  have hbase := hhead 0 (baseStateJets B) (read_baseStateJets B)
  have h₀ : (fieldJets (fieldExpr k) (inputs (baseStateJets B) 0) 0).isSome = true := by
    apply fieldJets_computed
    intro j
    have h := List.all_eq_true.mp (k.tubeRow_checked i) j (List.mem_finRange j)
    change (expressionJetHead (intervalEnv parameterBox (k.stepTime i) B) (fieldExpr k j)).any _ =
      true at h
    have he := expressionJet_head_eq (inputs (baseStateJets B) 0) 0 (fieldExpr k j)
    rw [hbase] at he
    cases hJ : expressionJet (inputs (baseStateJets B) 0) 0 (fieldExpr k j) with
    | none =>
      have hNone : expressionJetHead (intervalEnv parameterBox (k.stepTime i) B)
          (fieldExpr k j) = none := by simpa [hJ] using he.symm
      simp [hNone] at h
    | some J => rfl
  exact stateJets_computed (h := k.step) h₀ (fun m A hA => (hhead m A hA).trans hbase.symm) n

def stepTaylorRemainder (k : ArcKind) (i : Fin k.count) (n : ℕ) (j : Fin 3) : IntervalRat :=
  ((stepTubeJets k i (n + 1)).map fun A => readJet (A j) (n + 1)).getD (IntervalRat.singleton 0)

/-- The old integral remainder theorem applies to each exact step of the
constant-viscosity shooting mesh, including order fourteen. -/
theorem stepTaylorRemainder_sound (k : ArcKind) (i : Fin k.count) {x : ℝ × RadialImplosion.State}
    (hx : x ∈ stepInput k i) (n : ℕ) (j : Fin 3) :
    stepCurve k i x 1 j - taylorWithinEval (fun u => stepCurve k i x u j) n (Icc 0 1) 0 1 ∈
      stepTaylorRemainder k i n j := by
  let y := stepCurve k i x
  obtain ⟨_, hTube, hy, hODE⟩ := stepCurve_spec k i hx
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp (stepTubeJets_computed k i (n + 1))
  rw [stepTaylorRemainder, hA, Option.map_some, Option.getD_some]
  apply taylorRemainder_mem n _ ((contDiffOn_pi.mp hy j).of_le (by simp))
  intro u hu
  have huc := Ioo_subset_Icc_self hu
  have hs (l : Fin 3) :
      expressionSafe (fun t => realEnv x.1 (scaledTime k i t) (y t)) (Icc 0 1) (fieldExpr k l) :=
    fieldExpr_safe_on (k := k) (i := i) (fun _ _ => hx.1) (fun _ ht => scaledTime_mem k i ht)
      hTube l
  have hb := stateJets_sound (e := fieldExpr k) (y := y)
    (ρ := fun t => realEnv x.1 (scaledTime k i t) (y t))
    huc (hTube huc) hODE hs (curveEnv_smooth hy)
    (stepInputJets_sound hx.1 huc (scaledTime_mem k i huc)) hA
  exact (hb j).2 (n + 1) le_rfl

/-- Taylor coefficients at the initial time of a step. The initial data
can be singletons when enclosing the nominal trajectory. -/
def stepStartJets (k : ArcKind) (i : Fin k.count) (E : IntervalRat) (B : StateBox)
    (n : ℕ) : Option StateJets :=
  stateJets (fieldExpr k) (stepInputJets E (IntervalRat.singleton (k.nodeTime i)) k.step)
    k.step B n

/-- Enclose the sum of the initial Taylor coefficients at one input. -/
theorem stepPolynomial_mem (k : ArcKind) (i : Fin k.count) {x : ℝ × RadialImplosion.State}
    (hx : x ∈ stepInput k i) {E : IntervalRat} {B : StateBox} (he : x.1 ∈ E)
    (hb : x.2 ∈ boxSet B) {n : ℕ} {A : StateJets}
    (hA : stepStartJets k i E B n = some A) (j : Fin 3) :
    taylorWithinEval (fun u => stepCurve k i x u j) n (Icc 0 1) 0 1 ∈
      sumBoxes (readJet (A j)) (n + 1) := by
  let y := stepCurve k i x
  obtain ⟨hstart, hTube, hy, hODE⟩ := stepCurve_spec k i hx
  have hzero : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hT : scaledTime k i 0 ∈ IntervalRat.singleton (k.nodeTime i) := by
    simpa [scaledTime] using IntervalRat.mem_singleton (k.nodeTime i)
  have hs (l : Fin 3) :
      expressionSafe (fun t => realEnv x.1 (scaledTime k i t) (y t)) (Icc 0 1) (fieldExpr k l) :=
    fieldExpr_safe_on (k := k) (i := i) (fun _ _ => hx.1) (fun _ ht => scaledTime_mem k i ht)
      hTube l
  have hzeroState : y 0 ∈ boxSet B := by
    change stepCurve k i x 0 ∈ boxSet B
    rwa [hstart]
  have hjets := stateJets_sound (e := fieldExpr k) (y := y)
    (ρ := fun t => realEnv x.1 (scaledTime k i t) (y t))
    hzero hzeroState hODE hs (curveEnv_smooth hy)
    (stepInputJets_sound he hzero hT) hA
  rw [taylorAtOne_eq_sum]
  exact mem_sumBoxes _ _ _ (fun m hm => (hjets j).2 m (Nat.le_of_lt_succ hm))

/-- Sum the initial Taylor coefficients and the certified tube remainder
to enclose the exact short-flow endpoint. -/
theorem stepEndpoint_mem (k : ArcKind) (i : Fin k.count) {x : ℝ × RadialImplosion.State}
    (hx : x ∈ stepInput k i) {E : IntervalRat} {B : StateBox} (he : x.1 ∈ E)
    (hb : x.2 ∈ boxSet B) {n : ℕ} {A : StateJets}
    (hA : stepStartJets k i E B n = some A) (j : Fin 3) :
    stepCurve k i x 1 j ∈ (sumBoxes (readJet (A j)) (n + 1)).add (stepTaylorRemainder k i n j) := by
  let y := stepCurve k i x
  let P := taylorWithinEval (fun u => y u j) n (Icc 0 1) 0 1
  have hpoly := stepPolynomial_mem k i hx he hb hA j
  have hrem : y 1 j - P ∈ stepTaylorRemainder k i n j := stepTaylorRemainder_sound k i hx n j
  have h := IntervalRat.mem_add hpoly hrem
  rwa [show P + (y 1 j - P) = y 1 j by ring] at h

end ConstantViscosity
