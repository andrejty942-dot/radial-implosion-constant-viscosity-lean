import RadialImplosionNumeric.RemainderSlopeChecks
import RadialImplosion.ShortFlowDerivativeRemainder
import RadialImplosion.VariationalFlow

open LeanCert.Core LeanCert.Engine Set
open scoped ContDiff

namespace RadialImplosion.Numeric

private theorem intervalMaxAbs_nonneg (I : IntervalRat) : 0 ≤ I.maxAbs :=
  (abs_nonneg I.lo).trans (le_max_left _ _)

private theorem shortFlowFieldBounds_row {e : Fin 3 → Expr} {env : IntervalEnv}
    {h : ℚ} (hh : 0 ≤ h) {F : ShortFlowFieldBounds}
    (hF : shortFlowFieldBounds e env h = some F) (i : Fin 3) :
    ∃ D, fieldRowBounds (e i) env = some D ∧ h * D.stateNormBound ≤ F.state ∧
      h * D.parameter.maxAbs ≤ F.parameter := by
  unfold shortFlowFieldBounds at hF
  cases ha : fieldRowBounds (e 0) env <;> simp [ha] at hF
  cases hb : fieldRowBounds (e 1) env <;> simp [hb] at hF
  cases hc : fieldRowBounds (e 2) env <;> simp [hc] at hF
  subst F
  fin_cases i
  · exact ⟨_, ha, mul_le_mul_of_nonneg_left (le_max_left _ _) hh,
      mul_le_mul_of_nonneg_left (le_max_left _ _) hh⟩
  · exact ⟨_, hb, mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hh,
      mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hh⟩
  · exact ⟨_, hc, mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hh,
      mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hh⟩

theorem shortFlowFieldBounds_nonneg {e : Fin 3 → Expr} {env : IntervalEnv}
    {h : ℚ} (hh : 0 ≤ h) {F : ShortFlowFieldBounds}
    (hF : shortFlowFieldBounds e env h = some F) : 0 ≤ F.state ∧ 0 ≤ F.parameter := by
  obtain ⟨D, _, hY, hP⟩ := shortFlowFieldBounds_row hh hF 0
  have hD : 0 ≤ D.stateNormBound := by
    unfold FieldRowBounds.stateNormBound
    exact add_nonneg (add_nonneg (intervalMaxAbs_nonneg _) (intervalMaxAbs_nonneg _))
      (intervalMaxAbs_nonneg _)
  exact ⟨(mul_nonneg hh hD).trans hY, (mul_nonneg hh (intervalMaxAbs_nonneg _)).trans hP⟩

noncomputable def checkedStepField (e : Fin 3 → Expr) (t h : ℚ) (c θ u : ℝ)
    (Y : State) : State :=
  fun i => (h : ℝ) * Expr.eval (flowRealInputs θ c (flowStepTime t h u) Y) (e i)

private theorem safe_singleton_transfer {α β : Type} {ρ : α → ℕ → ℝ} {τ : β → ℕ → ℝ}
    {x : α} {y : β} (he : ρ x = τ y) (e : Expr) (hs : expressionSafe ρ {x} e) :
    expressionSafe τ {y} e := by
  induction e <;> simp_all [expressionSafe]

theorem shortFlowFieldLipschitz {e : Fin 3 → Expr} {t h : ℚ} {c : ℝ}
    {P : IntervalRat} {B : Box} {env : IntervalEnv} {F : ShortFlowFieldBounds}
    (hh : 0 ≤ h) (hF : shortFlowFieldBounds e env h = some F)
    (hEnv : ∀ θ ∈ P, ∀ u ∈ Icc (0 : ℝ) 1, ∀ Y ∈ boxSet B,
      envMem (flowRealInputs θ c (flowStepTime t h u) Y) env)
    (hSafe : ∀ θ ∈ P, ∀ u ∈ Icc (0 : ℝ) 1, ∀ Y ∈ boxSet B, ∀ i,
      expressionSafe (fun _ : ℝ => flowRealInputs θ c (flowStepTime t h u) Y) {0} (e i)) :
    (∀ θ ∈ P, ∀ u ∈ Icc (0 : ℝ) 1, LipschitzOnWith
      ⟨(F.state : ℝ), by exact_mod_cast (shortFlowFieldBounds_nonneg hh hF).1⟩
      (checkedStepField e t h c θ u) (boxSet B)) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ Y ∈ boxSet B, LipschitzOnWith
      ⟨(F.parameter : ℝ), by exact_mod_cast (shortFlowFieldBounds_nonneg hh hF).2⟩
      (fun θ => checkedStepField e t h c θ u Y) P.toSet) := by
  have hh₀ : (0 : ℝ) ≤ h := by exact_mod_cast hh
  have hFe := shortFlowFieldBounds_nonneg hh hF
  have hrow {θ u : ℝ} {Y : State} (hθ : θ ∈ P) (hu : u ∈ Icc (0 : ℝ) 1) (hY : Y ∈ boxSet B)
      (i : Fin 3) :
      (∑ j : Fin 3, |deriv (fun s => checkedStepField e t h c θ u (Function.update Y j s) i)
          (Y j)|) ≤ (F.state : ℝ) ∧
      |deriv (fun s => checkedStepField e t h c s u Y i) θ| ≤ (F.parameter : ℝ) := by
    let ρ := flowRealInputs θ c (flowStepTime t h u) Y
    obtain ⟨D, hD, hYS, hPS⟩ := shortFlowFieldBounds_row hh hF i
    obtain ⟨hYDer, hPDer⟩ := fieldRowBounds_sound (hEnv θ hθ u hu Y hY) hD
    have hy (j : Fin 3) : (fun s => checkedStepField e t h c θ u (Function.update Y j s) i) =
        fun s => (h : ℝ) * Expr.evalAlong (e i) ρ (2 + j.val) s := by
      funext s
      rw [checkedStepField, Expr.evalAlong_eq]
      congr 2
      funext k
      fin_cases j <;> rcases k with _ | _ | _ | _ | _ | _ | k <;> rfl
    have hp : (fun s => checkedStepField e t h c s u Y i) =
        fun s => (h : ℝ) * Expr.evalAlong (e i) ρ 0 s := by
      funext s
      rw [checkedStepField, Expr.evalAlong_eq]
      congr 2
      funext k
      rcases k with _ | _ | _ | _ | _ | _ | k <;> rfl
    constructor
    · have hterm (j : Fin 3) :
          |deriv (Expr.evalAlong (e i) ρ (2 + j.val)) (Y j)| ≤ ((D.state j).maxAbs : ℝ) := by
        have hj := IntervalRat.abs_le_maxAbs (hYDer j)
        change |deriv (Expr.evalAlong (e i) ρ (2 + j.val)) (ρ (2 + j.val))| ≤ _ at hj
        have he : ρ (2 + j.val) = Y j := by fin_cases j <;> rfl
        rwa [he] at hj
      simp_rw [hy, deriv_const_mul_field, abs_mul, abs_of_nonneg hh₀, ← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm j) hh₀).trans ?_
      rw [Fin.sum_univ_three]
      exact_mod_cast hYS
    · rw [hp, deriv_const_mul_field, abs_mul, abs_of_nonneg hh₀]
      exact (mul_le_mul_of_nonneg_left (IntervalRat.abs_le_maxAbs hPDer) hh₀).trans (by exact_mod_cast hPS)
  constructor
  · intro θ hθ u hu
    have hd (Y : State) (hY : Y ∈ boxSet B) : DifferentiableAt ℝ (checkedStepField e t h c θ u) Y := by
      apply (contDiffAt_pi.mpr (fun i => ?_)).differentiableAt one_ne_zero
      have hρ (j : ℕ) :
          ContDiffAt ℝ 1 (fun z : State => flowRealInputs θ c (flowStepTime t h u) z j) Y := by
        rcases j with _ | _ | _ | _ | _ | _ | j <;> simp only [flowRealInputs] <;> fun_prop
      exact contDiffAt_const.mul (expression_contDiffAt (mem_singleton Y) hρ (e i)
        (safe_singleton_transfer (x := (0 : ℝ)) (y := Y) rfl _ (hSafe θ hθ u hu Y hY i)))
    apply (convex_pi fun _ _ => convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun Y => fderiv ℝ (checkedStepField e t h c θ u) Y)
    · exact fun Y hY => (hd Y hY).hasFDerivAt.hasFDerivWithinAt
    · intro Y hY
      exact_mod_cast RadialImplosion.state_derivative_norm_le_of_rows (hd Y hY).hasFDerivAt
        (by exact_mod_cast hFe.1) (fun i => (hrow hθ hu hY i).1)
  · intro u hu Y hY
    apply LipschitzOnWith.of_dist_le_mul
    intro θ hθ η hη
    change dist _ _ ≤ (F.parameter : ℝ) * dist θ η
    have hP₀ : (0 : ℝ) ≤ F.parameter := by exact_mod_cast hFe.2
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (mul_nonneg hP₀ dist_nonneg)]
    intro i
    let f (θ : ℝ) := checkedStepField e t h c θ u Y i
    have hdiff (s : ℝ) (hs : s ∈ P.toSet) : DifferentiableAt ℝ f s := by
      have hρ (j : ℕ) :
          ContDiffAt ℝ 1 (fun θ => flowRealInputs θ c (flowStepTime t h u) Y j) s := by
        rcases j with _ | _ | _ | _ | _ | _ | j <;> simp only [flowRealInputs] <;> fun_prop
      exact (contDiffAt_const.mul (expression_contDiffAt (mem_singleton s) hρ (e i)
        (safe_singleton_transfer (x := (0 : ℝ)) (y := s) rfl _
          (hSafe s hs u hu Y hY i)))).differentiableAt one_ne_zero
    have h := (convex_Icc (P.lo : ℝ) P.hi).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (fun s hs => (hdiff s hs).hasDerivAt.hasDerivWithinAt)
      (fun s hs => by rw [Real.norm_eq_abs]; exact (hrow hs hu hY i).2) hη hθ
    simpa only [f, Pi.sub_apply, dist_eq_norm] using h

/-- Pass from the coefficient enclosure at a tube point to the bound on
the difference of integral remainders for the two trajectories. -/
theorem shortFlowRemainderSlope_sound {y z : ℝ → State} (n : ℕ) (i : Fin 3)
    (hy : ContDiffOn ℝ ∞ y (Icc (0 : ℝ) 1)) (hz : ContDiffOn ℝ ∞ z (Icc (0 : ℝ) 1))
    {J : AffineStateJets 4} {F : ShortFlowFieldBounds} {r d : ℝ}
    (hr : 0 ≤ r) (hd : |d| ≤ r) (hP : 0 ≤ F.parameter)
    (hcoeff : ∀ u ∈ Icc (0 : ℝ) 1, (AffineJet.read (J i) (n + 1)).Encloses
      (timeCoefficient (Icc 0 1) u (fun v => y v i) (n + 1))
      (timeCoefficient (Icc 0 1) u (fun v => z v i) (n + 1))
        (flowDisplacement d (z u - y u)))
    (hflow : ∀ u ∈ Icc (0 : ℝ) 1, ‖z u - y u‖ ≤ Real.exp (F.state : ℝ) *
      ((2 + (F.parameter : ℝ)) * r)) :
    |(z 1 i - taylorWithinEval (fun v => z v i) n (Icc 0 1) 0 1) -
      (y 1 i - taylorWithinEval (fun v => y v i) n (Icc 0 1) 0 1)| ≤
      (shortFlowRemainderSlope J n F i : ℝ) * r := by
  let π : State →L[ℝ] ℝ := ContinuousLinearMap.proj i
  apply short_flow_remainder_difference_le n
    ((π.contDiff.comp_contDiffOn hy).of_le (by simp))
    ((π.contDiff.comp_contDiffOn hz).of_le (by simp))
  intro u hu
  let B := AffineJet.read (J i) (n + 1)
  let U := (expIntervalRounded (IntervalRat.singleton F.state)).hi
  have hU : Real.exp (F.state : ℝ) ≤ (U : ℝ) :=
    (mem_expIntervalRounded (IntervalRat.mem_singleton F.state)).2
  have hB : 0 ≤ (shortFlowStateSlope B : ℝ) := by
    apply Rat.cast_nonneg.mpr
    exact Finset.sum_nonneg fun _ _ => intervalMaxAbs_nonneg _
  have hD : 0 ≤ ((B.slope 0).maxAbs : ℝ) := by
    exact_mod_cast intervalMaxAbs_nonneg (B.slope 0)
  have hP₀ : 0 ≤ (F.parameter : ℝ) := by exact_mod_cast hP
  refine (shortFlowCoefficient_sub_le (hcoeff u hu)).trans ?_
  calc
    _ ≤ (shortFlowStateSlope B : ℝ) * ((U : ℝ) * ((2 + (F.parameter : ℝ)) * r)) +
        ((B.slope 0).maxAbs : ℝ) * r :=
      add_le_add (mul_le_mul_of_nonneg_left ((hflow u hu).trans
        (mul_le_mul_of_nonneg_right hU (mul_nonneg (by linarith) hr))) hB)
        (mul_le_mul_of_nonneg_left hd hD)
    _ = _ := by
      simp only [shortFlowRemainderSlope, B, U, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
      ring

private theorem expressionSafe_of_singletons {α : Type*} {ρ : α → ℕ → ℝ} {S : Set α}
    (hne : S.Nonempty) (e : Expr) (h : ∀ x ∈ S, expressionSafe ρ {x} e) :
    expressionSafe ρ S e := by
  induction e
  case const | var => trivial
  case add e f ihe ihf | mul e f ihe ihf =>
    exact ⟨ihe (fun x hx => (h x hx).1), ihf (fun x hx => (h x hx).2)⟩
  case neg e ih | exp e ih => exact ih (fun x hx => h x hx)
  case inv e ih =>
    exact ⟨ih (fun x hx => (h x hx).1), fun x hx => (h x hx).2 x (mem_singleton x)⟩
  all_goals
    obtain ⟨x, hx⟩ := hne
    exact h x hx

theorem shortFlowRemainderSlopeBounds_sound {e : Fin 3 → Expr} {t h : ℚ} (hh : 0 ≤ h)
    {T P aux : IntervalRat} {tube region : Box} {env : IntervalEnv} {n : ℕ} {D : RatState}
    (hD : shortFlowRemainderSlopeBounds e T P aux h tube env n = some D)
    (hregion : boxSet region ⊆ boxSet tube)
    {θ η c r : ℝ} (hθ : θ ∈ P) (hη : η ∈ P) (hc : c ∈ aux) (hr : 0 ≤ r) (hparam : |η - θ| ≤ r)
    (ht : ∀ u ∈ Icc (0 : ℝ) 1, flowStepTime t h u ∈ T)
    (hEnv : ∀ θ ∈ P, ∀ u ∈ Icc (0 : ℝ) 1, ∀ Y ∈ boxSet region,
      envMem (flowRealInputs θ c (flowStepTime t h u) Y) env)
    (hSafe : ∀ θ ∈ P, ∀ u ∈ Icc (0 : ℝ) 1, ∀ Y ∈ boxSet region, ∀ i,
      expressionSafe (fun _ : ℝ => flowRealInputs θ c (flowStepTime t h u) Y) {0} (e i))
    {y z : ℝ → State} (hinit : ‖z 0 - y 0‖ ≤ 2 * r)
    (hyU : MapsTo y (Icc (0 : ℝ) 1) (boxSet region)) (hzU : MapsTo z (Icc (0 : ℝ) 1) (boxSet region))
    (hy : ContDiffOn ℝ ∞ y (Icc (0 : ℝ) 1)) (hz : ContDiffOn ℝ ∞ z (Icc (0 : ℝ) 1))
    (hODEY : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y
      (checkedStepField e t h c θ u (y u)) (Icc 0 1) u)
    (hODEZ : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z
      (checkedStepField e t h c η u (z u)) (Icc 0 1) u) (i : Fin 3) :
    |(z 1 i - taylorWithinEval (fun v => z v i) n (Icc 0 1) 0 1) -
      (y 1 i - taylorWithinEval (fun v => y v i) n (Icc 0 1) 0 1)| ≤ (D i : ℝ) * r := by
  change (shortFlowFieldBounds e env h).bind (fun F =>
    (shortFlowTubeJets e T P aux h tube (n + 1)).bind (fun J =>
      some (shortFlowRemainderSlope J n F))) = some D at hD
  obtain ⟨F, hF, hRest⟩ := Option.bind_eq_some_iff.mp hD
  obtain ⟨J, hJ, hD⟩ := Option.bind_eq_some_iff.mp hRest
  change some (shortFlowRemainderSlope J n F) = some D at hD
  injection hD with hEq
  subst D
  have hP := (shortFlowFieldBounds_nonneg hh hF).2
  have hP₀ : (0 : ℝ) ≤ F.parameter := by exact_mod_cast hP
  obtain ⟨hLip, hPert⟩ := shortFlowFieldLipschitz hh hF hEnv hSafe
  have hflow (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      ‖z u - y u‖ ≤ Real.exp (F.state : ℝ) * ((2 + (F.parameter : ℝ)) * r) := by
    have he (v : ℝ) (hv : v ∈ Ico (0 : ℝ) 1) (Y : State) (hY : Y ∈ boxSet region) :
        dist (checkedStepField e t h c η v Y) (checkedStepField e t h c θ v Y) ≤
          (F.parameter : ℝ) * |η - θ| := by
      have h := (hPert v (Ico_subset_Icc_self hv) Y hY).dist_le_mul η hη θ hθ
      change dist _ _ ≤ (F.parameter : ℝ) * dist η θ at h
      rwa [Real.dist_eq] at h
    have ha := dist_short_trajectories_le (mul_nonneg hP₀ (abs_nonneg (η - θ)))
      (fun v hv => hLip θ hθ v (Ico_subset_Icc_self hv)) he hyU hzU hODEY hODEZ hu
    rw [dist_comm (y u), dist_comm (y 0), dist_eq_norm, dist_eq_norm] at ha
    refine ha.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
    rw [add_mul]
    exact add_le_add hinit (mul_le_mul_of_nonneg_left hparam hP₀)
  have hBoth {α : ℝ} {w : ℝ → State} (hα : α ∈ P)
      (hw : MapsTo w (Icc 0 1) (boxSet region)) (j : Fin 3) :
      expressionSafe (fun u => flowRealInputs α c (flowStepTime t h u) (w u))
        (Icc 0 1) (e j) := by
    apply expressionSafe_of_singletons ⟨0, by simp⟩
    intro u hu
    exact safe_singleton_transfer (x := (0 : ℝ)) (y := u) rfl _
      (hSafe α hα u hu (w u) (hw hu) j)
  apply shortFlowRemainderSlope_sound n i hy hz hr hparam hP _ hflow
  intro u hu
  exact shortFlowTubeJets_sound hu (ht u hu) hc hθ hη (hregion (hyU hu)) (hregion (hzU hu)) hy hz
    (hBoth hθ hyU) (hBoth hη hzU) hODEY hODEZ hJ i (n + 1) le_rfl

end RadialImplosion.Numeric
