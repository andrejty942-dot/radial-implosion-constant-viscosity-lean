import ConstantViscosity.TailReconstruction
import RadialImplosionNumeric.StateBoxes
import LeanCert.Engine.AD.Dyadic

open LeanCert.Core LeanCert.Engine MeasureTheory Metric RadialImplosion Set
open RadialImplosion.Numeric (Box boxSet)

namespace ConstantViscosity

noncomputable section

attribute [local irreducible] tailPoly

private def logRange : IntervalRat := ⟨-0.083, 0.001, by norm_num⟩
private def speedRange : IntervalRat := ⟨-3.722493, -3.403912963, by norm_num⟩
private def derivativeRange : IntervalRat := ⟨-15.929, -13.733, by norm_num⟩
private def stateBox : Box := ![logRange, speedRange, derivativeRange]

private theorem parameter_close {p : Parameter} (hp : p ∈ tailBox) (j : Fin 3) :
    |p j - referenceParameter j| ≤ matchingRadius := by
  rw [← Real.norm_eq_abs, ← Pi.sub_apply]
  exact (norm_le_pi_norm (p - referenceParameter) j).trans
    (by simpa [tailBox, mem_closedBall, dist_eq_norm] using hp)

private theorem derivative_mem {p : Parameter} (hp : p ∈ tailBox)
    {w : C(Icc (0 : ℝ) tailH, ℝ)} (hw : w ∈ closedBall (tailSeed p) 1) (s : ℝ) :
    w (projIcc 0 tailH tailH_pos.le s) ∈ derivativeRange := by
  let r := projIcc 0 tailH tailH_pos.le s
  have hr := (TailStartVerification.tailPolynomial_tube hp r.2).2
  have h := (ContinuousMap.dist_le zero_le_one).mp (mem_closedBall.mp hw) r
  rw [Real.dist_eq, abs_le] at h
  change -1 ≤ w r - rpsEval (tailPoly p 28).2.2 r ∧
    w r - rpsEval (tailPoly p 28).2.2 r ≤ 1 at h
  rw [IntervalRat.mem_def]
  norm_num [derivativeRange]
  exact ⟨by linarith [h.1, hr.1], by linarith [h.2, hr.2]⟩

private theorem speed_mem {p : Parameter} (hp : p ∈ tailBox)
    {w : C(Icc (0 : ℝ) tailH, ℝ)} (hw : w ∈ closedBall (tailSeed p) 1)
    {s : ℝ} (hs : s ∈ Icc 0 tailH) :
    tailArcSpeed tailH_pos.le (p 2) w s ∈ speedRange := by
  let W := w ∘ projIcc 0 tailH tailH_pos.le
  have hW : Continuous W := w.continuous.comp continuous_projIcc
  have hWb (z : ℝ) : -15.929 ≤ W z ∧ W z ≤ -13.733 := by
    have h := derivative_mem hp hw z
    rw [IntervalRat.mem_def] at h
    simpa [derivativeRange, W] using h
  have hlo := intervalIntegral.integral_mono_on hs.1
    (continuous_const.intervalIntegrable 0 s :
      IntervalIntegrable (fun _ => (-15.929 : ℝ)) volume 0 s)
    (hW.intervalIntegrable 0 s) (fun z _ => (hWb z).1)
  have hup := intervalIntegral.integral_mono_on hs.1 (hW.intervalIntegrable 0 s)
    (continuous_const.intervalIntegrable 0 s :
      IntervalIntegrable (fun _ => (-13.733 : ℝ)) volume 0 s)
    (fun z _ => (hWb z).2)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlo hup
  have hB := abs_le.mp (parameter_close hp 2)
  norm_num [referenceParameter, matchingRadius] at hB
  have hs' : s ≤ (1 : ℝ) / 50 := hs.2
  rw [IntervalRat.mem_def]
  norm_num [speedRange]
  change -(3722493 / 1000000 : ℝ) ≤ p 2 + (∫ z in 0..s, W z) ∧
    p 2 + (∫ z in 0..s, W z) ≤ -(3403912963 / 1000000000)
  exact ⟨by linarith [hB.1], by linarith [hB.2, hs.1]⟩

private theorem denominator_pos_bound {s ψ : ℝ} (hs : s ∈ Icc 0 tailH)
    (hψ : ψ ∈ speedRange) : (0.9069 : ℝ) < 1 + s * ψ / b 0 := by
  rw [IntervalRat.mem_def] at hψ
  norm_num [speedRange] at hψ
  have hs' : s ≤ (1 : ℝ) / 50 := hs.2
  have hlo := (mul_le_mul_of_nonpos_right hs' (by norm_num : -(3722493 / 1000000 : ℝ) ≤ 0)).trans
    (mul_le_mul_of_nonneg_left hψ.1 hs.1)
  rw [b_zero]
  linarith

theorem tailTube_denominator {p : Parameter} (hp : p ∈ tailBox)
    {w : C(Icc (0 : ℝ) tailH, ℝ)} (hw : w ∈ closedBall (tailSeed p) 1)
    {s : ℝ} (hs : s ∈ Icc 0 tailH) :
    (0.9069 : ℝ) < tailMassDenominator 0 (tailArcSpeed tailH_pos.le (p 2) w) s :=
  denominator_pos_bound hs (speed_mem hp hw hs)

private theorem mass_derivative_range {s ψ w : ℝ} (hs : s ∈ Icc 0 tailH)
    (hψ : ψ ∈ speedRange) (hw : w ∈ derivativeRange) :
    -4.11 ≤ tailF 0 s ψ w ∧ tailF 0 s ψ w ≤ 0 := by
  have hd := denominator_pos_bound hs hψ
  rw [IntervalRat.mem_def] at hψ hw
  norm_num [speedRange, derivativeRange, b_zero] at hψ hw hd
  have hs' : s ≤ (1 : ℝ) / 50 := hs.2
  have hlo := (mul_le_mul_of_nonpos_right hs' (by norm_num : -(15929 / 1000 : ℝ) ≤ 0)).trans
    (mul_le_mul_of_nonneg_left hw.1 hs.1)
  have hup := mul_nonpos_of_nonneg_of_nonpos hs.1 (hw.2.trans (by norm_num))
  have hden : 0 < 1 + s * ψ / (4 / 5 : ℝ) := by linarith
  have hf : tailF 0 s ψ w = (ψ - s * w / (4 / 5 : ℝ)) /
      (1 + s * ψ / (4 / 5 : ℝ)) := by norm_num [tailF, b_zero, sigma_zero, beta_zero]
  rw [hf]
  exact ⟨(le_div_iff₀ hden).mpr (by linarith [hψ.1]), div_nonpos_of_nonpos_of_nonneg
    (by linarith [hψ.2]) hden.le⟩

private theorem log_mem {p : Parameter} (hp : p ∈ tailBox)
    {w : C(Icc (0 : ℝ) tailH, ℝ)} (hw : w ∈ closedBall (tailSeed p) 1)
    {s : ℝ} (hs : s ∈ Icc 0 tailH) :
    tailArcLog tailH_pos.le 0 (p 1) (p 2) w s ∈ logRange := by
  let W := w ∘ projIcc 0 tailH tailH_pos.le
  let ψ := tailArcSpeed tailH_pos.le (p 2) w
  let ℓ := tailArcLog tailH_pos.le 0 (p 1) (p 2) w
  have hW : Continuous W := w.continuous.comp continuous_projIcc
  have hψ (r : ℝ) : HasDerivAt ψ (W r) r := tailSpeed_hasDerivAt hW
  have hψc : Continuous ψ :=
    continuous_iff_continuousAt.mpr fun r => (hψ r).continuousAt
  have hb : b 0 ≠ 0 := by norm_num [b_zero]
  have hℓ (r : ℝ) (hr : r ∈ Icc 0 tailH) : HasDerivAt ℓ (tailF 0 r (ψ r) (W r)) r := by
    refine (tailLogDensity_hasDerivAt (logA := p 1) hr.1 hψc hb ?_ (hψ r)).sub_const _
    intro z hz
    exact (lt_trans (by norm_num) (tailTube_denominator hp hw ⟨hz.1, hz.2.trans hr.2⟩)).ne'
  let g (r : ℝ) := ℓ r + 2.055 * r
  have hg (r : ℝ) (hr : r ∈ Icc 0 tailH) :
      HasDerivWithinAt g (tailF 0 r (ψ r) (W r) + 2.055) (Icc 0 tailH) r := by
    simpa [g] using ((hℓ r hr).fun_add ((hasDerivAt_id r).const_mul 2.055)).hasDerivWithinAt
  have hbound (r : ℝ) (hr : r ∈ Icc 0 tailH) :
      ‖tailF 0 r (ψ r) (W r) + 2.055‖ ≤ 2.055 := by
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨hlo, hup⟩ := mass_derivative_range hr (speed_mem hp hw hr) (derivative_mem hp hw r)
    change -4.11 ≤ tailF 0 r (ψ r) (W r) at hlo
    change tailF 0 r (ψ r) (W r) ≤ 0 at hup
    exact ⟨by linarith, by linarith⟩
  have he := (convex_Icc 0 tailH).norm_image_sub_le_of_norm_hasDerivWithin_le hg hbound
    ⟨le_rfl, tailH_pos.le⟩ hs
  have hg₀ : g 0 = 0 := by simp [g, ℓ, tailArcLog]
  simp only [hg₀, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs.1, abs_le] at he
  have hs' : s ≤ (1 : ℝ) / 50 := hs.2
  rw [IntervalRat.mem_def]
  norm_num [logRange]
  change -(83 / 1000 : ℝ) ≤ ℓ s ∧ ℓ s ≤ 1 / 1000
  change - (2.055 * s) ≤ ℓ s + 2.055 * s ∧ ℓ s + 2.055 * s ≤ 2.055 * s at he
  exact ⟨by linarith [he.1], by linarith [he.2]⟩

private theorem reconstructed_mem {p : Parameter} (hp : p ∈ tailBox)
    {w : C(Icc (0 : ℝ) tailH, ℝ)} (hw : w ∈ closedBall (tailSeed p) 1)
    {s : ℝ} (hs : s ∈ Icc 0 tailH) :
    ![tailArcLog tailH_pos.le 0 (p 1) (p 2) w s, tailArcSpeed tailH_pos.le (p 2) w s,
      w (projIcc 0 tailH tailH_pos.le s)] ∈ boxSet stateBox := by
  intro j _
  fin_cases j
  · exact log_mem hp hw hs
  · exact speed_mem hp hw hs
  · exact derivative_mem hp hw s

local instance : Add Expr := ⟨Expr.add⟩
local instance : Sub Expr := ⟨fun x y => .add x (.neg y)⟩
local instance : Mul Expr := ⟨Expr.mul⟩
local instance : Div Expr := ⟨fun x y => .mul x (.inv y)⟩

private def forceExpr : Expr :=
  let C := Expr.const
  let s := Expr.var 2
  let ℓ := Expr.var 3
  let ψ := Expr.var 4
  let w := Expr.var 5
  let bInv := C (5 / 4)
  let d := C 1 + bInv * (s * ψ)
  let F := (ψ - bInv * (s * w)) / d
  let U := C (3 / 4) + bInv * (s * F)
  let J := C (-35 / 16) * ψ + C (15 / 16) * (s * w)
  let m := Expr.exp ℓ
  let e := Expr.exp (C (5 / 3) * ℓ) * Expr.exp (C (2 / 3) * Expr.var 1)
  let ν := (C 2 * Expr.var 0) * Expr.exp (.neg (.var 1))
  (C 1 - m * d) * w - (m * C (1 / 4)) * (ψ * ψ) - e * U - ν * J

private def tailRealEnv (p : Parameter) (s : ℝ) (Z : State) : ℕ → ℝ
  | 0 => p 0
  | 1 => p 1
  | 2 => s
  | 3 => Z 0
  | 4 => Z 1
  | 5 => Z 2
  | _ + 6 => 0

private def tailIntervalEnv : IntervalEnv
  | 0 => ⟨0.5387308000335, 0.5387308200335, by norm_num⟩
  | 1 => ⟨4.134811012358, 4.134811032358, by norm_num⟩
  | 2 => ⟨0, 0.02, by norm_num⟩
  | 3 => logRange
  | 4 => speedRange
  | 5 => derivativeRange
  | _ + 6 => IntervalRat.singleton 0

private theorem env_ok {p : Parameter} (hp : p ∈ tailBox) {s : ℝ} (hs : s ∈ Icc 0 tailH)
    {Z : State} (hZ : Z ∈ boxSet stateBox) : ∀ j, tailRealEnv p s Z j ∈ tailIntervalEnv j := by
  rintro (_ | _ | _ | _ | _ | _ | j)
  · have h := abs_le.mp (parameter_close hp 0)
    norm_num [IntervalRat.mem_def, tailRealEnv, tailIntervalEnv, referenceParameter, matchingRadius] at h ⊢
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · have h := abs_le.mp (parameter_close hp 1)
    norm_num [IntervalRat.mem_def, tailRealEnv, tailIntervalEnv, referenceParameter, matchingRadius] at h ⊢
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · have h := hs
    norm_num [IntervalRat.mem_def, tailIntervalEnv, tailRealEnv, tailH, Set.mem_Icc] at h ⊢
    exact h
  · exact hZ 0 (mem_univ _)
  · exact hZ 1 (mem_univ _)
  · exact hZ 2 (mem_univ _)
  · change (0 : ℝ) ∈ IntervalRat.singleton 0
    norm_num [IntervalRat.mem_def, IntervalRat.singleton]

private def stateForce (p : Parameter) (hp : p ∈ tailBox) (s : ℝ) (Z : State) : ℝ :=
  letI : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
  tailRelativeForce 0 (p 1) s (Z 0) (Z 1) (Z 2)

private theorem eval_add (ρ : ℕ → ℝ) (x y : Expr) :
    Expr.eval ρ (x + y) = Expr.eval ρ x + Expr.eval ρ y := rfl

private theorem eval_sub (ρ : ℕ → ℝ) (x y : Expr) :
    Expr.eval ρ (x - y) = Expr.eval ρ x - Expr.eval ρ y :=
  (sub_eq_add_neg _ _).symm

private theorem eval_mul (ρ : ℕ → ℝ) (x y : Expr) :
    Expr.eval ρ (x * y) = Expr.eval ρ x * Expr.eval ρ y := rfl

private theorem eval_div (ρ : ℕ → ℝ) (x y : Expr) :
    Expr.eval ρ (x / y) = Expr.eval ρ x / Expr.eval ρ y :=
  (div_eq_mul_inv _ _).symm

private theorem eval_force (p : Parameter) (hp : p ∈ tailBox) (s : ℝ) (Z : State) :
    Expr.eval (tailRealEnv p s Z) forceExpr = stateForce p hp s Z := by
  norm_num [forceExpr, tailRealEnv, stateForce, eval_add, eval_sub, eval_mul, eval_div,
    Expr.eval_exp, Expr.eval_neg, Expr.eval_const, Expr.eval_var, tailRelativeForce,
    tailViscousScale, epsilon, tailF, b_zero, beta_zero, sigma_zero, gamma, pow_two]
  ring

private theorem eval_force_along (p : Parameter) (hp : p ∈ tailBox) (s : ℝ) (Z : State)
    (j : Fin 3) : Expr.evalAlong forceExpr (tailRealEnv p s Z) (3 + j.val) =
      fun z => stateForce p hp s (Function.update Z j z) := by
  funext z
  rw [Expr.evalAlong_eq, ← eval_force]
  congr 1
  funext k
  fin_cases j <;> rcases k with _ | _ | _ | _ | _ | _ | k <;> rfl

private def forceLipRat (j : Fin 3) : ℚ := ![12, 2.3, 0.18] j
private def forceLip (j : Fin 3) : ℝ := (forceLipRat j : ℝ)
private def forceIntervalCfg : DyadicConfig := { precision := -80, taylorDepth := 16 }

private def forcePartialCheck (j : Fin 3) : Bool :=
  match derivIntervalDyadicCheckedOfRat forceExpr tailIntervalEnv (3 + j.val) forceIntervalCfg with
  | .error _ => false
  | .ok I => decide (I.toIntervalRat.maxAbs ≤ forceLipRat j)

set_option maxHeartbeats 0 in
private theorem forcePartials_checked : (List.finRange 3).all forcePartialCheck = true := by
  decide +native

private theorem force_partial {p : Parameter} (hp : p ∈ tailBox) {s : ℝ} (hs : s ∈ Icc 0 tailH)
    {Z : State} (hZ : Z ∈ boxSet stateBox) (j : Fin 3) :
    |deriv (fun z => stateForce p hp s (Function.update Z j z)) (Z j)| ≤ forceLip j := by
  have hr := env_ok hp hs hZ
  have h := List.all_eq_true.mp forcePartials_checked j (List.mem_finRange j)
  unfold forcePartialCheck at h
  cases hI : derivIntervalDyadicCheckedOfRat forceExpr tailIntervalEnv (3 + j.val) forceIntervalCfg with
  | error => simp [hI] at h
  | ok I =>
    rw [hI] at h
    have hmem := IntervalDyadic.mem_toIntervalRat.mp
      (derivIntervalDyadicCheckedOfRat_correct forceExpr (tailRealEnv p s Z) tailIntervalEnv
        (3 + j.val) forceIntervalCfg I (tailRealEnv p s Z (3 + j.val)) (hr _) hr hI)
    have ht : tailRealEnv p s Z (3 + j.val) = Z j := by fin_cases j <;> rfl
    rw [eval_force_along p hp s Z j, ht] at hmem
    exact (IntervalRat.abs_le_maxAbs hmem).trans (Rat.cast_le.mpr (of_decide_eq_true h))

private theorem update_mem {Z : State} (hZ : Z ∈ boxSet stateBox) {j : Fin 3} {z : ℝ}
    (hz : z ∈ stateBox j) : Function.update Z j z ∈ boxSet stateBox := by
  intro i hi
  by_cases e : i = j
  · subst i
    rw [Function.update_self]
    exact hz
  · simpa only [Function.update_of_ne e] using hZ i hi

private theorem force_change_one {p : Parameter} (hp : p ∈ tailBox) {s : ℝ}
    (hs : s ∈ Icc 0 tailH) {Z : State} (hZ : Z ∈ boxSet stateBox) {j : Fin 3}
    {z : ℝ} (hz : z ∈ stateBox j) :
    |stateForce p hp s (Function.update Z j z) - stateForce p hp s Z| ≤
      forceLip j * |z - Z j| := by
  let f (t : ℝ) := stateForce p hp s (Function.update Z j t)
  let I := (stateBox j).toSet
  have hdiff (t : ℝ) (ht : t ∈ I) : DifferentiableAt ℝ f t := by
    have hu := update_mem hZ ht
    have hd := denominator_pos_bound hs (hu 1 (mem_univ _))
    have hne : 1 + s * (Function.update Z j t) 1 / b 0 ≠ 0 :=
      (lt_trans (by norm_num) hd).ne'
    have hb : b 0 ≠ 0 := by norm_num [b_zero]
    have hX (k : Fin 3) : DifferentiableAt ℝ (fun u => (Function.update Z j u) k) t := by
      by_cases h : k = j
      · subst k
        simp only [Function.update_self]
        exact differentiableAt_id
      · simpa only [Function.update_of_ne h] using differentiableAt_const (𝕜 := ℝ) (c := Z k)
    have h0 := hX 0
    have h1 := hX 1
    have h2 := hX 2
    unfold f stateForce tailRelativeForce tailF
    dsimp only
    fun_prop (disch := first | exact hne | exact hb)
  have hd (t : ℝ) (ht : t ∈ I) : ‖deriv f t‖ ≤ forceLip j := by
    have h := force_partial hp hs (update_mem hZ ht) j
    simp only [Function.update_idem, Function.update_self] at h
    rwa [Real.norm_eq_abs]
  have hI : Convex ℝ I := convex_Icc _ _
  have h := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hdiff t ht).hasDerivAt.hasDerivWithinAt) hd (hZ j (mem_univ _)) hz
  simpa only [f, Function.update_eq_self, Real.norm_eq_abs] using h

private theorem force_difference {p : Parameter} (hp : p ∈ tailBox) {s : ℝ}
    (hs : s ∈ Icc 0 tailH) {U V : State} (hU : U ∈ boxSet stateBox)
    (hV : V ∈ boxSet stateBox) :
    |stateForce p hp s U - stateForce p hp s V| ≤
      0.18 * |U 2 - V 2| + 2.3 * |U 1 - V 1| + 12 * |U 0 - V 0| := by
  let F := stateForce p hp s
  let X := Function.update V 0 (U 0)
  let Y := Function.update X 1 (U 1)
  have hX := update_mem hV (hU 0 (mem_univ _))
  have hY := update_mem hX (hU 1 (mem_univ _))
  have h₀ := force_change_one hp hs hV (hU 0 (mem_univ _))
  have h₁ := force_change_one hp hs hX (hU 1 (mem_univ _))
  have h₂ := force_change_one hp hs hY (hU 2 (mem_univ _))
  have he : Function.update Y 2 (U 2) = U := by
    funext j
    fin_cases j <;> simp [Y, X]
  rw [he] at h₂
  have hX₁ : X 1 = V 1 := Function.update_of_ne (by decide) (U 0) V
  have hY₂ : Y 2 = V 2 := by simp [Y, X]
  change |F X - F V| ≤ _ at h₀
  change |F Y - F X| ≤ forceLip 1 * |U 1 - X 1| at h₁
  change |F U - F Y| ≤ forceLip 2 * |U 2 - Y 2| at h₂
  rw [hX₁] at h₁
  rw [hY₂] at h₂
  change |F U - F V| ≤ _
  norm_num [forceLip, forceLipRat] at h₀ h₁ h₂
  linarith [abs_sub_le (F U) (F Y) (F V), abs_sub_le (F Y) (F X) (F V)]

/-- Certified uniform bound for the difference of the reconstructed nonlinear terms. -/
theorem tailTube_force {p : Parameter} (hp : p ∈ tailBox)
    {w v : C(Icc (0 : ℝ) tailH, ℝ)} (hw : w ∈ closedBall (tailSeed p) 1)
    (hv : v ∈ closedBall (tailSeed p) 1) {s : ℝ} (hs : s ∈ Icc 0 tailH) :
    letI : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
    |tailNonlinearValue tailH_pos.le 0 (p 1) (p 2) w s -
      tailNonlinearValue tailH_pos.le 0 (p 1) (p 2) v s| ≤
      0.18 * |w (projIcc 0 tailH tailH_pos.le s) - v (projIcc 0 tailH tailH_pos.le s)| +
      2.3 * |tailArcSpeed tailH_pos.le (p 2) w s - tailArcSpeed tailH_pos.le (p 2) v s| +
      12 * |tailArcLog tailH_pos.le 0 (p 1) (p 2) w s - tailArcLog tailH_pos.le 0 (p 1) (p 2) v s| := by
  have h := force_difference hp hs (reconstructed_mem hp hw hs) (reconstructed_mem hp hv hs)
  simpa only [stateForce, tailNonlinearValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using h

theorem tailTube_seed_defect {p : Parameter} (hp : p ∈ tailBox)
    {s : ℝ} (hs : s ∈ Icc 0 tailH) :
    letI : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
    let W := rpsEval (tailPoly p 28).2.2
    |(s ^ 2 * deriv W s / tailStiffness 0 (p 1) + W s) -
        tailNonlinearValue tailH_pos.le 0 (p 1) (p 2) (tailSeed p) s| ≤
      (TailStartVerification.tailDefectBudget 1 : ℝ) +
        12 * tailH * (TailStartVerification.tailDefectBudget 0 : ℝ) := by
  have hseed : tailSeed p ∈ closedBall (tailSeed p) 1 := mem_closedBall_self zero_le_one
  apply tailSeed_defect hp (L := 12) (by norm_num) (fun r hr =>
    lt_trans (by norm_num) (tailTube_denominator hp hseed hr)) ?_ hs
  intro r hr
  let Z : State := ![tailArcLog tailH_pos.le 0 (p 1) (p 2) (tailSeed p) r,
    rpsEval (tailPoly p 28).2.1 r, rpsEval (tailPoly p 28).2.2 r]
  have hZ : Z ∈ boxSet stateBox := by
    have h := reconstructed_mem hp hseed hr
    have he : tailSeed p (projIcc 0 tailH tailH_pos.le r) = rpsEval (tailPoly p 28).2.2 r := by
      change rpsEval (tailPoly p 28).2.2 ((projIcc 0 tailH tailH_pos.le r : Icc 0 tailH) : ℝ) = _
      rw [projIcc_of_mem tailH_pos.le hr]
    rw [tailSeed_speed_eq p hr, he] at h
    exact h
  let ℓ := rpsEval (tailPoly p 28).1 r
  have hℓ : ℓ ∈ stateBox 0 := by
    have h := (TailStartVerification.tailPolynomial_tube hp hr).1
    change ℓ ∈ logRange
    norm_num [IntervalRat.mem_def, logRange] at h ⊢
    exact h
  have h := force_change_one hp hr hZ hℓ
  norm_num [forceLip, forceLipRat] at h
  simpa only [stateForce, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Z, ℓ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] using h

end

end ConstantViscosity
