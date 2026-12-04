import ConstantViscosity.TailEndpoint
import RadialImplosionNumeric.AffineJetExpressions

open Finset LeanCert.Core Metric RadialImplosion Set
open RadialImplosion.Numeric
open scoped ContDiff

namespace ConstantViscosity

open RealTaylorSeries

private abbrev Aff := AffineBox 3
private abbrev Jet := AffineJet 3
private abbrev TailJets := Jet × Jet × Jet

private def pRef : Fin 3 → ℚ :=
  ![0.5387308100335, 4.134811022358, -3.403912974102]

private def parameterIntervalAt (j : Fin 3) : IntervalRat :=
  ⟨pRef j - 1 / 100000000, pRef j + 1 / 100000000, by linarith⟩

private def boxConstant (x : ℚ) : Aff := .constant (IntervalRat.singleton x)

private def parameterAffine (j : Fin 3) : Aff :=
  .variableBox (IntervalRat.singleton (pRef j)) (parameterIntervalAt j) j

private theorem pRef_eq (j : Fin 3) : (pRef j : ℝ) = referenceParameter j := by
  fin_cases j <;> norm_num [pRef, referenceParameter]

private theorem parameterAffine_sound {δ : Parameter} (hδ : ‖δ‖ ≤ matchingRadius)
    (j : Fin 3) :
    (parameterAffine j).Encloses (referenceParameter j) ((referenceParameter + δ) j) δ := by
  rw [← pRef_eq, Pi.add_apply, ← pRef_eq]
  refine AffineBox.encloses_variable j (IntervalRat.mem_singleton _) ?_
  have h := (norm_le_pi_norm δ j).trans hδ
  rw [Real.norm_eq_abs, abs_le] at h
  simp only [parameterIntervalAt, IntervalRat.mem_def, Rat.cast_sub, Rat.cast_add]
  norm_num [matchingRadius] at h ⊢
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private def viscosityAffine : Aff :=
  (AffineJet.scale 2 (parameterAffine 0)).mul ((parameterAffine 1).neg.exp)

private def pressureAffine : Aff := (AffineJet.scale (2 / 3) (parameterAffine 1)).exp

private noncomputable def viscosityParameter (p : Parameter) : ℝ := 2 * p 0 * Real.exp (-p 1)
private noncomputable def pressureParameter (p : Parameter) : ℝ := Real.exp ((2 / 3 : ℝ) * p 1)

private theorem viscosityAffine_sound {δ : Parameter} (hδ : ‖δ‖ ≤ matchingRadius) :
    viscosityAffine.Encloses (viscosityParameter referenceParameter)
      (viscosityParameter (referenceParameter + δ)) δ := by
  exact AffineBox.encloses_mul (AffineJet.encloses_scale (c := 2) (parameterAffine_sound hδ 0))
    (AffineBox.encloses_exp (AffineBox.encloses_neg (parameterAffine_sound hδ 1)))

private theorem pressureAffine_sound {δ : Parameter} (hδ : ‖δ‖ ≤ matchingRadius) :
    pressureAffine.Encloses (pressureParameter referenceParameter)
      (pressureParameter (referenceParameter + δ)) δ := by
  apply AffineBox.encloses_exp
  have h := AffineJet.encloses_scale (c := 2 / 3) (parameterAffine_sound hδ 1)
  norm_num [pressureParameter] at h ⊢
  exact h

private def constantJet (n : ℕ) (A : Aff) : Jet :=
  AffineJet.tabulate n fun j => if j = 0 then A else boxConstant 0

private def timeJet (n : ℕ) : Jet :=
  AffineJet.tabulate n fun j => boxConstant (if j = 1 then 1 else 0)

private def rhsInput (J : TailJets) (n : ℕ) : ℕ → Jet
  | 0 => timeJet n
  | 1 => J.1
  | 2 => J.2.1
  | 3 => J.2.2
  | 4 => constantJet n viscosityAffine
  | 5 => constantJet n pressureAffine
  | _ + 6 => constantJet n (boxConstant 0)

private noncomputable def rhsEnv (p : Parameter) (n : ℕ) (s : ℝ) : ℕ → ℝ
  | 0 => s
  | 1 => rpsEval (tailStage p n).1 s
  | 2 => rpsEval (tailStage p n).2.1 s
  | 3 => rpsEval ((tailStage p n).2.2 ++ [0]) s
  | 4 => viscosityParameter p
  | 5 => pressureParameter p
  | _ + 6 => 0

local instance : Add Expr := ⟨Expr.add⟩
local instance : Sub Expr := ⟨fun x y => .add x (.neg y)⟩
local instance : Mul Expr := ⟨Expr.mul⟩

private def rhsDen : Expr :=
  Expr.const 1 + Expr.const (5 / 4) * (Expr.var 0 * Expr.var 2)

private def rhsF : Expr :=
  (Expr.var 2 - Expr.const (5 / 4) * (Expr.var 0 * Expr.var 3)) * .inv rhsDen

private def rhsH : Expr :=
  let C := Expr.const
  let s := Expr.var 0
  let ℓ := Expr.var 1
  let ψ := Expr.var 2
  let w := Expr.var 3
  let U := C (3 / 4) + C (5 / 4) * (s * rhsF)
  let J := C (-35 / 16) * ψ + C (15 / 16) * (s * w)
  let m := Expr.exp ℓ
  let e := Expr.exp (C (5 / 3) * ℓ) * Expr.var 5
  (C 1 - m * rhsDen) * w - C (1 / 4) * (m * (ψ * ψ)) - e * U - Expr.var 4 * J

private def stageEncloses (J : TailJets) (p : Parameter) (n : ℕ) (δ : Parameter) : Prop :=
  J.1.size = n + 1 ∧ J.2.1.size = n + 1 ∧ J.2.2.size = n ∧
    (∀ i ≤ n, (AffineJet.read J.1 i).Encloses
      ((tailStage referenceParameter n).1.getD i 0) ((tailStage p n).1.getD i 0) δ) ∧
    (∀ i ≤ n, (AffineJet.read J.2.1 i).Encloses
      ((tailStage referenceParameter n).2.1.getD i 0) ((tailStage p n).2.1.getD i 0) δ) ∧
    (∀ i < n, (AffineJet.read J.2.2 i).Encloses
      ((tailStage referenceParameter n).2.2.getD i 0) ((tailStage p n).2.2.getD i 0) δ)

attribute [local irreducible] tailStage tailPoly

private theorem zero_mem : (0 : ℝ) ∈ IntervalRat.singleton 0 := by
  norm_num [IntervalRat.mem_def, IntervalRat.singleton]

private theorem affineConstant_coeff {A : Aff} {x y : ℝ} {δ : Parameter} (h : A.Encloses x y δ)
    {j n : ℕ} (hj : j ≤ n) :
    (AffineJet.read (constantJet n A) j).Encloses
      (coefficient (fun _ => x) j) (coefficient (fun _ => y) j) δ := by
  rw [constantJet, AffineJet.read_tabulate _ hj]
  apply AffineBox.encloses_round
  cases j with
  | zero => simpa only [timeCoefficient_zero, ite_true] using h
  | succ j => simpa only [Nat.succ_ne_zero, ↓reduceIte, timeCoefficient_const_succ, boxConstant] using
      (AffineBox.encloses_constant (δ := δ) zero_mem)

private theorem rhsEnv_smooth (p : Parameter) (n v : ℕ) :
    ContDiff ℝ ∞ (fun s => rhsEnv p n s v) := by
  rcases v with _ | _ | _ | _ | _ | _ | v
  · exact contDiff_id
  · exact eval_smooth _
  · exact eval_smooth _
  · exact eval_smooth _
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

private theorem rhsInput_sound {J : TailJets} {δ : Parameter} {n : ℕ}
    (hδ : ‖δ‖ ≤ matchingRadius) (hJ : stageEncloses J (referenceParameter + δ) n δ)
    (v j : ℕ) (hj : j ≤ n) :
    (AffineJet.read (rhsInput J n v) j).Encloses
      (coefficient (fun s => rhsEnv referenceParameter n s v) j)
      (coefficient (fun s => rhsEnv (referenceParameter + δ) n s v) j) δ := by
  let p := referenceParameter + δ
  obtain ⟨_, _, hW, hℓ, hψ, hw⟩ := hJ
  rcases v with _ | _ | _ | _ | _ | _ | v
  · change (AffineJet.read (timeJet n) j).Encloses (coefficient id j) (coefficient id j) δ
    rw [timeJet, AffineJet.read_tabulate _ hj, coefficient_id]
    apply AffineBox.encloses_round
    split_ifs
    · exact AffineBox.encloses_constant (by norm_num [IntervalRat.mem_def, IntervalRat.singleton])
    · exact AffineBox.encloses_constant zero_mem
  · change (AffineJet.read J.1 j).Encloses (coefficient (rpsEval _) j) (coefficient (rpsEval _) j) δ
    simpa only [coefficient_eval] using hℓ j hj
  · change (AffineJet.read J.2.1 j).Encloses (coefficient (rpsEval _) j) (coefficient (rpsEval _) j) δ
    simpa only [coefficient_eval] using hψ j hj
  · change (AffineJet.read J.2.2 j).Encloses
      (coefficient (rpsEval ((tailStage referenceParameter n).2.2 ++ [0])) j)
      (coefficient (rpsEval ((tailStage p n).2.2 ++ [0])) j) δ
    rw [coefficient_eval, coefficient_eval]
    rcases lt_or_eq_of_le hj with h | he
    · rw [getD_append_left (by rw [(tailStage_length referenceParameter n).2.2]; exact h),
        getD_append_left (by rw [(tailStage_length p n).2.2]; exact h)]
      exact hw j h
    · subst j
      have hget (x : Parameter) : ((tailStage x n).2.2 ++ [0]).getD n 0 = 0 := by
        have h := getD_append_last (tailStage x n).2.2 0
        simpa only [(tailStage_length x n).2.2] using h
      rw [hget, hget]
      simpa only [AffineJet.read, Array.getElem?_eq_none (by omega : J.2.2.size ≤ n), Option.getD_none] using
        (AffineBox.encloses_constant (δ := δ) zero_mem)
  · exact affineConstant_coeff (viscosityAffine_sound hδ) hj
  · exact affineConstant_coeff (pressureAffine_sound hδ) hj
  · exact affineConstant_coeff (AffineBox.encloses_constant zero_mem) hj

private theorem eval_add (ρ : ℕ → ℝ) (x y : Expr) :
    Expr.eval ρ (x + y) = Expr.eval ρ x + Expr.eval ρ y := rfl

private theorem eval_sub (ρ : ℕ → ℝ) (x y : Expr) :
    Expr.eval ρ (x - y) = Expr.eval ρ x - Expr.eval ρ y :=
  (sub_eq_add_neg _ _).symm

private theorem eval_mul (ρ : ℕ → ℝ) (x y : Expr) :
    Expr.eval ρ (x * y) = Expr.eval ρ x * Expr.eval ρ y := rfl

private theorem eval_rhsF (p : Parameter) (n : ℕ) (s : ℝ) :
    Expr.eval (rhsEnv p n s) rhsF = tailF 0 s (rhsEnv p n s 2) (rhsEnv p n s 3) := by
  norm_num [rhsF, rhsDen, tailF, b_zero, beta_zero, sigma_zero, eval_add, eval_sub, eval_mul,
    Expr.eval_add, Expr.eval_mul, Expr.eval_inv, Expr.eval_neg, Expr.eval_const, Expr.eval_var, rhsEnv,
    div_eq_mul_inv]
  ring

private theorem eval_rhsH (p : Parameter) (hp : p ∈ tailBox) (n : ℕ) (s : ℝ) :
    letI : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
    Expr.eval (rhsEnv p n s) rhsH =
      tailRelativeForce 0 (p 1) s (rhsEnv p n s 1) (rhsEnv p n s 2) (rhsEnv p n s 3) := by
  norm_num [rhsH, rhsF, rhsDen, tailRelativeForce, tailViscousScale, epsilon,
    viscosityParameter, pressureParameter, tailF, b_zero, beta_zero, sigma_zero, gamma,
    eval_add, eval_sub, eval_mul, pow_two,
    Expr.eval_add, Expr.eval_mul, Expr.eval_inv, Expr.eval_neg, Expr.eval_const, Expr.eval_var,
    Expr.eval_exp, rhsEnv, div_eq_mul_inv]
  ring

private noncomputable def denValue (p : Parameter) (n : ℕ) (s : ℝ) : ℝ :=
  1 + (5 / 4) * (s * rpsEval (tailStage p n).2.1 s)

private theorem denValue_smooth (p : Parameter) (n : ℕ) :
    ContDiff ℝ ∞ (denValue p n) := by
  have h := eval_smooth (tailStage p n).2.1
  unfold denValue
  fun_prop

private theorem eval_rhsDen (p : Parameter) (n : ℕ) (s : ℝ) :
    Expr.eval (rhsEnv p n s) rhsDen = denValue p n s := by
  norm_num [rhsDen, denValue, rhsEnv, eval_add, eval_mul,
    Expr.eval_add, Expr.eval_mul, Expr.eval_const, Expr.eval_var]

private theorem rhsF_safe {p : Parameter} {n : ℕ} {S : Set ℝ}
    (hd : ∀ s ∈ S, denValue p n s ≠ 0) : expressionSafe (rhsEnv p n) S rhsF := by
  change (True ∧ (True ∧ (True ∧ True))) ∧
    ((True ∧ (True ∧ (True ∧ True))) ∧ ∀ s ∈ S, Expr.eval (rhsEnv p n s) rhsDen ≠ 0)
  simp only [true_and, eval_rhsDen]
  exact hd

private theorem rhsH_safe {p : Parameter} {n : ℕ} {S : Set ℝ}
    (hd : ∀ s ∈ S, denValue p n s ≠ 0) : expressionSafe (rhsEnv p n) S rhsH := by
  have hF := rhsF_safe hd
  have hD : expressionSafe (rhsEnv p n) S rhsDen := by
    simp [rhsDen, HAdd.hAdd, HMul.hMul, Add.add, Mul.mul, expressionSafe]
  simp [rhsH, HAdd.hAdd, HSub.hSub, HMul.hMul, Add.add, Sub.sub, Mul.mul,
    expressionSafe, hF, hD]

private def rhsJets (J : TailJets) (n : ℕ) : Option (Jet × Jet) := do
  let F ← expressionAffineJet (rhsInput J n) n rhsF
  let H ← expressionAffineJet (rhsInput J n) n rhsH
  return (F, H)

private theorem coefficient_on_open {S : Set ℝ} (hS : IsOpen S) (h0 : (0 : ℝ) ∈ S)
    (f : ℝ → ℝ) (j : ℕ) :
    timeCoefficient S 0 f j = coefficient f j := by
  simp only [coefficient, timeCoefficient, iteratedDerivWithin_of_isOpen hS h0, iteratedDerivWithin_univ]

private theorem rhsJets_sound {δ : Parameter} (hδ : ‖δ‖ ≤ matchingRadius)
    {J : TailJets} {n : ℕ} (hJ : stageEncloses J (referenceParameter + δ) n δ)
    {F H : Jet} (h : rhsJets J n = some (F, H)) :
    let p := referenceParameter + δ
    (AffineJet.read F n).Encloses
      ((tailStageRhs referenceParameter n).1.getD n 0) ((tailStageRhs p n).1.getD n 0) δ ∧
    (AffineJet.read H n).Encloses
      ((tailStageRhs referenceParameter n).2.getD n 0) ((tailStageRhs p n).2.getD n 0) δ := by
  let p := referenceParameter + δ
  have hp : p ∈ tailBox := by
    simpa only [tailBox, mem_closedBall, dist_eq_norm, p, add_sub_cancel_left] using hδ
  have he := tailStage_rhs_coefficients p hp n
  have he₀ := tailStage_rhs_coefficients referenceParameter referenceParameter_mem_tailBox n
  let S := {s : ℝ | denValue referenceParameter n s ≠ 0 ∧ denValue p n s ≠ 0}
  have hS : IsOpen S :=
    ((denValue_smooth referenceParameter n).continuous.isOpen_preimage _ isOpen_ne).inter
      ((denValue_smooth p n).continuous.isOpen_preimage _ isOpen_ne)
  have h0 : (0 : ℝ) ∈ S := by simp [S, denValue]
  have hden₀ : ∀ s ∈ S, denValue referenceParameter n s ≠ 0 := fun _ hs => hs.1
  have hden : ∀ s ∈ S, denValue p n s ≠ 0 := fun _ hs => hs.2
  have hi (v j : ℕ) (hj : j ≤ n) : (AffineJet.read (rhsInput J n v) j).Encloses
      (timeCoefficient S 0 (fun s => rhsEnv referenceParameter n s v) j)
      (timeCoefficient S 0 (fun s => rhsEnv p n s v) j) δ := by
    rw [coefficient_on_open hS h0, coefficient_on_open hS h0]
    exact rhsInput_sound hδ hJ v j hj
  unfold rhsJets at h
  obtain ⟨A, hA, h₂⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨B, hB, hEq⟩ := Option.bind_eq_some_iff.mp h₂
  have hh : (A, B) = (F, H) := Option.some.inj hEq
  have h₀ : A = F := congrArg Prod.fst hh
  have h₁ : B = H := congrArg Prod.snd hh
  subst F
  subst H
  have hb (e : Expr) {K : Jet} (hc : expressionAffineJet (rhsInput J n) n e = some K)
      (hs₀ : expressionSafe (rhsEnv referenceParameter n) S e)
      (hs₁ : expressionSafe (rhsEnv p n) S e) :
      (AffineJet.read K n).Encloses (coefficient (fun s => Expr.eval (rhsEnv referenceParameter n s) e) n)
        (coefficient (fun s => Expr.eval (rhsEnv p n s) e) n) δ := by
    have ht := expressionAffineJet_sound hS.uniqueDiffOn h0
      (fun v => (rhsEnv_smooth _ _ v).contDiffOn) (fun v => (rhsEnv_smooth _ _ v).contDiffOn)
      hi e hs₀ hs₁ hc n le_rfl
    simpa only [coefficient_on_open hS h0] using ht
  constructor
  · have hf := hb rhsF hA (rhsF_safe hden₀) (rhsF_safe hden)
    simp only [eval_rhsF, rhsEnv] at hf
    exact he₀.1.symm ▸ he.1.symm ▸ hf
  · have hh' := hb rhsH hB (rhsH_safe hden₀) (rhsH_safe hden)
    simp only [eval_rhsH referenceParameter referenceParameter_mem_tailBox, eval_rhsH p hp, rhsEnv] at hh'
    exact he₀.2.symm ▸ he.2.symm ▸ hh'

private def correction (W : Jet) (n : ℕ) : Aff :=
  if n = 0 then boxConstant 0 else
    AffineJet.scale (((n - 1 : ℕ) : ℚ) * (25 / 16))
      ((AffineJet.read W (n - 1)).mul viscosityAffine)

private theorem correction_sound {δ : Parameter} (hδ : ‖δ‖ ≤ matchingRadius)
    {J : TailJets} {n : ℕ} (hJ : stageEncloses J (referenceParameter + δ) n δ) :
    let cmp (p : Parameter) := if n = 0 then 0 else
      ((n - 1 : ℕ) : ℝ) * (tailStage p n).2.2.getD (n - 1) 0 / polynomialStiffness p
    (correction J.2.2 n).Encloses (cmp referenceParameter) (cmp (referenceParameter + δ)) δ := by
  dsimp only
  by_cases hn : n = 0
  · simp only [correction, hn, ↓reduceIte]
    exact AffineBox.encloses_constant zero_mem
  · have h := hJ.2.2.2.2.2 (n - 1) (by omega)
    have hb (p : Parameter) (x : ℝ) : ((n - 1 : ℕ) : ℝ) * x / polynomialStiffness p =
        ((n - 1 : ℕ) : ℝ) * (25 / 16) * (x * viscosityParameter p) := by
      unfold polynomialStiffness viscosityParameter
      rw [div_eq_mul_inv, inv_div]
      norm_num
      ring
    simp only [correction, hn, ↓reduceIte, hb]
    have h := AffineJet.encloses_scale (c := (((n - 1 : ℕ) : ℚ) * (25 / 16)))
      (AffineBox.encloses_mul h (viscosityAffine_sound hδ))
    push_cast at h
    exact h

private def tailAffineStage : ℕ → Option TailJets
  | 0 => some (#[boxConstant 0], #[parameterAffine 2], #[])
  | n + 1 => do
    let A ← tailAffineStage n
    let (F, H) ← rhsJets A n
    let a := (AffineJet.read H n).add (correction A.2.2 n).neg
    let nextℓ := AffineJet.scale (1 / ((n + 1 : ℕ) : ℚ)) (AffineJet.read F n)
    let nextψ := AffineJet.scale (1 / ((n + 1 : ℕ) : ℚ)) a
    return (A.1.push nextℓ.round, A.2.1.push nextψ.round, A.2.2.push a.round)

private theorem stageRead_push {A : Jet} {n j : ℕ} (hs : A.size = n) (hj : j ≤ n) (a : Aff) :
    AffineJet.read (A.push a) j = if j < n then AffineJet.read A j else a := by
  rcases lt_or_eq_of_le hj with hj | rfl
  · simp [AffineJet.read, Array.getElem?_push, hs, hj, hj.ne]
  · simp [AffineJet.read, ← hs]

private theorem stageGetD_prefix {a b : List ℝ} (h : a <+: b) {j : ℕ} (hj : j < a.length) :
    b.getD j 0 = a.getD j 0 := by
  obtain ⟨c, rfl⟩ := h
  exact getD_append_left hj

private theorem tailPolynomial_base (p : Parameter) :
    tailStage p 0 = ([0], [p 2], []) := by
  unfold tailStage
  rfl

private theorem tailAffineStage_sound {δ : Parameter} (hδ : ‖δ‖ ≤ matchingRadius)
    (n : ℕ) {J : TailJets} (hJ : tailAffineStage n = some J) :
    stageEncloses J (referenceParameter + δ) n δ := by
  let p := referenceParameter + δ
  induction n generalizing J with
  | zero =>
    simp only [tailAffineStage, Option.some.injEq] at hJ
    subst J
    refine ⟨rfl, rfl, rfl, ?_, ?_, by omega⟩
    · intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      simp only [tailPolynomial_base]
      exact AffineBox.encloses_constant zero_mem
    · intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      simp only [tailPolynomial_base]
      exact parameterAffine_sound hδ 2
  | succ n ih =>
    simp only [tailAffineStage] at hJ
    obtain ⟨A, hA, htmp⟩ := Option.bind_eq_some_iff.mp hJ
    obtain ⟨⟨F, H⟩, hFH, htmp'⟩ := Option.bind_eq_some_iff.mp htmp
    have hA' := ih hA
    have hR := rhsJets_sound hδ hA' hFH
    let a := (AffineJet.read H n).add (correction A.2.2 n).neg
    let b := AffineJet.scale (1 / ((n + 1 : ℕ) : ℚ)) (AffineJet.read F n)
    let c := AffineJet.scale (1 / ((n + 1 : ℕ) : ℚ)) a
    have heq : J = (A.1.push b.round, A.2.1.push c.round, A.2.2.push a.round) := (Option.some.inj htmp').symm
    subst J
    have hab := AffineBox.encloses_add hR.2 (AffineBox.encloses_neg (correction_sound hδ hA'))
    obtain ⟨hℓ₀, hψ₀, hw₀⟩ := tailStage_update referenceParameter n
    obtain ⟨hℓ, hψ, hw⟩ := tailStage_update p n
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hA'
    have hpre₀ := tailStage_prefix referenceParameter (Nat.le_succ n)
    have hpre := tailStage_prefix p (Nat.le_succ n)
    have hlen₀ := tailStage_length referenceParameter n
    have hlen := tailStage_length p n
    refine ⟨by simp [h₁], by simp [h₂], by simp [h₃], ?_, ?_, ?_⟩
    · intro j hj
      rw [stageRead_push h₁ hj]
      rcases lt_or_eq_of_le hj with h | rfl
      · rw [ite_eq_left h, stageGetD_prefix hpre₀.1 (by omega), stageGetD_prefix hpre.1 (by omega)]
        exact h₄ j (by omega)
      · rw [ite_eq_right (by omega), hℓ₀, hℓ]
        apply AffineBox.encloses_round
        have h := AffineJet.encloses_scale (c := 1 / ((n + 1 : ℕ) : ℚ)) hR.1
        simpa [b, div_eq_mul_inv, mul_comm, Nat.cast_succ] using h
    · intro j hj
      rw [stageRead_push h₂ hj]
      rcases lt_or_eq_of_le hj with h | rfl
      · rw [ite_eq_left h, stageGetD_prefix hpre₀.2.1 (by omega), stageGetD_prefix hpre.2.1 (by omega)]
        exact h₅ j (by omega)
      · rw [ite_eq_right (by omega), hψ₀, hψ]
        apply AffineBox.encloses_round
        have h := AffineJet.encloses_scale (c := 1 / ((n + 1 : ℕ) : ℚ)) hab
        simpa [c, a, sub_eq_add_neg, div_eq_mul_inv, mul_comm, Nat.cast_succ] using h
    · intro j hj
      have hj' : j ≤ n := by omega
      rw [stageRead_push h₃ hj']
      rcases lt_or_eq_of_le hj' with h | he
      · rw [ite_eq_left h, stageGetD_prefix hpre₀.2.2 (by omega), stageGetD_prefix hpre.2.2 (by omega)]
        exact h₆ j h
      · subst j
        rw [ite_eq_right (by omega), hw₀, hw]
        exact AffineBox.encloses_round hab

private def evalJetAtTailH (A : Jet) (n : ℕ) : Aff :=
  AffineJet.sum (fun j => AffineJet.scale ((1 / 50 : ℚ) ^ j) (AffineJet.read A j)) n

private theorem evalJetAtTailH_sound {A : Jet} {x y : List ℝ} {n : ℕ} {δ : Parameter}
    (hx : x.length = n) (hy : y.length = n)
    (h : ∀ j < n, (AffineJet.read A j).Encloses (x.getD j 0) (y.getD j 0) δ) :
    (evalJetAtTailH A n).Encloses (rpsEval x tailH) (rpsEval y tailH) δ := by
  have hpow (j : ℕ) : (((1 / 50 : ℚ) ^ j : ℚ) : ℝ) = tailH ^ j := by
    push_cast
    rfl
  have hh (j : ℕ) (hj : j < n) :
      (AffineJet.scale ((1 / 50 : ℚ) ^ j) (AffineJet.read A j)).Encloses
        (x.getD j 0 * tailH ^ j) (y.getD j 0 * tailH ^ j) δ := by
    simpa only [hpow, mul_comm] using AffineJet.encloses_scale (c := (1 / 50 : ℚ) ^ j) (h j hj)
  simpa only [evalJetAtTailH, rpsEval, hx, hy] using
    AffineJet.encloses_sum _ _ _ n (fun j hj => hh j hj)

private def affineTailEndpoint : Option (Fin 3 → Aff) := do
  let (ℓ, ψ, w) ← tailAffineStage 29
  return ![(parameterAffine 1).add (evalJetAtTailH ℓ 30), evalJetAtTailH ψ 30,
    AffineJet.scale (1 / 16) (evalJetAtTailH w 29)]

attribute [local irreducible] evalJetAtTailH

private theorem affineTailEndpoint_sound {δ : Parameter} (hδ : ‖δ‖ ≤ matchingRadius)
    {A : Fin 3 → Aff} (hA : affineTailEndpoint = some A) (j : Fin 3) :
    (A j).Encloses (TailStartVerification.polynomialTailStart referenceParameter j)
      (TailStartVerification.polynomialTailStart (referenceParameter + δ) j) δ := by
  let p := referenceParameter + δ
  let q := referenceParameter
  obtain ⟨⟨ℓ, ψ, w⟩, hJ, h⟩ := Option.bind_eq_some_iff.mp hA
  have hEq : A = ![(parameterAffine 1).add (evalJetAtTailH ℓ 30), evalJetAtTailH ψ 30,
      AffineJet.scale (1 / 16) (evalJetAtTailH w 29)] := (Option.some.inj h).symm
  rw [hEq]
  obtain ⟨_, _, _, hℓ, hψ, hw⟩ := tailAffineStage_sound hδ 29 hJ
  have hlen₀ := tailStage_length q 29
  have hlen := tailStage_length p 29
  have hl := evalJetAtTailH_sound hlen₀.1 hlen.1 (fun j hj => hℓ j (by omega))
  have hs := evalJetAtTailH_sound hlen₀.2.1 hlen.2.1 (fun j hj => hψ j (by omega))
  have hh := evalJetAtTailH_sound hlen₀.2.2 hlen.2.2 hw
  simp only [TailStartVerification.polynomialTailStart, tailPoly_eq_stage]
  fin_cases j
  · exact AffineBox.encloses_add (parameterAffine_sound hδ 1) hl
  · change (evalJetAtTailH ψ 30).Encloses (rpsEval (tailStage q 29).2.1 tailH)
      (rpsEval (tailStage p 29).2.1 tailH) δ
    exact hs
  · have h := AffineJet.encloses_scale (c := 1 / 16) hh
    change (AffineJet.scale (1 / 16) (evalJetAtTailH w 29)).Encloses _ _ δ
    norm_num [div_eq_mul_inv, mul_comm] at h ⊢
    exact h

def tailEndpointError : Fin 3 → ℚ := ![41 / 10 ^ 22, 286 / 10 ^ 22, 9 / 10 ^ 20]

private def checkAffineTailStart : Bool :=
  affineTailEndpoint.any fun A => (List.finRange 3).all fun j => decide
    ((A j).defectBound ((ArcKind.tail.reference 0).node j) (tailTransport.start j) (1 / 100000000) +
      tailEndpointError j ≤ tailTransport.startError j)

set_option maxHeartbeats 0 in
private theorem affineTailStart_checked : checkAffineTailStart = true := by
  decide +native

theorem exactTailInput_polynomial_error {p : Parameter} (hp : p ∈ tailBox)
    {w : C(Icc (0 : ℝ) tailH, ℝ)} (hw : w ∈ closedBall (tailSeed p) 1)
    (hd : dist w (tailSeed p) < 1.43e-18) (j : Fin 3) :
    |exactTailInput p w j - TailStartVerification.polynomialTailStart p j| ≤ (tailEndpointError j : ℝ) := by
  obtain ⟨h0, h1, h2⟩ := exactTailInput_error hp hw
  fin_cases j
  · have hpos : 0 ≤ tailH ^ (2 : ℕ) *
        ((3 - beta 0) / (2 * (0.9069 : ℝ) ^ 2) + 1 / (b 0 * 0.9069)) := by
      norm_num [tailH, beta_zero, b_zero]
    refine h0.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hd.le hpos) _).trans ?_)
    norm_num [tailEndpointError, TailStartVerification.tailDefectBudget, tailH, beta_zero, b_zero]
  · exact h1.trans ((mul_le_mul_of_nonneg_left hd.le tailH_pos.le).trans (by
      norm_num [tailEndpointError, tailH]))
  · exact h2.trans ((div_le_div_of_nonneg_right hd.le (by norm_num)).trans (by
      norm_num [tailEndpointError]))

/-- The exact endpoint lies in the affine defect budget of the first row
of the tail matching mesh. -/
theorem tail_start_defect {δ : Parameter} (hδ : ‖δ‖ ≤ matchingRadius)
    {w : C(Icc (0 : ℝ) tailH, ℝ)} (hw : w ∈ closedBall (tailSeed (referenceParameter + δ)) 1)
    (hd : dist w (tailSeed (referenceParameter + δ)) < 1.43e-18) (j : Fin 3) :
    |exactTailInput (referenceParameter + δ) w j - realVector (ArcKind.tail.reference 0).node j -
        (realMatrix tailTransport.start).mulVec δ j| ≤ (tailTransport.startError j : ℝ) := by
  let p := referenceParameter + δ
  have hp : p ∈ tailBox := by
    simpa only [tailBox, mem_closedBall, dist_eq_norm, p, add_sub_cancel_left] using hδ
  have h := affineTailStart_checked
  unfold checkAffineTailStart at h
  cases hA : affineTailEndpoint with
  | none => simp [hA] at h
  | some A =>
    simp only [hA, Option.any_some] at h
    have hbudget := of_decide_eq_true (List.all_eq_true.mp h j (List.mem_finRange j))
    have hsmall (i : Fin 3) : |δ i| ≤ ((1 / 100000000 : ℚ) : ℝ) := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm δ i).trans (hδ.trans_eq (by norm_num [matchingRadius]))
    have hdefect := AffineBox.defectBound_sound (affineTailEndpoint_sound hδ hA j)
      ((ArcKind.tail.reference 0).node j) (tailTransport.start j) (by norm_num) hsmall
    have he := exactTailInput_polynomial_error hp hw hd j
    let c := TailStartVerification.polynomialTailStart p j
    have hsplit : exactTailInput p w j - realVector (ArcKind.tail.reference 0).node j -
        (realMatrix tailTransport.start).mulVec δ j =
        (exactTailInput p w j - c) + (c - realVector (ArcKind.tail.reference 0).node j -
          (realMatrix tailTransport.start).mulVec δ j) := by ring
    rw [hsplit]
    have hm : |c - realVector (ArcKind.tail.reference 0).node j -
        (realMatrix tailTransport.start).mulVec δ j| ≤
        ((A j).defectBound ((ArcKind.tail.reference 0).node j)
          (tailTransport.start j) (1 / 100000000) : ℚ) := by
      simpa only [Matrix.mulVec, dotProduct, realVector, realMatrix, ← sub_sub] using hdefect
    have hbudget' : tailEndpointError j +
        (A j).defectBound ((ArcKind.tail.reference 0).node j) (tailTransport.start j) (1 / 100000000) ≤
        tailTransport.startError j := by simpa only [add_comm] using hbudget
    calc
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add he hm)
      _ ≤ _ := by exact_mod_cast hbudget'

end ConstantViscosity
