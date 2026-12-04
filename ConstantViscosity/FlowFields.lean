import ConstantViscosity.Constants
import RadialImplosion.Matching
import RadialImplosion.Profile
import RadialImplosionNumeric.JetHeads

open LeanCert.Core Set RadialImplosion RadialImplosion.Numeric

namespace ConstantViscosity

local instance : Add Expr := ⟨Expr.add⟩
local instance : Neg Expr := ⟨Expr.neg⟩
local instance : Sub Expr := ⟨fun x y => .add x (.neg y)⟩
local instance : Mul Expr := ⟨Expr.mul⟩
local instance : Div Expr := ⟨fun x y => .mul x (.inv y)⟩

private theorem eval_add (ρ : ℕ → ℝ) (x y : Expr) :
    Expr.eval ρ (x + y) = Expr.eval ρ x + Expr.eval ρ y := rfl
private theorem eval_mul (ρ : ℕ → ℝ) (x y : Expr) :
    Expr.eval ρ (x * y) = Expr.eval ρ x * Expr.eval ρ y := rfl
private theorem eval_neg (ρ : ℕ → ℝ) (x : Expr) :
    Expr.eval ρ (-x) = -Expr.eval ρ x := rfl
private theorem eval_sub (ρ : ℕ → ℝ) (x y : Expr) :
    Expr.eval ρ (x - y) = Expr.eval ρ x - Expr.eval ρ y :=
  (sub_eq_add_neg (Expr.eval ρ x) (Expr.eval ρ y)).symm
private theorem eval_div (ρ : ℕ → ℝ) (x y : Expr) :
    Expr.eval ρ (x / y) = Expr.eval ρ x / Expr.eval ρ y :=
  (div_eq_mul_inv (Expr.eval ρ x) (Expr.eval ρ y)).symm

abbrev StateBox := Fin 3 → IntervalRat

def boxSet (B : StateBox) : Set RadialImplosion.State := univ.pi fun i => (B i).toSet

inductive ArcKind where
  | center
  | tail
  | alternateCenter
  | alternateTail
  deriving DecidableEq

/-- The center field in the variable order ε, t, Y₀, Y₁, Y₂, log(sₘ). -/
def centerExpr : Fin 3 → Expr :=
  let C := Expr.const
  let x := Expr.var 1
  let q := Expr.var 2 / C 16
  let w := Expr.var 3
  let ℓ := Expr.var 4 / C 4
  let stretch := Expr.exp (C (-4 / 5) * Expr.var 5) - C (1 / 5)
  let ξ := C (1 / 5) + stretch * x
  let X := C (4 / 5) + q
  let H := -(C (3 / 5) + w + C 2 * q) / X
  let inertia := C (1 / 5) * q + X * w
  let momentum := ξ * ξ * Expr.exp ℓ * inertia + Expr.exp (C (5 / 3) * ℓ) * H
  let ratio := stretch / ξ
  ![C 16 * (w - q) * ratio,
    (momentum / (C 2 * Expr.var 0) - C 2 * (w - q)) * ratio,
    C 4 * H * ratio]

def tailExpr : Fin 3 → Expr :=
  let C := Expr.const
  let t := Expr.var 1
  let P := Expr.var 2
  let ψ := Expr.var 3
  let w := C 16 * Expr.var 4
  let s := C (-1) / t
  let d := C 1 + s * ψ / C (4 / 5)
  let F := (ψ - s * w / C (4 / 5)) / d
  let L := C (-1 / 4) * ψ - s * w / C (4 / 5)
  let U := C (3 / 4) + s * F / C (4 / 5)
  let J := C (3 / 4) * L - C 2 * ψ + s * C (3 / 2) * w / C (4 / 5)
  let G := C (-16 / 25) * ((Expr.exp P * (d * w + C (1 / 4) * (ψ * ψ)) +
    Expr.exp (C (5 / 3) * P) * U) / (C 2 * Expr.var 0) + J)
  ![(s * s) * F, (s * s) * w, G / C 16]

def fieldExpr : ArcKind → Fin 3 → Expr
  | .center | .alternateCenter => centerExpr
  | .tail | .alternateTail => tailExpr

noncomputable def field [ProfileNormalization] : ArcKind → ℝ → RadialImplosion.State → RadialImplosion.State
  | .center | .alternateCenter => centerField 0
  | .tail | .alternateTail => tailField 0

noncomputable def realEnv (e t : ℝ) (y : RadialImplosion.State) : ℕ → ℝ
  | 0 => e
  | 1 => t
  | 2 => y 0
  | 3 => y 1
  | 4 => y 2
  | 5 => Real.log matchS
  | _ => 0

theorem fieldExpr_eval [ProfileNormalization] (kind : ArcKind) (t : ℝ)
    (y : RadialImplosion.State) (i : Fin 3) :
    Expr.eval (realEnv epsilon t y) (fieldExpr kind i) = field kind t y i := by
  cases kind <;> fin_cases i <;>
    norm_num [fieldExpr, field, centerExpr, tailExpr, realEnv, eval_add, eval_sub,
      eval_mul, eval_div, eval_neg, Expr.eval_exp, Expr.eval_const, Expr.eval_var,
      centerField, tailField, tailF, a_zero, b_zero, beta_zero, sigma_zero, gamma, pow_two] <;> ring

def matchLogArg : ℚ := (1 - (467 : ℚ) / 5000) / (1 + (467 : ℚ) / 5000)
def matchLogSeries : ℚ := ∑ i ∈ Finset.range 160, matchLogArg ^ (2 * i + 1) / (2 * i + 1)
def matchLogError : ℚ := 2 * matchLogArg ^ 321 / (321 * (1 - matchLogArg ^ 2))

theorem matchLogError_nonneg : 0 ≤ matchLogError := by
  unfold matchLogError
  refine div_nonneg (mul_nonneg (by decide) (pow_nonneg ?_ _)) (mul_nonneg (by decide) ?_)
  · norm_num [matchLogArg]
  · norm_num [matchLogArg]

def matchLogBox : IntervalRat :=
  ⟨-2 * matchLogSeries - matchLogError, -2 * matchLogSeries,
    sub_le_self _ matchLogError_nonneg⟩

theorem matchLog_mem : Real.log RadialImplosion.matchS ∈ matchLogBox := by
  simpa [matchLogBox, matchLogSeries, matchLogError, matchLogArg,
    logTaylor, logArgument, matchS, Rat.cast_sum] using match_log_enclosure

def intervalEnv (e t : IntervalRat) (B : StateBox) : ℕ → IntervalRat
  | 0 => e
  | 1 => t
  | 2 => B 0
  | 3 => B 1
  | 4 => B 2
  | 5 => roundJetInterval matchLogBox
  | _ => IntervalRat.singleton 0

theorem realEnv_mem {e t : ℝ} {E T : IntervalRat} {y : RadialImplosion.State} {B : StateBox}
    (he : e ∈ E) (ht : t ∈ T) (hy : y ∈ boxSet B) :
    ∀ j, realEnv e t y j ∈ intervalEnv E T B j := by
  intro j
  rcases j with _ | _ | _ | _ | _ | _ | j
  · exact he
  · exact ht
  · exact hy 0 (mem_univ _)
  · exact hy 1 (mem_univ _)
  · exact hy 2 (mem_univ _)
  · exact mem_roundJetInterval matchLog_mem
  · simpa [realEnv, intervalEnv] using IntervalRat.mem_singleton 0

theorem jetHead_sound {α : Type*} {ρ : α → ℕ → ℝ} {S : Set α} {I : ℕ → IntervalRat}
    (hI : ∀ u ∈ S, ∀ j, ρ u j ∈ I j) (e : Expr) {K : IntervalRat}
    (hK : expressionJetHead I e = some K) :
    expressionSafe ρ S e ∧ ∀ u ∈ S, Expr.eval (ρ u) e ∈ K := by
  let input : ℕ → TaylorJet := fun j => #[I j]
  have h := expressionJet_head_eq input 0 e
  change (expressionJet input 0 e).map (fun A => readJet A 0) = expressionJetHead I e at h
  rw [hK] at h
  cases hJ : expressionJet input 0 e with
  | none => simp [hJ] at h
  | some J =>
    have h₀ : readJet J 0 = K := by simpa [hJ] using h
    rw [← h₀]
    exact expressionSafe_of_zeroJet hI e hJ

end ConstantViscosity
