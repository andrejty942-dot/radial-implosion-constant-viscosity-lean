module

public import RadialImplosion.Statement
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

open Finset

namespace RadialImplosion

noncomputable section

theorem radius_sq (x : Point) : radius x ^ 2 = ∑ i, (x i) ^ 2 := by
  exact Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg (x i))

theorem coordinate_along_axis (x : Point) (i j : Fin 3) :
    HasDerivAt (fun h : ℝ => (x + h • axis j) i) (axis j i) 0 := by
  change HasDerivAt (fun h : ℝ => x i + h * axis j i) (axis j i) 0
  simpa only [id_eq, one_mul] using
    (((hasDerivAt_id (0 : ℝ)).mul_const (axis j i)).const_add (x i))

theorem radius_along_axis {x : Point} (hx : 0 < radius x) (j : Fin 3) :
    HasDerivAt (fun h : ℝ => radius (x + h • axis j)) (x j / radius x) 0 := by
  have hs : HasDerivAt (fun h : ℝ => ∑ i : Fin 3, ((x + h • axis j) i) ^ 2)
      (∑ i : Fin 3, (2 * (x i)) * axis j i) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    change HasDerivAt ((fun h : ℝ => (x + h • axis j) i) ^ 2)
      (2 * x i * axis j i) 0
    simpa only [zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (coordinate_along_axis x i j).pow 2
  have hsum : (∑ i : Fin 3, (2 * (x i)) * axis j i) = 2 * x j := by
    simp [axis, mul_ite]
  rw [hsum] at hs
  have hs0 : (∑ i : Fin 3, ((x + (0 : ℝ) • axis j) i) ^ 2) ≠ 0 := by
    simpa only [zero_smul, add_zero, ← radius_sq] using pow_ne_zero 2 hx.ne'
  apply (hs.sqrt hs0).congr_deriv
  simp only [zero_smul, add_zero]
  change (2 * x j) / (2 * radius x) = x j / radius x
  field_simp

/-- Divergence of the radial vector field `x ↦ k(|x|) x`
away from the origin. The sum is the Cartesian divergence used in Theorem 1. -/
theorem divergence_radial {x : Point} {k : ℝ → ℝ} (hx : 0 < radius x)
    (hk : DifferentiableAt ℝ k (radius x)) (t : ℝ) :
    (∑ j, spaceDeriv j (fun z => k (radius z.2) * z.2 j) (t, x)) =
      radius x * deriv k (radius x) + 3 * k (radius x) := by
  have hc (j : Fin 3) :
      spaceDeriv j (fun z => k (radius z.2) * z.2 j) (t, x) =
        (deriv k (radius x) / radius x) * (x j) ^ 2 + k (radius x) := by
    have hk' : HasDerivAt k (deriv k (radius x)) (radius (x + (0 : ℝ) • axis j)) := by
      simpa only [zero_smul, add_zero] using hk.hasDerivAt
    have h := (hk'.comp 0 (radius_along_axis hx j)).mul
      (coordinate_along_axis x j j)
    change deriv (fun h : ℝ => k (radius (x + h • axis j)) * (x + h • axis j) j) 0 = _
    calc
      _ = _ := h.deriv
      _ = _ := by
        simp only [Function.comp_apply, zero_smul, add_zero, axis, ite_true]
        ring
  simp only [hc, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, ← radius_sq]
  field_simp

/-- The Cartesian flux divergence is the scalar weighted radial
derivative from §4, divided by the area factor without `4π`. -/
theorem divergence_weighted_radial {x : Point} {m : ℝ → ℝ} (hx : 0 < radius x)
    (hm : DifferentiableAt ℝ m (radius x)) (t : ℝ) :
    (∑ j, spaceDeriv j (fun z => (m (radius z.2) / radius z.2) * z.2 j) (t, x)) =
      deriv (fun r => r ^ 2 * m r) (radius x) / radius x ^ 2 := by
  have hd : HasDerivAt (fun r => m r / r)
      ((deriv m (radius x) * radius x - m (radius x)) / radius x ^ 2) (radius x) := by
    change HasDerivAt (m / id) _ _
    simpa only [id_eq, mul_one] using hm.hasDerivAt.div (hasDerivAt_id (radius x)) hx.ne'
  have hprod := (hasDerivAt_pow 2 (radius x)).mul hm.hasDerivAt
  have hprod' : deriv (fun r : ℝ => r ^ 2 * m r) (radius x) =
      2 * radius x * m (radius x) + radius x ^ 2 * deriv m (radius x) := by
    change deriv ((fun r : ℝ => r ^ 2) * m) (radius x) = _
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hprod.deriv
  rw [divergence_radial hx hd.differentiableAt, hd.deriv, hprod']
  field_simp
  ring

/-- The weighted radial mass equation implies the Cartesian equation used
in the main claim at each point of positive radius. -/
theorem cartesian_mass_of_weighted_mass {ρ v : ℝ → ℝ → ℝ} {t : ℝ} {x : Point}
    (hx : 0 < radius x)
    (hm : DifferentiableAt ℝ (fun r => ρ t r * v t r) (radius x))
    (hmass : radius x ^ 2 * deriv (fun s => ρ s (radius x)) t +
      deriv (fun r => r ^ 2 * (ρ t r * v t r)) (radius x) = 0) :
    timeDeriv (fun z => ρ z.1 (radius z.2)) (t, x) +
      ∑ j, spaceDeriv j
        (fun z => ρ z.1 (radius z.2) * (v z.1 (radius z.2) / radius z.2 * z.2 j)) (t, x) = 0 := by
  have hterm (j : Fin 3) :
      spaceDeriv j
        (fun z => ρ z.1 (radius z.2) * (v z.1 (radius z.2) / radius z.2 * z.2 j)) (t, x) =
      spaceDeriv j (fun z => (ρ z.1 (radius z.2) * v z.1 (radius z.2) /
        radius z.2) * z.2 j) (t, x) := by
    unfold spaceDeriv
    congr 1
    funext h
    dsimp only
    ring
  simp only [timeDeriv, hterm]
  have hdiv := divergence_weighted_radial hx hm t
  unfold spaceDeriv at hdiv ⊢
  rw [hdiv]
  apply mul_right_cancel₀ (pow_ne_zero 2 hx.ne')
  calc
    (deriv (fun s => ρ s (radius x)) t +
      deriv (fun r => r ^ 2 * (ρ t r * v t r)) (radius x) / radius x ^ 2) *
        radius x ^ 2
        = radius x ^ 2 * deriv (fun s => ρ s (radius x)) t +
          deriv (fun r => r ^ 2 * (ρ t r * v t r)) (radius x) := by
          rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hx.ne'), mul_comm]
    _ = 0 * radius x ^ 2 := by rw [hmass, zero_mul]

end

end RadialImplosion
