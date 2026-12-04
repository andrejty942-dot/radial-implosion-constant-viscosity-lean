module

public import RadialImplosion.Profile
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped Topology

namespace RadialImplosion

noncomputable section

def tailCoordinate (θ ξ : ℝ) : ℝ := ξ ^ (-(b θ)⁻¹)

def tailTimeOfRadius (θ ξ : ℝ) : ℝ := -1 / tailCoordinate θ ξ

def tailProfileDensity (θ : ℝ) (Z : ℝ → Fin 3 → ℝ) (ξ : ℝ) : ℝ :=
  ξ ^ (-beta θ) * Real.exp (Z (tailTimeOfRadius θ ξ) 0)

def tailProfileSpeed (θ : ℝ) (Z : ℝ → Fin 3 → ℝ) (ξ : ℝ) : ℝ :=
  ξ * tailCoordinate θ ξ * Z (tailTimeOfRadius θ ξ) 1

private theorem pow_hasDeriv {r p : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => x ^ p) (p * (r ^ p / r)) r := by
  simpa only [id_eq, one_mul, Real.rpow_sub_one hr.ne'] using
    (hasDerivAt_id r).rpow_const (p := p) (Or.inl hr.ne')

variable [ProfileNormalization]

/-- Undo the compactified radius and recover the two normalized viscous
profile equations from the exact field used on the tail mesh. -/
theorem tailProfile_equations {θ ξ : ℝ} {Z : ℝ → Fin 3 → ℝ} {S : Set ℝ}
    (hθ : θ ∈ parameterInterval) (hS : IsOpen S) (hξ : 0 < ξ)
    (ht : tailTimeOfRadius θ ξ ∈ S)
    (hZ : ∀ t ∈ S, HasDerivAt Z (tailField θ t (Z t)) t)
    (hd : 1 + tailCoordinate θ ξ * Z (tailTimeOfRadius θ ξ) 1 / b θ ≠ 0) :
    normalizedMassResidual θ (tailProfileDensity θ Z) (tailProfileSpeed θ Z) ξ = 0 ∧
    normalizedMomentumResidual θ (tailProfileDensity θ Z) (tailProfileSpeed θ Z) ξ = 0 ∧
    deriv (tailProfileSpeed θ Z) ξ =
      tailCoordinate θ ξ * (-sigma θ * Z (tailTimeOfRadius θ ξ) 1 -
        tailCoordinate θ ξ * (16 * Z (tailTimeOfRadius θ ξ) 2) / b θ) := by
  let s := tailCoordinate θ
  let t := tailTimeOfRadius θ
  let P (r : ℝ) := Z (t r) 0
  let ψ (r : ℝ) := Z (t r) 1
  let w (r : ℝ) := 16 * Z (t r) 2
  let L (r : ℝ) := -sigma θ * ψ r - s r * w r / b θ
  let q := s ξ
  let F := tailF θ q (ψ ξ) (w ξ)
  let U := beta θ + q * F / b θ
  let d := 1 + q * ψ ξ / b θ
  let A := d * w ξ + sigma θ * (ψ ξ) ^ 2
  let J := (1 - sigma θ - θ * U) * L ξ - 2 * ψ ξ +
    q * (sigma θ + 1 / b θ) * w ξ / b θ
  let G := -b θ ^ 2 * ((Real.exp ((1 - θ) * P ξ) * A +
    Real.exp ((gamma - θ) * P ξ) * U) / (2 * epsilon) + J)
  let R := tailProfileDensity θ Z
  let V := tailProfileSpeed θ Z
  let K := ξ * q ^ 2
  have hb : 0 < b θ := by linarith [(scale_bounds hθ).2.2.1]
  have hε : epsilon ≠ 0 := epsilon_pos.ne'
  have hspos (r : ℝ) (hr : 0 < r) : 0 < s r := Real.rpow_pos_of_pos hr _
  have hq : 0 < q := hspos ξ hξ
  have hρ : 0 < R ξ := mul_pos (Real.rpow_pos_of_pos hξ _) (Real.exp_pos _)
  have hσ : sigma θ = 1 / b θ - 1 := by
    unfold sigma
    field_simp
  have hβ : b θ * beta θ = a θ := by
    unfold beta
    field_simp [hb.ne']
  have hs (r : ℝ) (hr : 0 < r) : HasDerivAt s (-s r / (b θ * r)) r := by
    apply (pow_hasDeriv (p := -(b θ)⁻¹) hr).congr_deriv
    change -(b θ)⁻¹ * (s r / r) = _
    field_simp [hb.ne', hr.ne']
  have htDer (r : ℝ) (hr : 0 < r) : HasDerivAt t (-1 / (b θ * r * s r)) r := by
    apply ((hasDerivAt_const r (-1 : ℝ)).fun_div (hs r hr) (hspos r hr).ne').congr_deriv
    field_simp [hb.ne', hr.ne', (hspos r hr).ne'] <;> ring
  have hc (r : ℝ) (hr : 0 < r) (htr : t r ∈ S) (i : Fin 3) :
      HasDerivAt (fun y => Z (t y) i) (tailField θ (t r) (Z (t r)) i *
        (-1 / (b θ * r * s r))) r :=
    (hasDerivAt_pi.mp (hZ (t r) htr) i).comp r (htDer r hr)
  have hcoord (r : ℝ) : -1 / t r = s r := by simp [t, s, tailTimeOfRadius]
  have hdP : HasDerivAt P (-q * F / (b θ * ξ)) ξ := by
    apply (hc ξ hξ ht 0).congr_deriv
    simp only [tailField, hcoord, Matrix.cons_val_zero]
    change q ^ 2 * F * (-1 / (b θ * ξ * q)) = _
    field_simp
  have hdψ (r : ℝ) (hr : 0 < r) (htr : t r ∈ S) :
      HasDerivAt ψ (-s r * w r / (b θ * r)) r := by
    apply (hc r hr htr 1).congr_deriv
    simp only [tailField, hcoord, Matrix.cons_val_one, Matrix.cons_val_zero]
    change s r ^ 2 * w r * (-1 / (b θ * r * s r)) = _
    field_simp [(hspos r hr).ne']
  have hdw : HasDerivAt w (-G / (b θ * ξ * q)) ξ := by
    apply ((hc ξ hξ ht 2).const_mul 16).congr_deriv
    simp only [tailField, hcoord, Matrix.cons_val_two]
    change 16 * (G / 16 * (-1 / (b θ * ξ * q))) = _
    ring
  have hV (r : ℝ) (hr : 0 < r) (htr : t r ∈ S) : HasDerivAt V (s r * L r) r := by
    apply (((hasDerivAt_id r).fun_mul (hs r hr)).fun_mul (hdψ r hr htr)).congr_deriv
    simp only [id_eq, one_mul]
    dsimp only [L]
    rw [hσ]
    field_simp [hb.ne', hr.ne'] <;> ring
  have hL : HasDerivAt L ((q * (sigma θ + 1 / b θ) * w ξ / b θ + G / (b θ) ^ 2) / ξ) ξ := by
    apply (((hdψ ξ hξ ht).const_mul (-sigma θ)).fun_sub
      (((hs ξ hξ).fun_mul hdw).div_const (b θ))).congr_deriv
    field_simp [hb.ne', hξ.ne', hq.ne'] <;> ring
  have hnear : deriv V =ᶠ[𝓝 ξ] fun r => s r * L r := by
    have hc' := (htDer ξ hξ).continuousAt
    filter_upwards [hc'.eventually (hS.mem_nhds ht), eventually_gt_nhds hξ] with r hrS hr
    exact (hV r hr hrS).deriv
  have hV₂ : deriv (deriv V) ξ = q / ξ *
      (-L ξ / b θ + q * (sigma θ + 1 / b θ) * w ξ / b θ + G / (b θ) ^ 2) := by
    have hh := (((hs ξ hξ).fun_mul hL).congr_of_eventuallyEq hnear).deriv
    rw [hh]
    field_simp [hb.ne', hξ.ne'] <;> ring
  have hV₁ := (hV ξ hξ ht).deriv
  have hR : deriv R ξ = -R ξ / ξ * U := by
    have hh := ((pow_hasDeriv (p := -beta θ) hξ).fun_mul hdP.exp).deriv
    change deriv (fun r => r ^ (-beta θ) * Real.exp (P r)) ξ = _
    rw [hh]
    change _ = -(ξ ^ (-beta θ) * Real.exp (P ξ)) / ξ * U
    dsimp only [U]
    field_simp [hb.ne', hξ.ne'] <;> ring
  have hFd : d * F = (2 - sigma θ - beta θ) * ψ ξ - q * w ξ / b θ := by
    exact mul_div_cancel₀ _ hd
  have hBU : (b θ + q * ψ ξ) * U = a θ + q * (beta θ * ψ ξ + d * F) := by
    dsimp only [U, d]
    rw [← hβ]
    field_simp [hb.ne'] <;> ring
  have hm : a θ - (b θ + q * ψ ξ) * U + q * L ξ + 2 * q * ψ ξ = 0 := by
    rw [hBU]
    dsimp only [L]
    change a θ - (a θ + q * (beta θ * ψ ξ + d * F)) +
      q * (-sigma θ * ψ ξ - q * w ξ / b θ) + 2 * q * ψ ξ = 0
    linear_combination -q * hFd
  refine ⟨?_, ?_, hV₁⟩
  · change normalizedMassResidual θ R V ξ = 0
    unfold normalizedMassResidual
    rw [hR, hV₁]
    change (b θ * ξ + ξ * q * ψ ξ) * (-R ξ / ξ * U) +
      R ξ * (a θ + q * L ξ + 2 * (ξ * q * ψ ξ) / ξ) = 0
    calc
      _ = R ξ * (a θ - (b θ + q * ψ ξ) * U + q * L ξ + 2 * q * ψ ξ) := by
        field_simp [hξ.ne'] <;> ring
      _ = 0 := by rw [hm, mul_zero]
  · have hK : K = ξ ^ (1 + 2 * (-(b θ)⁻¹)) := by
      change ξ * (ξ ^ (-(b θ)⁻¹)) ^ 2 = _
      calc
        _ = ξ ^ (1 : ℝ) * (ξ ^ (-(b θ)⁻¹) * ξ ^ (-(b θ)⁻¹)) := by rw [Real.rpow_one, pow_two]
        _ = _ := by rw [← Real.rpow_add hξ, ← Real.rpow_add hξ]; congr 1; ring
    have hpressureExp : -beta θ * (gamma - 1) - 1 = 1 + 2 * (-(b θ)⁻¹) := by
      unfold beta
      field_simp [hb.ne']
      linarith only [(scaling_balance hθ).1]
    have hviscExp : -beta θ * (θ - 1) + (-(b θ)⁻¹) - 1 = 1 + 2 * (-(b θ)⁻¹) := by
      unfold beta
      field_simp [hb.ne']
      linarith only [(scaling_balance hθ).2]
    have hpow (p : ℝ) : (R ξ) ^ p = ξ ^ (-beta θ * p) * Real.exp (p * P ξ) := by
      change (ξ ^ (-beta θ) * Real.exp (P ξ)) ^ p = _
      rw [Real.mul_rpow (Real.rpow_nonneg hξ.le _) (Real.exp_pos _).le, ← Real.rpow_mul hξ.le,
        ← Real.exp_mul, mul_comm (P ξ)]
    have hpres : (R ξ) ^ (gamma - 2) * deriv R ξ =
        -(K * Real.exp ((gamma - 1) * P ξ) * U) := by
      rw [hR, show gamma - 2 = (gamma - 1) - 1 by ring, Real.rpow_sub_one hρ.ne']
      have hh : ξ ^ (-beta θ * (gamma - 1)) / ξ = K := by
        rw [← Real.rpow_sub_one hξ.ne', hpressureExp, hK]
      have he : (R ξ) ^ (gamma - 1) / ξ = K * Real.exp ((gamma - 1) * P ξ) := by
        rw [hpow]
        calc
          _ = ξ ^ (-beta θ * (gamma - 1)) / ξ * Real.exp ((gamma - 1) * P ξ) := by ring
          _ = _ := by rw [hh]
      calc
        _ = -((R ξ) ^ (gamma - 1) / ξ) * U := by field_simp [hξ.ne', hρ.ne'] <;> ring
        _ = _ := by rw [he]; ring
    have hgeom : (R ξ) ^ (θ - 1) * (q / ξ) = K * Real.exp ((θ - 1) * P ξ) := by
      rw [hpow]
      have hh : ξ ^ (-beta θ * (θ - 1)) * q / ξ = K := by
        change ξ ^ (-beta θ * (θ - 1)) * ξ ^ (-(b θ)⁻¹) / ξ = K
        rw [← Real.rpow_add hξ, ← Real.rpow_sub_one hξ.ne', hviscExp, hK]
      rw [← hh]
      ring
    have hinert : (1 - b θ) * V ξ + (b θ * ξ + V ξ) * deriv V ξ = -(K * A) := by
      rw [hV₁]
      change (1 - b θ) * (ξ * q * ψ ξ) + (b θ * ξ + ξ * q * ψ ξ) * (q * L ξ) = _
      dsimp only [K, A, d, L]
      rw [hσ]
      field_simp [hb.ne'] <;> ring
    have hbracket : deriv (deriv V) ξ + 2 * deriv V ξ / ξ - 2 * V ξ / ξ ^ 2 +
        θ * deriv R ξ / R ξ * deriv V ξ = q / ξ * (J + G / (b θ) ^ 2) := by
      rw [hV₁, hV₂, hR]
      change q / ξ * (-L ξ / b θ + q * (sigma θ + 1 / b θ) * w ξ / b θ + G / (b θ) ^ 2) +
        2 * (q * L ξ) / ξ - 2 * (ξ * q * ψ ξ) / ξ ^ 2 +
        θ * (-R ξ / ξ * U) / R ξ * (q * L ξ) = _
      dsimp only [J]
      rw [hσ]
      field_simp [hb.ne', hξ.ne', hρ.ne'] <;> ring
    let B := Real.exp ((1 - θ) * P ξ) * A + Real.exp ((gamma - θ) * P ξ) * U
    have hG : J + G / (b θ) ^ 2 = -(B / (2 * epsilon)) := by
      change J + (-b θ ^ 2 * (B / (2 * epsilon) + J)) / (b θ) ^ 2 = _
      field_simp [hb.ne', hε] <;> ring
    have he₁ : Real.exp ((θ - 1) * P ξ) * Real.exp ((1 - θ) * P ξ) = 1 := by
      rw [← Real.exp_add, show (θ - 1) * P ξ + (1 - θ) * P ξ = 0 by ring, Real.exp_zero]
    have he₂ : Real.exp ((θ - 1) * P ξ) * Real.exp ((gamma - θ) * P ξ) =
        Real.exp ((gamma - 1) * P ξ) := by
      rw [← Real.exp_add, show (θ - 1) * P ξ + (gamma - θ) * P ξ = (gamma - 1) * P ξ by ring]
    have hB : Real.exp ((θ - 1) * P ξ) * B = A + Real.exp ((gamma - 1) * P ξ) * U := by
      dsimp only [B]
      simp only [mul_add, ← mul_assoc, he₁, he₂, one_mul]
    change normalizedMomentumResidual θ R V ξ = 0
    unfold normalizedMomentumResidual profileViscosity
    simp only [Real.rpow_eq_pow]
    rw [hinert, hpres, hbracket, hG]
    calc
      _ = -(K * A) - K * Real.exp ((gamma - 1) * P ξ) * U +
          K * (Real.exp ((θ - 1) * P ξ) * B) := by
        rw [← mul_assoc K _ B, ← hgeom]
        field_simp [hε] <;> ring
      _ = 0 := by rw [hB]; ring

/-- The terminal row is the exact center state of the tail. Only the
derivative at the end of the tail mesh is needed for this identity. -/
theorem tailProfile_at_match_of_deriv {p : Fin 3 → ℝ} {Z : ℝ → Fin 3 → ℝ}
    (hθ : p 0 ∈ parameterInterval)
    (hZ : HasDerivAt Z (tailField (p 0) (-1 / matchS) (Z (-1 / matchS))) (-1 / matchS)) :
    let ξ := Real.exp (-b (p 0) * Real.log matchS)
    ![16 * tailProfileSpeed (p 0) Z ξ / ξ, deriv (tailProfileSpeed (p 0) Z) ξ,
      4 * Real.log (tailProfileDensity (p 0) Z ξ)] = tailTerminal p (Z (-1 / matchS)) := by
  intro ξ
  have hb : 0 < b (p 0) := by linarith [(scale_bounds hθ).2.2.1]
  have hξ : 0 < ξ := Real.exp_pos _
  have hm : 0 < matchS := by norm_num [matchS]
  have hl : Real.log ξ = -b (p 0) * Real.log matchS := Real.log_exp _
  have hs : tailCoordinate (p 0) ξ = matchS := by
    rw [tailCoordinate, Real.rpow_def_of_pos hξ, hl]
    have he : -b (p 0) * Real.log matchS * (-(b (p 0))⁻¹) = Real.log matchS := by
      field_simp [hb.ne'] <;> ring
    rw [he, Real.exp_log hm]
  have htξ : tailTimeOfRadius (p 0) ξ = -1 / matchS := by simp only [tailTimeOfRadius, hs]
  have hsd : HasDerivAt (tailCoordinate (p 0)) (-matchS / (b (p 0) * ξ)) ξ := by
    apply (pow_hasDeriv (p := -(b (p 0))⁻¹) hξ).congr_deriv
    change -(b (p 0))⁻¹ * (tailCoordinate (p 0) ξ / ξ) = _
    rw [hs]
    field_simp [hb.ne', hξ.ne']
  have htd : HasDerivAt (tailTimeOfRadius (p 0)) (-1 / (b (p 0) * ξ * matchS)) ξ := by
    apply ((hasDerivAt_const ξ (-1 : ℝ)).fun_div hsd (hs.symm ▸ hm.ne')).congr_deriv
    rw [hs]
    field_simp [hb.ne', hξ.ne', hm.ne'] <;> ring
  have hψ : HasDerivAt (fun r => Z (tailTimeOfRadius (p 0) r) 1)
      (-matchS * (16 * Z (-1 / matchS) 2) / (b (p 0) * ξ)) ξ := by
    have hz := (hasDerivAt_pi.mp hZ 1)
    rw [← htξ] at hz
    apply (hz.comp ξ htd).congr_deriv
    rw [htξ]
    change (-1 / (-1 / matchS)) ^ 2 * (16 * Z (-1 / matchS) 2) *
      (-1 / (b (p 0) * ξ * matchS)) = _
    field_simp [hb.ne', hξ.ne', hm.ne'] <;> ring
  have hv : HasDerivAt (tailProfileSpeed (p 0) Z)
      (matchS * (-sigma (p 0) * Z (-1 / matchS) 1 -
        matchS * (16 * Z (-1 / matchS) 2) / b (p 0))) ξ := by
    apply (((hasDerivAt_id ξ).fun_mul hsd).fun_mul hψ).congr_deriv
    simp only [id_eq, one_mul, hs, htξ]
    unfold sigma
    field_simp [hb.ne', hξ.ne'] <;> ring
  have hρ : Real.log (tailProfileDensity (p 0) Z ξ) = Z (-1 / matchS) 0 + a (p 0) * Real.log matchS := by
    unfold tailProfileDensity
    rw [Real.log_mul (Real.rpow_pos_of_pos hξ _).ne' (Real.exp_pos _).ne', Real.log_rpow hξ,
      hl, Real.log_exp, htξ]
    unfold beta
    field_simp [hb.ne'] <;> ring
  funext i
  fin_cases i
  · change 16 * tailProfileSpeed (p 0) Z ξ / ξ = 16 * matchS * Z (-1 / matchS) 1
    rw [tailProfileSpeed, hs, htξ]
    field_simp [hξ.ne'] <;> ring
  · change deriv (tailProfileSpeed (p 0) Z) ξ = matchS *
      (-sigma (p 0) * Z (-1 / matchS) 1 - matchS * (16 * Z (-1 / matchS) 2) / b (p 0))
    exact hv.deriv
  · change 4 * Real.log (tailProfileDensity (p 0) Z ξ) =
      4 * (Z (-1 / matchS) 0 + a (p 0) * Real.log matchS)
    rw [hρ]

theorem tailProfile_at_match {p : Fin 3 → ℝ} {Z : ℝ → Fin 3 → ℝ} {S : Set ℝ}
    (hθ : p 0 ∈ parameterInterval) (_hS : IsOpen S) (ht : -1 / matchS ∈ S)
    (hZ : ∀ t ∈ S, HasDerivAt Z (tailField (p 0) t (Z t)) t)
    (_hd : 1 + matchS * Z (-1 / matchS) 1 / b (p 0) ≠ 0) :
    let ξ := Real.exp (-b (p 0) * Real.log matchS)
    ![16 * tailProfileSpeed (p 0) Z ξ / ξ, deriv (tailProfileSpeed (p 0) Z) ξ,
      4 * Real.log (tailProfileDensity (p 0) Z ξ)] = tailTerminal p (Z (-1 / matchS)) :=
  tailProfile_at_match_of_deriv hθ (hZ _ ht)

end

end RadialImplosion
