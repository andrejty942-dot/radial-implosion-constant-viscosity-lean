module

public import RadialImplosion.Statement
public import RadialImplosion.ElementaryBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace RadialImplosion

variable [ProfileNormalization]

noncomputable section

def densityScale (θ : ℝ) : ℝ := epsilon ^ (-a θ)
def radiusScale (θ : ℝ) : ℝ := densityScale θ ^ ((gamma - 1) / 2)

theorem densityScale_pos (θ : ℝ) : 0 < densityScale θ :=
  Real.rpow_pos_of_pos epsilon_pos _

theorem radiusScale_pos (θ : ℝ) : 0 < radiusScale θ :=
  Real.rpow_pos_of_pos (densityScale_pos θ) _

/-- The change of units in §2 restores the physical viscosity law. -/
theorem normalized_viscosity {θ : ℝ} (hθ : θ ∈ parameterInterval) :
    densityScale θ ^ (θ - 1) / radiusScale θ ^ 2 = epsilon := by
  have hR := densityScale_pos θ
  have he : 0 < epsilon := epsilon_pos
  have hden : gamma - θ ≠ 0 := by
    have := (theta_bounds hθ).2
    unfold gamma
    exact ne_of_gt (by linarith)
  have hpow : -a θ * (θ - gamma) = 1 := by
    unfold a
    field_simp
    ring
  have hscale : radiusScale θ ^ 2 = densityScale θ ^ (gamma - 1) := by
    unfold radiusScale
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    congr 1
    norm_num
  rw [hscale, ← Real.rpow_sub hR]
  have hexponent : (θ - 1) - (gamma - 1) = θ - gamma := by ring
  rw [hexponent, densityScale, ← Real.rpow_mul he.le, hpow, Real.rpow_one]

omit [ProfileNormalization] in
theorem acceleration_exponents {θ : ℝ} (hθ : θ ∈ parameterInterval) :
    -a θ * (gamma - 1) - b θ = b θ - 2 ∧
      a θ * (1 - θ) - b θ - 1 = b θ - 2 := by
  obtain ⟨hp, hv⟩ := scaling_balance hθ
  constructor <;> linarith

def normalizedMassResidual (θ : ℝ) (R V : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (b θ * ξ + V ξ) * deriv R ξ + R ξ * (a θ + deriv V ξ + 2 * V ξ / ξ)

def normalizedMomentumResidual (θ : ℝ) (R V : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (1 - b θ) * V ξ + (b θ * ξ + V ξ) * deriv V ξ +
    R ξ ^ (gamma - 2) * deriv R ξ - epsilon * profileViscosity θ R V ξ

/-- The rescaled center field for `Y = (16*q, W, 4*log(R))`
and normalized time on the unit interval. -/
def centerField (θ x : ℝ) (Y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let stretch := Real.exp (-b θ * Real.log matchS) - 1 / 5
  let ξ := 1 / 5 + stretch * x
  let q := Y 0 / 16
  let W := Y 1
  let l := Y 2 / 4
  let X := b θ + q
  let H := -(a θ + W + 2 * q) / X
  let inertial := (1 - b θ) * q + X * W
  let moment := ξ ^ 2 * Real.exp ((1 - θ) * l) * inertial +
    Real.exp ((gamma - θ) * l) * H
  ![16 * (W - q) * (stretch / ξ),
    (moment / (2 * epsilon) - 2 * (W - q) - θ * H * W) * (stretch / ξ),
    4 * H * (stretch / ξ)]

def tailF (θ s ψ w : ℝ) : ℝ :=
  ((2 - sigma θ - beta θ) * ψ - s * w / b θ) / (1 + s * ψ / b θ)

def tailField (θ t : ℝ) (Z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let s := -1 / t
  let P := Z 0
  let ψ := Z 1
  let w := 16 * Z 2
  let d := 1 + s * ψ / b θ
  let F := tailF θ s ψ w
  let L := -sigma θ * ψ - s * w / b θ
  let U := beta θ + s * F / b θ
  let J := (1 - sigma θ - θ * U) * L - 2 * ψ + s * (sigma θ + 1 / b θ) * w / b θ
  let G := -b θ ^ 2 * ((Real.exp ((1 - θ) * P) * (d * w + sigma θ * ψ ^ 2) +
    Real.exp ((gamma - θ) * P) * U) / (2 * epsilon) + J)
  ![s ^ 2 * F, s ^ 2 * w, G / 16]

def tailTerminal (p Z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let θ := p 0
  let P := Z 0
  let ψ := Z 1
  let w := 16 * Z 2
  ![16 * matchS * ψ,
    matchS * (-sigma θ * ψ - matchS * w / b θ),
    4 * (P + a θ * Real.log matchS)]

omit [ProfileNormalization] in
/-- The scalar mass identity underlying the tail reconstruction. -/
theorem tail_mass_product {θ s w : ℝ} {ψ P : ℝ → ℝ} (hb : b θ ≠ 0)
    (hd : 1 + s * ψ s / b θ ≠ 0)
    (hψ : HasDerivAt ψ w s) (hP : HasDerivAt P (tailF θ s (ψ s) w) s) :
    HasDerivAt (fun y => (1 + y * ψ y / b θ) * Real.exp (P y))
      ((3 - beta θ) * Real.exp (P s) * ψ s) s := by
  have hδ := (((hasDerivAt_id s).mul hψ).div_const (b θ)).const_add 1
  apply (hδ.mul hP.exp).congr_deriv
  simp only [Pi.mul_apply, id_eq, one_mul]
  have hprod : (1 + s * ψ s / b θ) * tailF θ s (ψ s) w =
      (2 - sigma θ - beta θ) * ψ s - s * w / b θ := by
    unfold tailF
    rw [mul_comm, div_mul_cancel₀ _ hd]
  have hmass : (ψ s + s * w) / b θ + (1 + s * ψ s / b θ) * tailF θ s (ψ s) w =
      (3 - beta θ) * ψ s := by
    rw [hprod]
    unfold sigma
    field_simp
    ring
  calc
    _ = ((ψ s + s * w) / b θ + (1 + s * ψ s / b θ) * tailF θ s (ψ s) w) *
        Real.exp (P s) := by ring
    _ = _ := by rw [hmass]; ring

def similarityCoordinate (T θ t r : ℝ) : ℝ := r * (T - t) ^ (-b θ)

def scalarAnsatz (T θ κ : ℝ) (H : ℝ → ℝ) (t r : ℝ) : ℝ :=
  (T - t) ^ κ * H (similarityCoordinate T θ t r)

omit [ProfileNormalization] in
theorem scalarAnsatz_radius_derivative {T θ κ t r : ℝ} {H : ℝ → ℝ}
    (h : DifferentiableAt ℝ H (similarityCoordinate T θ t r)) :
    HasDerivAt (scalarAnsatz T θ κ H t)
      ((T - t) ^ κ * (deriv H (similarityCoordinate T θ t r) * (T - t) ^ (-b θ))) r := by
  have hr : HasDerivAt (similarityCoordinate T θ t) ((T - t) ^ (-b θ)) r := by
    change HasDerivAt (fun y : ℝ => y * (T - t) ^ (-b θ)) _ r
    simpa only [one_mul, id_eq] using (hasDerivAt_id r).mul_const ((T - t) ^ (-b θ))
  change HasDerivAt (fun y => (T - t) ^ κ * H (similarityCoordinate T θ t y)) _ r
  exact ((h.hasDerivAt.comp r hr).const_mul ((T - t) ^ κ))

omit [ProfileNormalization] in
theorem scalarAnsatz_time_derivative {T θ κ t r : ℝ} {H : ℝ → ℝ}
    (ht : t < T) (h : DifferentiableAt ℝ H (similarityCoordinate T θ t r)) :
    HasDerivAt (fun y => scalarAnsatz T θ κ H y r)
      ((T - t) ^ (κ - 1) *
        (-κ * H (similarityCoordinate T θ t r) +
          b θ * similarityCoordinate T θ t r * deriv H (similarityCoordinate T θ t r))) t := by
  have hp : 0 < T - t := sub_pos.mpr ht
  have hτ (p : ℝ) : HasDerivAt (fun y => (T - y) ^ p) (-p * (T - t) ^ (p - 1)) t := by
    apply ((Real.hasDerivAt_rpow_const (x := T - t) (p := p) (Or.inl hp.ne')).comp t
      ((hasDerivAt_id t).const_sub T)).congr_deriv
    ring
  have hξ := (hτ (-b θ)).const_mul r
  apply ((hτ κ).mul (h.hasDerivAt.comp t hξ)).congr_deriv
  show _ = (T - t) ^ (κ - 1) * _
  rw [Real.rpow_sub_one hp.ne', Real.rpow_sub_one hp.ne']
  unfold similarityCoordinate
  simp only [Function.comp_apply]
  ring

end

end RadialImplosion
