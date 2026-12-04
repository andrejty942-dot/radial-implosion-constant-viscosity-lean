module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

namespace RadialImplosion

noncomputable section

def gamma : ℝ := 5 / 3
/-- Normalizing the central density leaves a positive coefficient in the profile ODE.
The coefficient is chosen by matching and is not a coefficient of the physical PDE. -/
class ProfileNormalization where
  viscosity : ℝ
  positive : 0 < viscosity

abbrev epsilon [ProfileNormalization] : ℝ := ProfileNormalization.viscosity

theorem epsilon_pos [ProfileNormalization] : 0 < epsilon := ProfileNormalization.positive
def a (θ : ℝ) : ℝ := 1 / (gamma - θ)
def b (θ : ℝ) : ℝ := 1 - a θ / 3
def beta (θ : ℝ) : ℝ := a θ / b θ
def sigma (θ : ℝ) : ℝ := (1 - b θ) / b θ

/-- Exponents admitted by the analytic estimates, including constant viscosity. -/
def parameterInterval : Set ℝ :=
  Set.Ico 0 (1 / 100)

theorem zero_mem_parameterInterval : (0 : ℝ) ∈ parameterInterval := by
  norm_num [parameterInterval]

theorem theta_bounds {θ : ℝ} (hθ : θ ∈ parameterInterval) : 0 ≤ θ ∧ θ < 1 / 100 :=
  hθ

theorem scale_bounds {θ : ℝ} (hθ : θ ∈ parameterInterval) :
    0 < a θ ∧ a θ < 3 / 4 ∧ 3 / 4 < b θ ∧ b θ < 1 := by
  have hden : 4 / 3 < gamma - θ := by
    unfold gamma
    linarith [(theta_bounds hθ).2]
  have hp : 0 < gamma - θ := by linarith
  have ha : 0 < a θ := one_div_pos.mpr hp
  have ha' : a θ < 3 / 4 := by
    unfold a
    apply (div_lt_iff₀ hp).mpr
    linarith
  exact ⟨ha, ha', by unfold b; linarith, by unfold b; linarith⟩

theorem scaling_balance {θ : ℝ} (hθ : θ ∈ parameterInterval) :
    a θ * (gamma - 1) = 2 * (1 - b θ) ∧
      a θ * (1 - θ) = 2 * b θ - 1 := by
  have hp : gamma - θ ≠ 0 := by
    unfold gamma
    have := (theta_bounds hθ).2
    exact ne_of_gt (by linarith)
  constructor
  · unfold gamma b
    ring
  · unfold b a
    field_simp
    unfold gamma
    ring

/-- The density and radial speed bounds give the same energy exponent.
In three dimensions it is strictly below the volume integrability threshold. -/
theorem energy_exponent {θ : ℝ} (hθ : θ ∈ parameterInterval) :
    beta θ + 2 * sigma θ = gamma * beta θ ∧ gamma * beta θ < 3 := by
  obtain ⟨ha, ha', hb, _⟩ := scale_bounds hθ
  have hb0 : 0 < b θ := by linarith
  have hβ : beta θ < 1 := by
    unfold beta
    apply (div_lt_iff₀ hb0).mpr
    linarith
  refine ⟨?_, ?_⟩
  · have h := (scaling_balance hθ).1
    unfold beta sigma
    field_simp
    linarith
  · unfold gamma
    linarith

def centerSlope (θ : ℝ) : ℝ := -a θ / 3
def centerTransport (θ : ℝ) : ℝ := b θ + centerSlope θ

variable [ProfileNormalization]

def densityQuadratic (θ : ℝ) : ℝ :=
  -centerSlope θ * (1 + centerSlope θ) /
    (2 + 8 * epsilon * centerTransport θ - 4 * epsilon * θ * centerSlope θ)

def velocityCubic (θ : ℝ) : ℝ :=
  -2 * centerTransport θ * densityQuadratic θ / 5

def viscosityLinear (θ : ℝ) : ℝ :=
  2 * epsilon * densityQuadratic θ * (-4 * centerTransport θ + 2 * θ * centerSlope θ)

/-- Signs of the leading center coefficients used in the proof of Theorem 1. -/
theorem center_coefficients {θ : ℝ} (hθ : θ ∈ parameterInterval) :
    centerSlope θ < 0 ∧ 0 < densityQuadratic θ ∧ viscosityLinear θ < 0 := by
  obtain ⟨ha, ha', hb, _⟩ := scale_bounds hθ
  have hθ0 := (theta_bounds hθ).1
  have hc : centerSlope θ < 0 := by unfold centerSlope; linarith
  have hc' : 0 < 1 + centerSlope θ := by unfold centerSlope; linarith
  have hh : 0 < centerTransport θ := by unfold centerTransport centerSlope; linarith
  have he : 0 < epsilon := epsilon_pos
  have hθc : θ * centerSlope θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ0 hc.le
  have hden : 0 < 2 + 8 * epsilon * centerTransport θ - 4 * epsilon * θ * centerSlope θ := by
    nlinarith [mul_pos he hh, mul_nonpos_of_nonneg_of_nonpos he.le hθc]
  have hq : 0 < densityQuadratic θ := by
    unfold densityQuadratic
    exact div_pos (mul_pos (neg_pos.mpr hc) hc') hden
  refine ⟨hc, hq, ?_⟩
  unfold viscosityLinear
  apply mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) he) hq)
  linarith

/-- The quadratic density and cubic velocity coefficients solve the two
leading-order mass and momentum equations at the regular center. -/
theorem center_coefficient_equations {θ : ℝ} (hθ : θ ∈ parameterInterval) :
    2 * centerTransport θ * densityQuadratic θ + 5 * velocityCubic θ = 0 ∧
    centerSlope θ * (1 + centerSlope θ) + 2 * densityQuadratic θ = viscosityLinear θ ∧
    viscosityLinear θ =
      2 * epsilon * (10 * velocityCubic θ + 2 * θ * densityQuadratic θ * centerSlope θ) := by
  have hden : 2 + 8 * epsilon * centerTransport θ - 4 * epsilon * θ * centerSlope θ ≠ 0 := by
    intro hz
    have h := (center_coefficients hθ).2.1
    simp [densityQuadratic, hz] at h
  refine ⟨?_, ?_, ?_⟩
  · unfold velocityCubic
    ring
  · unfold viscosityLinear densityQuadratic
    generalize hD : 2 + 8 * epsilon * centerTransport θ -
      4 * epsilon * θ * centerSlope θ = D at hden ⊢
    field_simp
    rw [← hD]
    ring
  · unfold viscosityLinear velocityCubic
    ring

end

end RadialImplosion
