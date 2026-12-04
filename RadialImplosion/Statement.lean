module

public import RadialImplosion.Scaling
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open scoped BigOperators ContDiff Topology
open Filter MeasureTheory Set

namespace RadialImplosion

noncomputable section

abbrev Point := Fin 3 → ℝ
abbrev SpaceTime := ℝ × Point
abbrev ScalarField := SpaceTime → ℝ
abbrev VectorField := SpaceTime → Point

def radius (x : Point) : ℝ := Real.sqrt (∑ i, (x i) ^ 2)

def axis (i : Fin 3) : Point := fun j => if j = i then 1 else 0

def timeDeriv (g : ScalarField) (z : SpaceTime) : ℝ :=
  deriv (fun t => g (t, z.2)) z.1

def spaceDeriv (i : Fin 3) (g : ScalarField) (z : SpaceTime) : ℝ :=
  deriv (fun h : ℝ => g (z.1, z.2 + h • axis i)) 0

def stress (θ : ℝ) (ρ : ScalarField) (u : VectorField) (i j : Fin 3) : ScalarField :=
  fun z => Real.rpow (ρ z) θ *
    (spaceDeriv j (fun z => u z i) z + spaceDeriv i (fun z => u z j) z)

def pressure (r : ℝ) : ℝ := Real.rpow r gamma / gamma

def timeStrip (T : ℝ) : Set SpaceTime := Ico 0 T ×ˢ univ

def solvesMass (T : ℝ) (ρ : ScalarField) (u : VectorField) : Prop :=
  ∀ z ∈ timeStrip T,
    timeDeriv ρ z + ∑ j, spaceDeriv j (fun z => ρ z * u z j) z = 0

def solvesMomentum (T θ : ℝ) (ρ : ScalarField) (u f : VectorField) : Prop :=
  ∀ z ∈ timeStrip T, ∀ i,
    ρ z * (timeDeriv (fun z => u z i) z +
      ∑ j, u z j * spaceDeriv j (fun z => u z i) z) +
      spaceDeriv i (fun z => pressure (ρ z)) z =
        (∑ j, spaceDeriv j (stress θ ρ u i j) z) + ρ z * f z i

def scalarRadial (T : ℝ) (g : ScalarField) : Prop :=
  ∃ G : ℝ → ℝ → ℝ, ∀ z ∈ timeStrip T, g z = G z.1 (radius z.2)

def vectorRadial (T : ℝ) (g : VectorField) : Prop :=
  ∃ G : ℝ → ℝ → ℝ, ∀ z ∈ timeStrip T, g z = G z.1 (radius z.2) • z.2

def relativeEnergyDensity (ρInfinity : ℝ) (ρ : ScalarField) (u : VectorField)
    (t : ℝ) (x : Point) : ℝ :=
  ρ (t, x) * radius (u (t, x)) ^ 2 / 2 +
    (Real.rpow (ρ (t, x)) gamma - Real.rpow ρInfinity gamma -
      gamma * Real.rpow ρInfinity (gamma - 1) * (ρ (t, x) - ρInfinity)) /
        (gamma * (gamma - 1))

def uniformlyFiniteEnergy (T ρInfinity : ℝ) (ρ : ScalarField) (u : VectorField) : Prop :=
  ∃ bound : ℝ, ∀ t ∈ Ico 0 T,
    Integrable (relativeEnergyDensity ρInfinity ρ u t) ∧
      (∫ x, relativeEnergyDensity ρInfinity ρ u t x) ≤ bound

def similarityOn (T θ rInner : ℝ) (ρ : ScalarField) (u : VectorField)
    (R V : ℝ → ℝ) : Prop :=
  ∀ z ∈ timeStrip T, radius z.2 < rInner →
    let τ := T - z.1
    let r := radius z.2
    let ξ := r / Real.rpow τ (b θ)
    ρ z = Real.rpow τ (-a θ) * R ξ ∧
      u z = (Real.rpow τ (b θ - 1) * V ξ / r) • z.2

def profileViscosity (θ : ℝ) (R V : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  2 * Real.rpow (R ξ) (θ - 1) *
    (deriv (deriv V) ξ + 2 * deriv V ξ / ξ - 2 * V ξ / ξ ^ 2 +
      θ * deriv R ξ / R ξ * deriv V ξ)

def densityBlowsUp (T : ℝ) (ρ : ScalarField) : Prop :=
  Tendsto (fun t => ρ (t, 0)) (𝓝[<] T) atTop

def speedBlowsUp (T : ℝ) (u : VectorField) : Prop :=
  ∀ r > 0, ∀ M : ℝ,
    ∀ᶠ t in 𝓝[<] T, ∃ x : Point, radius x < r ∧ M < radius (u (t, x))

/-- The spatial velocity derivative at the center, in Cartesian components. -/
def centerVelocityGradient (T θ : ℝ) (u : VectorField) : Prop :=
  ∀ t ∈ Ico 0 T, ∀ i j : Fin 3,
    spaceDeriv j (fun z => u z i) (t, 0) = (centerSlope θ / (T - t)) * axis j i

/- These are the conclusions of Theorem 1, parameterized by the ambient density.
The fields are defined on all spacetime so that the extension conditions refer
to the same functions as the equations. The solution's PDE is imposed on
[0,T), with smoothness through T for the force and locally off the origin. -/
structure Implosion (θ ρInfinity : ℝ) where
  T : ℝ
  rInner : ℝ
  rOuter : ℝ
  ρ : ScalarField
  u : VectorField
  f : VectorField
  R : ℝ → ℝ
  V : ℝ → ℝ
  time_pos : 0 < T
  inner_pos : 0 < rInner
  inner_lt_outer : rInner < rOuter
  smooth_density : ContDiffOn ℝ ∞ ρ (timeStrip T)
  smooth_velocity : ContDiffOn ℝ ∞ u (timeStrip T)
  smooth_force : ContDiffOn ℝ ∞ f (timeStrip T)
  density_radial : scalarRadial T ρ
  velocity_radial : vectorRadial T u
  force_radial : vectorRadial T f
  density_pos : ∀ z ∈ timeStrip T, 0 < ρ z
  mass : solvesMass T ρ u
  momentum : solvesMomentum T θ ρ u f
  exterior_constant : ∀ z ∈ timeStrip T, rOuter ≤ radius z.2 → ρ z = ρInfinity ∧ u z = 0
  force_support : ∀ z ∈ timeStrip T, radius z.2 ≤ rInner ∨ rOuter ≤ radius z.2 → f z = 0
  force_extension : ∃ δ > 0,
    ContDiffOn ℝ ∞ f (Ioo (T - δ) (T + δ) ×ˢ (univ : Set Point)) ∧
      ∀ z : SpaceTime, z.1 ∈ Ioo (T - δ) (T + δ) →
        (radius z.2 ≤ rInner ∨ rOuter ≤ radius z.2) → f z = 0
  exact_similarity : similarityOn T θ rInner ρ u R V
  active_viscosity : ∃ ξ > 0, profileViscosity θ R V ξ ≠ 0
  energy : uniformlyFiniteEnergy T ρInfinity ρ u
  density_singular : densityBlowsUp T ρ
  center_gradient : centerVelocityGradient T θ u
  speed_singular : speedBlowsUp T u
  smooth_away : ∀ x : Point, x ≠ 0 → ∃ s : Set SpaceTime, IsOpen s ∧ (T, x) ∈ s ∧
    ContDiffOn ℝ ∞ ρ s ∧ ContDiffOn ℝ ∞ u s

/-- Exact target of the formalization. -/
def MainClaim : Prop :=
  ∃ θ ∈ parameterInterval, ∀ ρInfinity > 0, Nonempty (Implosion θ ρInfinity)

end

end RadialImplosion
