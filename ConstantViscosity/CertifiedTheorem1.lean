import ConstantViscosity.JacobianArcBounds
import ConstantViscosity.Theorem1Certificate

open RadialImplosion

namespace ConstantViscosity

theorem exists_certified_matched_input :
    ∃ ν : ProfileNormalization, Nonempty (MatchedInput ν) :=
  exists_matched_input_of_certified_arcs centerArcSteps_jacobian tailArcSteps_jacobian

/-- Theorem 1 of the constant-viscosity v2 preprint. -/
theorem theorem1 : theorem1Statement := by
  obtain ⟨ν, ⟨p⟩⟩ := exists_certified_matched_input
  exact theorem1_of_matched_input p

end ConstantViscosity
