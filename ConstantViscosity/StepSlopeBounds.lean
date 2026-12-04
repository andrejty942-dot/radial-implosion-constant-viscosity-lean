import ConstantViscosity.StepSlopeData
import ConstantViscosity.StepFieldBounds

open LeanCert.Core RadialImplosion RadialImplosion.Numeric Set
open scoped NNReal

namespace ConstantViscosity

theorem step_field_lipschitz_bounds (k : ArcKind) (i : Fin k.count) : StepFieldBounds k i := by
  obtain ⟨C, hC, hlt⟩ := stepSlopeCertificate_some k i
  obtain ⟨L, B, hL, _, hLip, hPert⟩ := stepSlope_lipschitz k i hC
  refine ⟨L, B, ?_, hLip, hPert⟩
  change (L : ℝ) < 1
  rw [hL]
  exact_mod_cast hlt

end ConstantViscosity
