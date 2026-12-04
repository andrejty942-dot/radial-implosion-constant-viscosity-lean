import ConstantViscosity.CenterJacobianCheck
import ConstantViscosity.TailJacobianCheck
import ConstantViscosity.StepJacobian

open RadialImplosion
open RadialImplosion.Numeric hiding State

namespace ConstantViscosity

theorem centerArcSteps_jacobian : ArcStepBounds (canonicalArc .center centerInput) centerTransport :=
  arcStepBounds_of_jacobians .center centerInput centerTransport 14
    (checkMeshUsing_sound .center (by decide) centerJacobians_checked)

theorem tailArcSteps_jacobian (input : Parameter → State) :
    ArcStepBounds (canonicalArc .tail input) tailTransport :=
  arcStepBounds_of_jacobians .tail input tailTransport 14
    (checkMeshUsing_sound .tail (by decide) tailJacobians_checked)

end ConstantViscosity
