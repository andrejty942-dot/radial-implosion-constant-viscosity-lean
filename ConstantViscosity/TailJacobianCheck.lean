import ConstantViscosity.StepJacobianData
import ConstantViscosity.StepChecks

open RadialImplosion.Numeric

namespace ConstantViscosity

set_option maxHeartbeats 0 in
theorem tailJacobians_checked : checkMeshUsing .tail
    (fun i => checkStepJacobian .tail i (tailTransport.row i) 14) = true := by
  decide +native

end ConstantViscosity
