import ConstantViscosity.StepJacobianData
import ConstantViscosity.StepChecks

open RadialImplosion.Numeric

namespace ConstantViscosity

set_option maxHeartbeats 0 in
theorem centerJacobians_checked : checkMeshUsing .center
    (fun i => checkStepJacobian .center i (centerTransport.row i) 14) = true := by
  decide +native

end ConstantViscosity
