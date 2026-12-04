import ConstantViscosity.AlternateTransport
import ConstantViscosity.StepJacobianData
import ConstantViscosity.StepChecks

open RadialImplosion.Numeric

namespace ConstantViscosity

set_option maxHeartbeats 0 in
theorem alternateCenterMesh_checked : checkMeshUsing .alternateCenter
    (fun i => checkStepJacobian .alternateCenter i (alternateCenterTransport.row i) 12) = true := by
  decide +native

set_option maxHeartbeats 0 in
theorem alternateTailMesh_checked : checkMeshUsing .alternateTail
    (fun i => checkStepJacobian .alternateTail i (alternateTailTransport.row i) 12) = true := by
  decide +native

end ConstantViscosity
