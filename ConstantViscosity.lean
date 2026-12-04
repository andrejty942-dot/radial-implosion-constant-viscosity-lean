import ConstantViscosity.PublishedV2
import Lean.Util.CollectAxioms
import Mathlib.Util.AssertNoSorry

open Lean Elab.Command

namespace ConstantViscosity

private def mainTheorems : Array Name := #[
  ``ConstantViscosity.theorem1,
  ``ConstantViscosity.theorem2,
  ``ConstantViscosity.theorem1_physical,
  ``ConstantViscosity.theorem2_physical,
  ``ConstantViscosity.theorem2_annulus,
  ``ConstantViscosity.theorem2_physical_annulus,
  ``ConstantViscosity.theorem1_with_positive_trace,
  ``ConstantViscosity.theorem1_physical_with_positive_trace
]

private def auditedDeclarations : Array Name := mainTheorems ++ #[
  ``ConstantViscosity.MatchedInput.center_taylor_remainders,
  ``ConstantViscosity.centerChartRemainder_value_and_derivative,
  ``ConstantViscosity.exists_certified_tail_parameter_smooth,
  ``ConstantViscosity.transportDenominator_pos,
  ``ConstantViscosity.published_v2_step_derivative_bounds,
  ``ConstantViscosity.published_v2_step_taylor,
  ``ConstantViscosity.publishedSchurDeterminant_zero_not_mem,
  ``ConstantViscosity.residual_finite_increments_on_ball,
  ``ConstantViscosity.exists_published_v2_shooting_match,
  ``ConstantViscosity.annular_localization,
  ``ConstantViscosity.tail_start_defect_secants,
  ``ConstantViscosity.stepJacobianDefect_sound,
  ``ConstantViscosity.exists_published_v2_alternate_match,
  ``ConstantViscosity.center_parameter_bounds_strict,
  ``ConstantViscosity.center_inverse_norm_bound,
  ``ConstantViscosity.center_resolvent_norm_bound,
  ``ConstantViscosity.annular_localization_scaling
]

-- Full kernel names from the audited proof, including private native witnesses.
private def allowedAxioms : Array String := #[
  "Classical.choice",
  "ConstantViscosity.TailSecantVerification.directionBox_exp_bounds._native.decide.ax_1_1",
  "ConstantViscosity.TailSecantVerification.shiftedParameter_exp_bounds._native.decide.ax_1_1",
  "ConstantViscosity.TailSecantVerification.shiftedParameter_exp_bounds._native.decide.ax_1_2",
  "ConstantViscosity.TailSecantVerification.shiftedParameter_exp_bounds._native.decide.ax_1_3",
  "ConstantViscosity.TailSecantVerification.shiftedParameter_exp_bounds._native.decide.ax_1_4",
  "ConstantViscosity.TailSecantVerification.shiftedParameter_exp_bounds._native.decide.ax_1_5",
  "ConstantViscosity.TailSecantVerification.shiftedParameter_exp_bounds._native.decide.ax_1_6",
  "ConstantViscosity.TailSecantVerification.tailSecantBudget_checked._native.decide.ax_1_1",
  "ConstantViscosity.alternateCenterMesh_checked._native.decide.ax_1_1",
  "ConstantViscosity.alternateTailMesh_checked._native.decide.ax_1_1",
  "ConstantViscosity.alternateTransport_checked._native.decide.ax_1_1",
  "ConstantViscosity.centerJacobians_checked._native.decide.ax_1_1",
  "ConstantViscosity.grid_checked._native.decide.ax_1_1",
  "ConstantViscosity.grid_checked._native.decide.ax_1_2",
  "ConstantViscosity.grid_checked._native.decide.ax_1_3",
  "ConstantViscosity.grid_checked._native.decide.ax_1_4",
  "ConstantViscosity.tailJacobians_checked._native.decide.ax_1_1",
  "ConstantViscosity.terminalAffine_checked._native.decide.ax_1_1",
  "Quot.sound",
  "RadialImplosion.Numeric.canonicalTransport_checked._native.decide.ax_1_1",
  "_private.ConstantViscosity.AlternateShooting.0.ConstantViscosity.alternate_starts._native.decide.ax_1_1",
  "_private.ConstantViscosity.AlternateShooting.0.ConstantViscosity.alternate_terminal_checked._native.decide.ax_1_1",
  "_private.ConstantViscosity.CanonicalResidual.0.ConstantViscosity.center_reference_start._native.decide.ax_1_1",
  "_private.ConstantViscosity.CenterStartBounds.0.ConstantViscosity.centerStartBounds_checked._native.decide.ax_1_1",
  "_private.ConstantViscosity.CenterStartBounds.0.ConstantViscosity.jetDenoms_checked._native.decide.ax_1_1",
  "_private.ConstantViscosity.CenterStartBounds.0.ConstantViscosity.jetEta_holds._native.decide.ax_1_1",
  "_private.ConstantViscosity.CenterStartBounds.0.ConstantViscosity.jetEta_holds._native.decide.ax_1_2",
  "_private.ConstantViscosity.CenterStartBounds.0.ConstantViscosity.startMatZeroCols_checked._native.decide.ax_1_1",
  "_private.ConstantViscosity.ReferenceMesh.0.ConstantViscosity.referenceMesh_checked._native.decide.ax_1_1",
  "_private.ConstantViscosity.ReferenceMesh.0.ConstantViscosity.referenceMesh_checked._native.decide.ax_1_2",
  "_private.ConstantViscosity.ReferenceMesh.0.ConstantViscosity.referenceMesh_checked._native.decide.ax_1_3",
  "_private.ConstantViscosity.ReferenceMesh.0.ConstantViscosity.referenceMesh_checked._native.decide.ax_1_4",
  "_private.ConstantViscosity.StepSlopeData.0.ConstantViscosity.stepContracting_check._native.decide.ax_1_1",
  "_private.ConstantViscosity.StepSlopeData.0.ConstantViscosity.stepContracting_check._native.decide.ax_1_2",
  "_private.ConstantViscosity.StepSlopeData.0.ConstantViscosity.stepContracting_check._native.decide.ax_1_3",
  "_private.ConstantViscosity.StepSlopeData.0.ConstantViscosity.stepContracting_check._native.decide.ax_1_4",
  "_private.ConstantViscosity.TailDirectional.0.ConstantViscosity.TailStartVerification.dirOne_inv._native.decide.ax_1_1",
  "_private.ConstantViscosity.TailStartBounds.0.ConstantViscosity.TailStartVerification.tailBoxKappa_lo._native.decide.ax_1_1",
  "_private.ConstantViscosity.TailStartBounds.0.ConstantViscosity.TailStartVerification.tailBoxLogA_neg_absMax._native.decide.ax_1_1",
  "_private.ConstantViscosity.TailStartBounds.0.ConstantViscosity.TailStartVerification.tailBoxLogA_pow_absMax._native.decide.ax_1_1",
  "_private.ConstantViscosity.TailStartBounds.0.ConstantViscosity.TailStartVerification.tailBoxNu_lo._native.decide.ax_1_1",
  "_private.ConstantViscosity.TailStartBounds.0.ConstantViscosity.TailStartVerification.tailDerivative_checked._native.decide.ax_1_1",
  "_private.ConstantViscosity.TailStartBounds.0.ConstantViscosity.TailStartVerification.tailPolynomial_tube_checked._native.decide.ax_1_1",
  "_private.ConstantViscosity.TailStartBounds.0.ConstantViscosity.TailStartVerification.tailReferenceConstants_checked._native.decide.ax_1_1",
  "_private.ConstantViscosity.TailTubeBounds.0.ConstantViscosity.forcePartials_checked._native.decide.ax_1_1",
  "_private.ConstantViscosity.TubePositivity.0.ConstantViscosity.positivity_checked._native.decide.ax_1_1",
  "_private.ConstantViscosity.TubePositivity.0.ConstantViscosity.positivity_checked._native.decide.ax_1_2",
  "_private.ConstantViscosity.TubePositivity.0.ConstantViscosity.positivity_checked._native.decide.ax_1_3",
  "_private.ConstantViscosity.TubePositivity.0.ConstantViscosity.positivity_checked._native.decide.ax_1_4",
  "propext"
]

private def canonicalCertificates : Array String := #[
  "ConstantViscosity.centerJacobians_checked._native.decide.ax_1_1",
  "ConstantViscosity.tailJacobians_checked._native.decide.ax_1_1"
]

/-- Reject sorry and unapproved axioms, then report the transitive dependencies. -/
def checkPublishedAxioms (declarations : Array Name := auditedDeclarations) :
    CommandElabM Unit := do
  for decl in declarations do
    elabCommand (← `(assert_no_sorry $(mkIdent decl)))
    let dependencies := (← collectAxioms decl).map Name.toString
    for dep in dependencies do
      unless allowedAxioms.contains dep do
        throwError m!"Axiom audit: {decl} depends on unapproved axiom {dep}"
    if mainTheorems.contains decl then
      for cert in canonicalCertificates do
        unless dependencies.contains cert do
          throwError m!"Axiom audit: {decl} is missing the current certificate {cert}"
  for decl in declarations do
    elabCommand (← `(#print axioms $(mkIdent decl)))
  logInfo m!"No sorryAx or unapproved axioms in {declarations.size} audited declarations."

end ConstantViscosity

run_cmd ConstantViscosity.checkPublishedAxioms
