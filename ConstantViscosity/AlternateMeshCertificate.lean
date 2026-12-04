import ConstantViscosity.AlternateShooting
import ConstantViscosity.AlternateMeshChecks
import ConstantViscosity.StepJacobian

open Metric RadialImplosion RadialImplosion.Numeric Set

namespace ConstantViscosity

/-- The second numerical run of Section 3, with 896 center steps, 4608
far-field steps and Taylor order twelve on both arcs. -/
theorem exists_published_v2_alternate_match :
    ∃ w : Parameter → TailFunctions, ClosedTailProfiles w ∧
      let F : AlternateMatchPoint → AlternateMatchPoint :=
        matchResidual (canonicalArc .alternateCenter centerInput)
          (canonicalArc .alternateTail (fun p => exactTailInput p (w p)))
          terminalMap referenceParameter
      let D := closedBall (0 : AlternateMatchPoint) matchingRadius
      ContinuousOn F D ∧
      (∀ U ∈ D, ‖alternateMatchingEquiv.symm (F U - alternateMatchingEquiv U)‖ < 1.118e-9) ∧
      ∃ U ∈ D, F U = 0 ∧ alternateShootingIntervals (referenceParameter + U.1) :=
  alternate_shooting_of_step_bounds
    (arcStepBounds_of_jacobians .alternateCenter centerInput alternateCenterTransport 12
      (checkMeshUsing_sound .alternateCenter (by decide) alternateCenterMesh_checked))
    (fun input => arcStepBounds_of_jacobians .alternateTail input alternateTailTransport 12
      (checkMeshUsing_sound .alternateTail (by decide) alternateTailMesh_checked))

end ConstantViscosity
