import ConstantViscosity.CertifiedTheorem1
import RadialImplosion.RadialForceExtension

open RadialImplosion Set

namespace ConstantViscosity

/-- Apply the general annular localization and radial force extension to the
certified profile used in Theorem 1. -/
theorem exists_certified_localization {ρInf : ℝ} (hInf : 0 < ρInf) :
    ∃ (ν : ProfileNormalization) (p : MatchedInput ν) (S : Implosion 0 ρInf),
      S.R = p.physicalR ∧ S.V = p.physicalV ∧ S.ProfileLocalization ∧
      S.HasRadialForceExtension ∧ solvesConstantMomentum S.T S.ρ S.u S.f ∧
      ∃ D : ℝ, ∀ t ∈ Ico 0 S.T, S.excessMass t = D := by
  obtain ⟨ν, ⟨p⟩⟩ := exists_certified_matched_input
  obtain ⟨S, hR, hV, hloc, _, hMass⟩ := p.localization hInf
  obtain ⟨A, hExt, hT, hρ, hu, hAR, hAV, hAMass, hInner, hOuter, _, hSupport⟩ :=
    S.exists_radial_force_extension_preserving_support
  have hAloc : A.ProfileLocalization := by
    refine ⟨hInner.trans hloc.inner_radius, hOuter.trans hloc.outer_radius, ?_, ?_,
      hSupport 1 2 hloc.force, ?_, ?_⟩
    · simpa only [hT, hρ, hu, hAR, hAV] using hloc.core
    · simpa only [hT, hρ, hu] using hloc.exterior
    · simpa only [hT, hρ, hu, hAR, hAV] using hloc.closed_core
    · simpa only [hT, hρ, hu] using hloc.closed_exterior
  exact ⟨ν, p, A, hAR.trans hR, hAV.trans hV, hAloc, hExt,
    solvesMomentum_zero_iff.mp A.momentum, by simpa only [hT, hAMass] using hMass⟩

end ConstantViscosity
