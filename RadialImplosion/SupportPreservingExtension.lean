module

public import RadialImplosion.Statement
import RadialImplosion.OpenAI.GenericEndpointExtension

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace RadialImplosion

open NavierStokes.GenericEndpointExtension

/-- Extend the force by its left time jets. At a spatial point where the force
vanishes throughout the past, each coefficient of the Borel series vanishes. -/
theorem exists_force_extension_preserving_support {T δ : ℝ} {g : VectorField}
    {K : Set Point} (hδ : 0 < δ)
    (hs : ContDiffOn ℝ ∞ g (Ioo (T - δ) (T + δ) ×ˢ (univ : Set Point)))
    (hz : ∀ t ∈ Ioo (T - δ) T, ∀ x ∉ K, g (t, x) = 0) :
    ∃ f : VectorField,
      (∀ z : SpaceTime, z.1 < T → f z = g z) ∧
      ContDiffOn ℝ ∞ f (Ioo (T - δ / 4) (T + δ / 4) ×ˢ (univ : Set Point)) ∧
      (∀ z : SpaceTime, T ≤ z.1 → z.2 ∉ K → f z = 0) := by
  let F : SpaceTime → Point := fun z => g (T + (z.1 - 1) * (δ / 4), z.2)
  have hF : ContDiffOn ℝ ∞ F closedStrip := by
    refine hs.comp (show ContDiffOn ℝ ∞
      (fun z : SpaceTime => (T + (z.1 - 1) * (δ / 4), z.2)) closedStrip by
        exact (show ContDiff ℝ ∞
          (fun z : SpaceTime => (T + (z.1 - 1) * (δ / 4), z.2)) by fun_prop).contDiffOn) ?_
    rintro ⟨s, x⟩ ⟨ht, _⟩
    exact ⟨⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, mem_univ x⟩
  let G : VectorField := fun z => upperClosed F hF (1 + (z.1 - T) / (δ / 4), z.2)
  have hG : ContDiff ℝ ∞ G :=
    (upperClosed_contDiff hF).comp (by fun_prop)
  have heq (z : SpaceTime) (hlo : T - δ / 4 < z.1) (hhi : z.1 ≤ T) : G z = g z := by
    have hd : 0 < δ / 4 := by positivity
    have hlo' : -1 / 2 ≤ 1 + (z.1 - T) / (δ / 4) := by
      have hh := (lt_div_iff₀ hd).2 (show -(1 : ℝ) * (δ / 4) < z.1 - T by linarith)
      linarith
    have hhi' : 1 + (z.1 - T) / (δ / 4) ≤ 1 := by
      linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hhi) hd.le]
    dsimp only [G]
    rw [upperClosed_eq hF hlo' hhi']
    have ht : T + (1 + (z.1 - T) / (δ / 4) - 1) * (δ / 4) = z.1 := by
      calc
        _ = T + (z.1 - T) / (δ / 4) * (δ / 4) := by ring
        _ = z.1 := by rw [div_mul_cancel₀ _ hd.ne']; ring
    simp only [F, ht]
  refine ⟨fun z => if z.1 < T then g z else G z, fun z ht => ite_eq_left ht, ?_, ?_⟩
  · apply hG.contDiffOn.congr
    intro z hz'
    split_ifs with ht
    · exact (heq z hz'.1.1 ht.le).symm
    · rfl
  · intro z ht hx
    simp only [ite_eq_right (not_lt_of_ge ht)]
    change upperClosed F hF (1 + (z.1 - T) / (δ / 4), z.2) = 0
    refine upperClosed_zero hF ?_ _
    have hFc : ContinuousOn (fun s : ℝ => F (s, z.2)) (Icc (-1) 1) :=
      hF.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs, mem_univ z.2⟩)
    have he : EqOn (fun s : ℝ => F (s, z.2)) (fun _ => 0) (Ioo (-1) 1) := by
      intro s hs
      exact hz _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ _ hx
    have hclosure : Icc (-1 : ℝ) 1 ⊆ closure (Ioo (-1 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact he.of_subset_closure hFc continuousOn_const Ioo_subset_Icc_self hclosure

end RadialImplosion
