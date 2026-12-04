module

public import RadialImplosion.CoreTail
import RadialImplosion.OpenAI.GenericEndpointExtension
import Mathlib.Tactic

@[expose] public section

open Set
open scoped ContDiff

namespace RadialImplosion

variable [ProfileNormalization]

theorem exists_contDiff_extension_Icc_via_openai {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ EqOn g f (Icc a b) := by
  let d := b - a
  have hd : 0 < d := sub_pos.mpr hab
  let u (z : ℝ × ℝ) := a + (z.1 + 1) * d / 2
  let v (t : ℝ) : ℝ × ℝ := (2 * (t - a) / d - 1, 0)
  let F := f ∘ u
  have hu : ContDiff ℝ ∞ u := by
    unfold u
    fun_prop
  have hv : ContDiff ℝ ∞ v := by
    unfold v
    fun_prop
  have hMaps : MapsTo u (NavierStokes.GenericEndpointExtension.closedStrip : Set (ℝ × ℝ)) (Icc a b) := by
    intro z hz
    have h0 := mul_nonneg (show 0 ≤ z.1 + 1 by linarith [hz.1.1]) hd.le
    have h1 := mul_le_mul_of_nonneg_right (show z.1 + 1 ≤ 2 by linarith [hz.1.2]) hd.le
    change a ≤ a + (z.1 + 1) * d / 2 ∧ a + (z.1 + 1) * d / 2 ≤ b
    constructor <;> dsimp [d] at * <;> linarith
  have hF : ContDiffOn ℝ ∞ F NavierStokes.GenericEndpointExtension.closedStrip :=
    hf.comp hu.contDiffOn hMaps
  refine ⟨NavierStokes.GenericEndpointExtension.closedStripExtension F hF ∘ v,
    (NavierStokes.GenericEndpointExtension.closedStripExtension_contDiff hF).comp hv, ?_⟩
  intro t ht
  have ht0 : a ≤ t := ht.1
  have ht1 : t ≤ b := ht.2
  have hvMem : v t ∈ (NavierStokes.GenericEndpointExtension.closedStrip : Set (ℝ × ℝ)) := by
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · change -1 ≤ 2 * (t - a) / d - 1
      linarith [div_nonneg (by linarith : 0 ≤ 2 * (t - a)) hd.le]
    · change 2 * (t - a) / d - 1 ≤ 1
      have hdiv : 2 * (t - a) / d ≤ 2 := (div_le_iff₀ hd).mpr (by dsimp [d]; linarith)
      linarith
  have huv : u (v t) = t := by
    change a + (2 * (t - a) / d - 1 + 1) * d / 2 = t
    field_simp [hd.ne']; ring
  simpa only [Function.comp_apply, F, huv] using
    NavierStokes.GenericEndpointExtension.closedStripExtension_eq hF hvMem

/-- One-sided smoothness of the scalar tail on its closed interval gives local
smooth continuation through the collapse time at each point of positive radius. -/
theorem core_extends_of_one_sided_tail {T θ cutoff : ℝ} {R V φ ψ : ℝ → ℝ}
    (hθ : θ ∈ parameterInterval) (hc : 0 < cutoff)
    (hφ : ContDiffOn ℝ ∞ φ (Icc 0 (cutoff ^ (-(b θ)⁻¹))))
    (hψ : ContDiffOn ℝ ∞ ψ (Icc 0 (cutoff ^ (-(b θ)⁻¹))))
    (hR : ∀ z > cutoff, R z = z ^ (-beta θ) * φ (z ^ (-(b θ)⁻¹)))
    (hV : ∀ z > cutoff, V z = z ^ (-sigma θ) * ψ (z ^ (-(b θ)⁻¹)))
    {x : Point} (hx : x ≠ 0) :
    ∃ U : Set SpaceTime, IsOpen U ∧ (T, x) ∈ U ∧ ∃ ρ : ScalarField, ∃ u : VectorField,
      ContDiffOn ℝ ∞ ρ U ∧ ContDiffOn ℝ ∞ u U ∧
      ∀ z ∈ U, z.1 < T → ρ z = coreDensity T θ R z ∧ u z = coreVelocity T θ V z := by
  let p := -(b θ)⁻¹
  have hp : p < 0 := neg_lt_zero.mpr (inv_pos.mpr (by linarith [(scale_bounds hθ).2.2.1]))
  have hh : (0 : ℝ) < cutoff ^ p := Real.rpow_pos_of_pos hc _
  obtain ⟨F, hF, heF⟩ := exists_contDiff_extension_Icc_via_openai hh hφ
  obtain ⟨G, hG, heG⟩ := exists_contDiff_extension_Icc_via_openai hh hψ
  have hmem (z : ℝ) (hz : cutoff < z) : z ^ p ∈ Icc 0 (cutoff ^ p) :=
    ⟨Real.rpow_nonneg (hc.trans hz).le _,
      (Real.rpow_le_rpow_iff_of_neg (hc.trans hz) hc hp).mpr hz.le⟩
  apply core_extends_of_smooth_tail hθ hc isOpen_univ (mem_univ 0)
    (φ := F) (ψ := G) hF.contDiffOn hG.contDiffOn _ _ hx
  · intro z hz
    rw [hR z hz, heF (hmem z hz)]
  · intro z hz
    rw [hV z hz, heG (hmem z hz)]

end RadialImplosion
