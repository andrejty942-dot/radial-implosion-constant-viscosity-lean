module

public import RadialImplosion.ProfileState
public import RadialImplosion.ODEGluing
public import RadialImplosion.MatchedProfile
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace RadialImplosion

variable [ProfileNormalization]

/-- A smooth extension of a closed-interval trajectory has the certified
pointwise derivative at each endpoint as well as in the interior. -/
theorem exists_smooth_ode_extension_Icc {a b : ℝ} (hab : a < b)
    {Y : ℝ → Fin 3 → ℝ} {F : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hY : ContDiffOn ℝ ∞ Y (Icc a b))
    (hODE : ∀ t ∈ Icc a b, HasDerivWithinAt Y (F t (Y t)) (Icc a b) t) :
    ∃ Z : ℝ → Fin 3 → ℝ, ContDiff ℝ ∞ Z ∧ EqOn Z Y (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivAt Z (F t (Z t)) t := by
  classical
  have h (i : Fin 3) := exists_contDiff_extension_Icc_via_openai hab (contDiffOn_pi.mp hY i)
  choose g hg he using h
  let Z (t : ℝ) (i : Fin 3) := g i t
  have hZ : ContDiff ℝ ∞ Z := contDiff_pi.mpr hg
  have heq : EqOn Z Y (Icc a b) := fun _ ht => funext fun i => he i ht
  refine ⟨Z, hZ, heq, ?_⟩
  intro t ht
  have h₁ : HasDerivWithinAt Z (F t (Z t)) (Icc a b) t := by
    rw [heq ht]
    exact (hODE t ht).congr_of_mem (fun _ hu => heq hu) ht
  have h₂ : DifferentiableAt ℝ Z t := hZ.differentiable (by simp) t
  have h₂' := h₂.hasDerivAt
  exact h₂'.congr_deriv
    ((h₂'.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)).symm.trans
      (h₁.derivWithin (uniqueDiffOn_Icc hab t ht)))

theorem exists_smooth_ode_extension_Iic {b : ℝ}
    {Y : ℝ → Fin 3 → ℝ} {F : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hY : ContDiffOn ℝ ∞ Y (Iic b))
    (hODE : ∀ t ∈ Iic b, HasDerivWithinAt Y (F t (Y t)) (Iic b) t) :
    ∃ Z : ℝ → Fin 3 → ℝ, EqOn Z Y (Iic b) ∧
      (∀ t ∈ Iic b, ContDiffAt ℝ ∞ Z t) ∧
      ∀ t ∈ Iic b, HasDerivAt Z (F t (Z t)) t := by
  obtain ⟨G, hG, he, hd⟩ := exists_smooth_ode_extension_Icc (show b - 1 < b by linarith)
    (hY.mono Icc_subset_Iic_self) (fun t ht => (hODE t ht.2).mono Icc_subset_Iic_self)
  let Z (t : ℝ) := if t ≤ b then Y t else G t
  have hZ : EqOn Z Y (Iic b) := fun _ ht => ite_eq_left ht
  have hnear : G =ᶠ[𝓝 b] Z := by
    filter_upwards [eventually_gt_nhds (show b - 1 < b by linarith)] with t ht
    by_cases ht' : t ≤ b
    · exact (he ⟨ht.le, ht'⟩).trans (hZ ht').symm
    · exact (ite_eq_right ht').symm
  refine ⟨Z, hZ, ?_, ?_⟩
  · intro t ht
    rcases lt_or_eq_of_le (show t ≤ b from ht) with h | h
    · exact ((hY t ht).contDiffAt (Iic_mem_nhds h)).congr_of_eventuallyEq
        ((eventually_lt_nhds h).mono fun _ hu => hZ hu.le)
    · subst t
      exact hG.contDiffAt.congr_of_eventuallyEq hnear.symm
  · intro t ht
    rcases lt_or_eq_of_le (show t ≤ b from ht) with h | h
    · rw [hZ ht]
      exact ((hODE t ht).hasDerivAt (Iic_mem_nhds h)).congr_of_eventuallyEq
        ((eventually_lt_nhds h).mono fun _ hu => hZ hu.le)
    · subst t
      have hb : b ∈ Icc (b - 1) b := ⟨by linarith, le_rfl⟩
      have heq : G b = Z b := hnear.self_of_nhds
      rw [← heq]
      exact (hd b hb).congr_of_eventuallyEq hnear.symm

/-- A regular profile branch with pointwise derivatives also at the
endpoints of its indicated domain. -/
structure RegularProfileOn (θ : ℝ) (D : Set ℝ) where
  R : ℝ → ℝ
  V : ℝ → ℝ
  R_smooth : ∀ r ∈ D, ContDiffAt ℝ ∞ R r
  V_smooth : ∀ r ∈ D, ContDiffAt ℝ ∞ V r
  R_pos : ∀ r ∈ D, 0 < R r
  transport_ne : ∀ r ∈ D, b θ + V r / r ≠ 0
  mass : ∀ r ∈ D, normalizedMassResidual θ R V r = 0
  momentum : ∀ r ∈ D, normalizedMomentumResidual θ R V r = 0

def RegularProfileOn.mono {θ : ℝ} {D E : Set ℝ} (P : RegularProfileOn θ D)
    (he : E ⊆ D) : RegularProfileOn θ E :=
  ⟨P.R, P.V, fun r hr => P.R_smooth r (he hr), fun r hr => P.V_smooth r (he hr),
    fun r hr => P.R_pos r (he hr), fun r hr => P.transport_ne r (he hr),
    fun r hr => P.mass r (he hr), fun r hr => P.momentum r (he hr)⟩

private theorem profile_residuals_congr {θ r : ℝ} {R V A B : ℝ → ℝ}
    (hR : R =ᶠ[𝓝 r] A) (hV : V =ᶠ[𝓝 r] B) :
    normalizedMassResidual θ R V r = normalizedMassResidual θ A B r ∧
      normalizedMomentumResidual θ R V r = normalizedMomentumResidual θ A B r := by
  have hv' : deriv V =ᶠ[𝓝 r] deriv B := hV.eventuallyEq_nhds.mono fun _ h => h.deriv_eq
  simp only [normalizedMassResidual, normalizedMomentumResidual, profileViscosity,
    hR.self_of_nhds, hV.self_of_nhds, hR.deriv_eq, hV.deriv_eq, hv'.deriv_eq, and_self]

theorem profile_residuals_continuousAt {θ r : ℝ} {R V : ℝ → ℝ}
    (hr : 0 < r) (hpos : 0 < R r) (hR : ContDiffAt ℝ ∞ R r) (hV : ContDiffAt ℝ ∞ V r) :
    ContinuousAt (normalizedMassResidual θ R V) r ∧ ContinuousAt (normalizedMomentumResidual θ R V) r := by
  have h₁ := hR.continuousAt
  have h₂ := hV.continuousAt
  have h₃ := (hR.derivWithin (m := ∞) (by simp)).continuousAt
  have h₄ := (hV.derivWithin (m := ∞) (by simp)).continuousAt
  have h₅ := ((hV.derivWithin (m := ∞) (by simp)).derivWithin (m := ∞) (by simp)).continuousAt
  have hpow (p : ℝ) : ContinuousAt (fun t => (R t) ^ p) r := h₁.rpow_const (.inl hpos.ne')
  have hr' : r ≠ 0 := hr.ne'
  have hR' : R r ≠ 0 := hpos.ne'
  have htransport : ContinuousAt (fun t => b θ * t + V t) r :=
    (continuousAt_id.const_mul (b θ)).add h₂
  have hq : ContinuousAt (fun t => 2 * V t / t) r := (h₂.const_mul 2).div continuousAt_id hr'
  have hmass : ContinuousAt (fun t => (b θ * t + V t) * deriv R t +
      R t * (a θ + deriv V t + 2 * V t / t)) r :=
    (htransport.mul h₃).add (h₁.mul ((continuousAt_const.add h₄).add hq))
  have hW : ContinuousAt (fun t => 2 * deriv V t / t) r := (h₄.const_mul 2).div continuousAt_id hr'
  have hV2 : ContinuousAt (fun t => 2 * V t / t ^ (2 : ℕ)) r :=
    (h₂.const_mul 2).div (continuousAt_id.pow 2) (pow_ne_zero _ hr')
  have hcross : ContinuousAt (fun t => θ * deriv R t / R t * deriv V t) r :=
    ((h₃.const_mul θ).div h₁ hR').mul h₄
  have hvis : ContinuousAt (profileViscosity θ R V) r :=
    ((hpow (θ - 1)).const_mul 2).mul (((h₅.add hW).sub hV2).add hcross)
  exact ⟨hmass, (((h₂.const_mul (1 - b θ)).add (htransport.mul h₄)).add
    ((hpow (gamma - 2)).mul h₃)).sub (hvis.const_mul epsilon)⟩

/-- Join two regular branches across an interior point of a positive-radius
domain. The outer endpoints inherit the smoothness of their own branches. -/
theorem glue_regular_profiles_on {θ c : ℝ} {D : Set ℝ} (hθ : θ ∈ parameterInterval)
    (hDc : D ∈ 𝓝 c) (hD : UniqueDiffOn ℝ D) (hposD : D ⊆ Ioi 0)
    (left : RegularProfileOn θ (D ∩ Iic c)) (right : RegularProfileOn θ (D ∩ Ici c))
    (hmatch : profileState left.R left.V c = profileState right.R right.V c) :
    ∃ P : RegularProfileOn θ D, EqOn P.R left.R (Iic c) ∧ EqOn P.V left.V (Iic c) ∧
      EqOn P.R right.R (D ∩ Ici c) ∧ EqOn P.V right.V (D ∩ Ici c) := by
  have hode {D : Set ℝ} (P : RegularProfileOn θ D) {r : ℝ} (hr : r ∈ D) (hr0 : 0 < r) :=
    profileState_hasDerivAt hθ hr0 (P.R_pos r hr) (P.transport_ne r hr)
      ((P.R_smooth r hr).differentiableAt (by simp)) ((P.V_smooth r hr).differentiableAt (by simp))
      (((P.V_smooth r hr).derivWithin (m := ∞) (by simp)).differentiableAt (by simp))
      (P.mass r hr) (P.momentum r hr)
  have hfield {D : Set ℝ} (P : RegularProfileOn θ D) {r : ℝ} (hr : r ∈ D) (hr0 : 0 < r) :
      ContDiffAt ℝ ∞ (Function.uncurry (profileStateField θ)) (r, profileState P.R P.V r) := by
    apply profileStateField_contDiffAt hθ hr0
    have he : profileState P.R P.V r 0 / 16 = P.V r / r := by simp [profileState]
    rw [he]
    exact P.transport_ne r hr
  obtain ⟨Y, hYₗ, hYᵣ, hYC, _⟩ := exists_smooth_solution_across_cut (D := D) hD hmatch
    (fun _ hr => (hode left hr (hposD hr.1)).hasDerivWithinAt)
    (fun _ hr => (hode right hr (hposD hr.1)).hasDerivWithinAt)
    (fun _ hr => hfield left hr (hposD hr.1)) (fun _ hr => hfield right hr (hposD hr.1))
  let R (r : ℝ) := if r ≤ c then left.R r else right.R r
  let V (r : ℝ) := if r ≤ c then left.V r else right.V r
  have hRL : EqOn R left.R (Iic c) := fun _ hr => ite_eq_left hr
  have hVL : EqOn V left.V (Iic c) := fun _ hr => ite_eq_left hr
  have hrec {r : ℝ} (hr : 0 < r) {A B : ℝ → ℝ} (hA : 0 < A r)
      (he : Y r = profileState A B r) :
      Real.exp (Y r 2 / 4) = A r ∧ r * (Y r 0 / 16) = B r := by
    rw [he]
    constructor
    · change Real.exp (4 * Real.log (A r) / 4) = A r
      rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), Real.exp_log hA]
    · change r * (16 * (B r / r) / 16) = B r
      rw [mul_div_cancel_left₀ _ (by norm_num : (16 : ℝ) ≠ 0), mul_div_cancel₀ _ hr.ne']
  have hleft {r : ℝ} (hr : r ∈ D ∩ Iic c) :=
    hrec (hposD hr.1) (left.R_pos r hr) (hYₗ hr)
  have hright {r : ℝ} (hr : r ∈ D ∩ Ici c) :=
    hrec (hposD hr.1) (right.R_pos r hr) (hYᵣ hr)
  have hEqRight {r : ℝ} (hr : r ∈ D ∩ Ici c) : R r = right.R r ∧ V r = right.V r := by
    rcases eq_or_lt_of_le hr.2 with h | h
    · subst r
      exact ⟨(hRL le_rfl).trans ((hleft ⟨hr.1, le_rfl⟩).1.symm.trans (hright hr).1),
        (hVL le_rfl).trans ((hleft ⟨hr.1, le_rfl⟩).2.symm.trans (hright hr).2)⟩
    · exact ⟨ite_eq_right h.not_ge, ite_eq_right h.not_ge⟩
  have hvalue (r : ℝ) (hr : r ∈ D) : Real.exp (Y r 2 / 4) = R r ∧ r * (Y r 0 / 16) = V r := by
    rcases le_total r c with h | h
    · exact ⟨(hleft ⟨hr, h⟩).1.trans (hRL h).symm, (hleft ⟨hr, h⟩).2.trans (hVL h).symm⟩
    · exact ⟨(hright ⟨hr, h⟩).1.trans (hEqRight ⟨hr, h⟩).1.symm,
        (hright ⟨hr, h⟩).2.trans (hEqRight ⟨hr, h⟩).2.symm⟩
  have hRleft {r : ℝ} (hr : r < c) : left.R =ᶠ[𝓝 r] R :=
    (eventually_lt_nhds hr).mono fun _ hu => (hRL hu.le).symm
  have hVleft {r : ℝ} (hr : r < c) : left.V =ᶠ[𝓝 r] V :=
    (eventually_lt_nhds hr).mono fun _ hu => (hVL hu.le).symm
  have hRright {r : ℝ} (hr : c < r) : right.R =ᶠ[𝓝 r] R :=
    (eventually_gt_nhds hr).mono fun _ hu => (ite_eq_right hu.not_ge).symm
  have hVright {r : ℝ} (hr : c < r) : right.V =ᶠ[𝓝 r] V :=
    (eventually_gt_nhds hr).mono fun _ hu => (ite_eq_right hu.not_ge).symm
  have hC (r : ℝ) (hr : r ∈ D) : ContDiffAt ℝ ∞ R r ∧ ContDiffAt ℝ ∞ V r := by
    rcases lt_trichotomy r c with h | h | h
    · exact ⟨(left.R_smooth r ⟨hr, h.le⟩).congr_of_eventuallyEq (hRleft h).symm,
        (left.V_smooth r ⟨hr, h.le⟩).congr_of_eventuallyEq (hVleft h).symm⟩
    · subst r
      have h₁ := (((contDiffOn_pi.mp hYC 2).div_const 4).exp).congr (fun r hr => (hvalue r hr).1.symm)
      have h₂ := (contDiffOn_id.mul ((contDiffOn_pi.mp hYC 0).div_const 16)).congr
        (fun r hr => (hvalue r hr).2.symm)
      exact ⟨(h₁ c hr).contDiffAt hDc, (h₂ c hr).contDiffAt hDc⟩
    · exact ⟨(right.R_smooth r ⟨hr, h.le⟩).congr_of_eventuallyEq (hRright h).symm,
        (right.V_smooth r ⟨hr, h.le⟩).congr_of_eventuallyEq (hVright h).symm⟩
  have hRpos (r : ℝ) (hr : r ∈ D) : 0 < R r := (hvalue r hr).1 ▸ Real.exp_pos _
  have hlt (r : ℝ) (hr : r ∈ D) (hrc : r < c) :
      normalizedMassResidual θ R V r = 0 ∧ normalizedMomentumResidual θ R V r = 0 := by
    obtain ⟨hm, hp⟩ := profile_residuals_congr (hRleft hrc).symm (hVleft hrc).symm
    exact ⟨hm.trans (left.mass r ⟨hr, hrc.le⟩), hp.trans (left.momentum r ⟨hr, hrc.le⟩)⟩
  have hres (r : ℝ) (hr : r ∈ D) : normalizedMassResidual θ R V r = 0 ∧
      normalizedMomentumResidual θ R V r = 0 := by
    rcases lt_trichotomy r c with h | h | h
    · exact hlt r hr h
    · subst r
      obtain ⟨hm, hp⟩ := profile_residuals_continuousAt (hposD hr) (hRpos c hr) (hC c hr).1 (hC c hr).2
      have hev : ∀ᶠ u in 𝓝[<] c, u ∈ D ∧ u < c := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds hDc, self_mem_nhdsWithin]
          with u hu hu' using ⟨hu, hu'⟩
      exact ⟨tendsto_nhds_unique hm.continuousWithinAt
          (tendsto_const_nhds.congr' (hev.mono fun u hu => (hlt u hu.1 hu.2).1.symm)),
        tendsto_nhds_unique hp.continuousWithinAt
          (tendsto_const_nhds.congr' (hev.mono fun u hu => (hlt u hu.1 hu.2).2.symm))⟩
    · obtain ⟨hm, hp⟩ := profile_residuals_congr (hRright h).symm (hVright h).symm
      exact ⟨hm.trans (right.mass r ⟨hr, h.le⟩), hp.trans (right.momentum r ⟨hr, h.le⟩)⟩
  refine ⟨⟨R, V, fun r hr => (hC r hr).1, fun r hr => (hC r hr).2, hRpos, ?_,
    fun r hr => (hres r hr).1, fun r hr => (hres r hr).2⟩,
    hRL, hVL, fun _ hr => (hEqRight hr).1, fun _ hr => (hEqRight hr).2⟩
  intro r hr
  rcases le_total r c with h | h
  · rw [hVL h]
    exact left.transport_ne r ⟨hr, h⟩
  · rw [(hEqRight ⟨hr, h⟩).2]
    exact right.transport_ne r ⟨hr, h⟩

/-- Matching the three shooting coordinates gives a regular profile on
every positive radius. -/
theorem glue_regular_profiles {θ c : ℝ} (hθ : θ ∈ parameterInterval) (hc : 0 < c)
    (left : RegularProfileOn θ (Ioc 0 c)) (right : RegularProfileOn θ (Ici c))
    (hmatch : profileState left.R left.V c = profileState right.R right.V c) :
    ∃ R V : ℝ → ℝ, EqOn R left.R (Icc 0 c) ∧ EqOn V left.V (Icc 0 c) ∧
      EqOn R right.R (Ici c) ∧ EqOn V right.V (Ici c) ∧
      ContDiffOn ℝ ∞ R (Ioi 0) ∧ ContDiffOn ℝ ∞ V (Ioi 0) ∧
      (∀ r > 0, 0 < R r) ∧
      (∀ r > 0, normalizedMassResidual θ R V r = 0 ∧ normalizedMomentumResidual θ R V r = 0) := by
  obtain ⟨P, hRL, hVL, hRR, hVR⟩ := glue_regular_profiles_on hθ (Ioi_mem_nhds hc)
    (uniqueDiffOn_Ioi 0) Subset.rfl left (right.mono inter_subset_right) hmatch
  exact ⟨P.R, P.V, fun _ hr => hRL hr.2, fun _ hr => hVL hr.2, fun _ hr => hRR ⟨hc.trans_le hr, hr⟩,
    fun _ hr => hVR ⟨hc.trans_le hr, hr⟩, fun r hr => (P.R_smooth r hr).contDiffWithinAt,
    fun r hr => (P.V_smooth r hr).contDiffWithinAt, P.R_pos, fun r hr => ⟨P.mass r hr, P.momentum r hr⟩⟩

/-- Glue the regular branches while preserving the central density and the
tail speed profile used by the physical-space construction. -/
theorem exists_matchedProfile_of_regular_branches {θ c η : ℝ} (hθ : θ ∈ parameterInterval)
    (hc : 0 < c) (hη : 0 < η) (hηc : η ≤ c)
    (left : RegularProfileOn θ (Ioc 0 c)) (right : RegularProfileOn θ (Ici c))
    (hmatch : profileState left.R left.V c = profileState right.R right.V c)
    {R₀ V₀ φ ψ : ℝ → ℝ} (hR₀ : ContDiffAt ℝ ∞ R₀ 0) (hV₀ : ContDiffAt ℝ ∞ V₀ 0)
    (hRpos : 0 < left.R 0)
    (hRparity : ∀ r ∈ Ico (0 : ℝ) η, left.R r = R₀ (r ^ 2))
    (hVparity : ∀ r ∈ Ico (0 : ℝ) η, left.V r = r * V₀ (r ^ 2))
    (hRcont : ContinuousOn left.R (Icc 0 c)) (hVcont : ContinuousOn left.V (Icc 0 c))
    (hφ : ContDiffOn ℝ ∞ φ (Icc 0 (c ^ (-(b θ)⁻¹))))
    (hψ : ContDiffOn ℝ ∞ ψ (Icc 0 (c ^ (-(b θ)⁻¹))))
    (hφpos : 0 < φ 0) (hψne : ψ 0 ≠ 0)
    (hRtail : ∀ r > c, right.R r = r ^ (-beta θ) * φ (r ^ (-(b θ)⁻¹)))
    (hVtail : ∀ r > c, right.V r = r ^ (-sigma θ) * ψ (r ^ (-(b θ)⁻¹))) :
    ∃ p : MatchedProfile θ, p.R 0 = left.R 0 ∧ p.ψ = ψ := by
  obtain ⟨R, V, hRleft, hVleft, hRright, hVright, hR, hV, hpos, heq⟩ :=
    glue_regular_profiles hθ hc left right hmatch
  refine ⟨{
    R := R, V := V, R₀ := R₀, V₀ := V₀, φ := φ, ψ := ψ, η := η, L := c
    η_pos := hη, L_pos := hc, R_smooth := hR, V_smooth := hV
    R₀_smooth := hR₀, V₀_smooth := hV₀
    R_even := fun r hr => (hRleft ⟨hr.1, hr.2.le.trans hηc⟩).trans (hRparity r hr)
    V_odd := fun r hr => (hVleft ⟨hr.1, hr.2.le.trans hηc⟩).trans (hVparity r hr)
    R_pos := ?_
    mass := fun r hr => (heq r hr).1
    momentum := fun r hr => (heq r hr).2
    R_cont := hRcont.congr hRleft, V_cont := hVcont.congr hVleft
    φ_smooth := hφ, ψ_smooth := hψ, φ_pos := hφpos, ψ_ne := hψne
    R_tail := fun r hr => (hRright hr.le).trans (hRtail r hr)
    V_tail := fun r hr => (hVright hr.le).trans (hVtail r hr) },
    hRleft ⟨le_rfl, hc.le⟩, rfl⟩
  intro r hr
  rcases eq_or_lt_of_le hr with h0 | h0
  · subst r
    rw [hRleft ⟨le_rfl, hc.le⟩]
    exact hRpos
  · exact hpos r h0

/-- The matched regular branches give a profile on the whole half-line. -/
theorem matchedProfile_of_regular_branches {θ c η : ℝ} (hθ : θ ∈ parameterInterval)
    (hc : 0 < c) (hη : 0 < η) (hηc : η ≤ c)
    (left : RegularProfileOn θ (Ioc 0 c)) (right : RegularProfileOn θ (Ici c))
    (hmatch : profileState left.R left.V c = profileState right.R right.V c)
    {R₀ V₀ φ ψ : ℝ → ℝ} (hR₀ : ContDiffAt ℝ ∞ R₀ 0) (hV₀ : ContDiffAt ℝ ∞ V₀ 0)
    (hRpos : 0 < left.R 0)
    (hRparity : ∀ r ∈ Ico (0 : ℝ) η, left.R r = R₀ (r ^ 2))
    (hVparity : ∀ r ∈ Ico (0 : ℝ) η, left.V r = r * V₀ (r ^ 2))
    (hRcont : ContinuousOn left.R (Icc 0 c)) (hVcont : ContinuousOn left.V (Icc 0 c))
    (hφ : ContDiffOn ℝ ∞ φ (Icc 0 (c ^ (-(b θ)⁻¹))))
    (hψ : ContDiffOn ℝ ∞ ψ (Icc 0 (c ^ (-(b θ)⁻¹))))
    (hφpos : 0 < φ 0) (hψne : ψ 0 ≠ 0)
    (hRtail : ∀ r > c, right.R r = r ^ (-beta θ) * φ (r ^ (-(b θ)⁻¹)))
    (hVtail : ∀ r > c, right.V r = r ^ (-sigma θ) * ψ (r ^ (-(b θ)⁻¹))) :
    Nonempty (MatchedProfile θ) := by
  obtain ⟨p, _, _⟩ := exists_matchedProfile_of_regular_branches hθ hc hη hηc left right
    hmatch hR₀ hV₀ hRpos hRparity hVparity hRcont hVcont hφ hψ hφpos hψne hRtail hVtail
  exact ⟨p⟩

end RadialImplosion
