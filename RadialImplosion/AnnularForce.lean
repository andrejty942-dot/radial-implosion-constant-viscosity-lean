module

public import RadialImplosion.RadialDivergence
import RadialImplosion.SupportPreservingExtension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

@[expose] public section

open scoped ContDiff Topology
open Filter Set

namespace RadialImplosion

noncomputable section

theorem timeDeriv_eq_fderiv {g : ScalarField} {z : SpaceTime} (hg : DifferentiableAt ℝ g z) :
    timeDeriv g z = fderiv ℝ g z (1, 0) := by
  exact (hg.hasFDerivAt.comp_hasDerivAt_of_eq z.1
    ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)) rfl).deriv

theorem spaceDeriv_eq_fderiv (i : Fin 3) {g : ScalarField} {z : SpaceTime}
    (hg : DifferentiableAt ℝ g z) : spaceDeriv i g z = fderiv ℝ g z (0, axis i) := by
  have hp : HasDerivAt (fun h : ℝ => z.2 + h • axis i) (axis i) 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (axis i)).const_add z.2
  exact (hg.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0 : ℝ) z.1).prodMk hp) (by simp)).deriv

theorem contDiffOn_timeDeriv {g : ScalarField} {U : Set SpaceTime} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) : ContDiffOn ℝ ∞ (timeDeriv g) U := by
  have hf : ContDiffOn ℝ ∞ (fderiv ℝ g) U := hg.fderiv_of_isOpen hU (by simp)
  exact (hf.clm_apply (contDiffOn_const (c := ((1, 0) : SpaceTime)))).congr fun z hz =>
    timeDeriv_eq_fderiv ((hg.differentiableOn (by simp) z hz).differentiableAt (hU.mem_nhds hz))

theorem contDiffOn_spaceDeriv (i : Fin 3) {g : ScalarField} {U : Set SpaceTime} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) : ContDiffOn ℝ ∞ (spaceDeriv i g) U := by
  have hf : ContDiffOn ℝ ∞ (fderiv ℝ g) U := hg.fderiv_of_isOpen hU (by simp)
  exact (hf.clm_apply (contDiffOn_const (c := ((0, axis i) : SpaceTime)))).congr fun z hz =>
    spaceDeriv_eq_fderiv i ((hg.differentiableOn (by simp) z hz).differentiableAt (hU.mem_nhds hz))

/-- Body force per unit mass defined by the Cartesian momentum residual. -/
def momentumForce (θ : ℝ) (ρ : ScalarField) (u : VectorField) : VectorField :=
  fun z i => (ρ z * (timeDeriv (fun w => u w i) z +
      ∑ j, u z j * spaceDeriv j (fun w => u w i) z) +
      spaceDeriv i (fun w => pressure (ρ w)) z -
      ∑ j, spaceDeriv j (stress θ ρ u i j) z) / ρ z

theorem solvesMomentum_momentumForce {T θ : ℝ} {ρ : ScalarField} {u : VectorField}
    (hρ : ∀ z ∈ timeStrip T, 0 < ρ z) : solvesMomentum T θ ρ u (momentumForce θ ρ u) := by
  intro z hz i
  unfold momentumForce
  have hn := (hρ z hz).ne'
  field_simp
  ring

theorem momentumForce_contDiffOn {θ : ℝ} {ρ : ScalarField} {u : VectorField} {U : Set SpaceTime}
    (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ U) (hu : ContDiffOn ℝ ∞ u U)
    (hpos : ∀ z ∈ U, 0 < ρ z) : ContDiffOn ℝ ∞ (momentumForce θ ρ u) U := by
  have hn z hz := (hpos z hz).ne'
  have hcomp (i : Fin 3) : ContDiffOn ℝ ∞ (fun z => u z i) U := contDiffOn_pi.mp hu i
  have hp : ContDiffOn ℝ ∞ (fun z => pressure (ρ z)) U :=
    (hρ.rpow_const_of_ne hn).div_const gamma
  have hstress (i j : Fin 3) : ContDiffOn ℝ ∞ (stress θ ρ u i j) U :=
    (hρ.rpow_const_of_ne hn).mul ((contDiffOn_spaceDeriv j hU (hcomp i)).add
      (contDiffOn_spaceDeriv i hU (hcomp j)))
  apply contDiffOn_pi.mpr
  intro i
  have hadv : ContDiffOn ℝ ∞
      (fun z => ∑ j, u z j * spaceDeriv j (fun w => u w i) z) U :=
    ContDiffOn.sum fun j _ => (hcomp j).mul (contDiffOn_spaceDeriv j hU (hcomp i))
  have hdiv : ContDiffOn ℝ ∞ (fun z => ∑ j, spaceDeriv j (stress θ ρ u i j) z) U :=
    ContDiffOn.sum fun j _ => contDiffOn_spaceDeriv j hU (hstress i j)
  exact ((((hρ.mul ((contDiffOn_timeDeriv hU (hcomp i)).add hadv)).add
    (contDiffOn_spaceDeriv i hU hp)).sub hdiv)).div hρ hn

theorem radius_nonneg (x : Point) : 0 ≤ radius x := Real.sqrt_nonneg _

theorem continuous_radius : Continuous radius := by
  unfold radius
  fun_prop

/-- A globally smooth cutoff that is one on the middle annulus. -/
def annularCutoff (r₀ r₁ r₂ r₃ : ℝ) (x : Point) : ℝ :=
  Real.smoothTransition ((radius x ^ 2 - r₀ ^ 2) / (r₁ ^ 2 - r₀ ^ 2)) *
    Real.smoothTransition ((r₃ ^ 2 - radius x ^ 2) / (r₃ ^ 2 - r₂ ^ 2))

theorem annularCutoff_contDiff (r₀ r₁ r₂ r₃ : ℝ) :
    ContDiff ℝ ∞ (annularCutoff r₀ r₁ r₂ r₃) := by
  unfold annularCutoff
  simp only [radius_sq]
  fun_prop

theorem annularCutoff_one {r₀ r₁ r₂ r₃ : ℝ}
    (h₀ : 0 < r₀) (h₁ : r₀ < r₁) (h₂ : r₁ ≤ r₂) (h₃ : r₂ < r₃)
    {x : Point} (hl : r₁ ≤ radius x) (hu : radius x ≤ r₂) : annularCutoff r₀ r₁ r₂ r₃ x = 1 := by
  have h₁' := (h₀.trans h₁).le
  have h₂' := h₁'.trans h₂
  have h₃' := h₂'.trans h₃.le
  have hs₁ := (sq_lt_sq₀ h₀.le h₁').mpr h₁
  have hs₂ := (sq_lt_sq₀ h₂' h₃').mpr h₃
  have hxl := (sq_le_sq₀ h₁' (radius_nonneg x)).mpr hl
  have hxu := (sq_le_sq₀ (radius_nonneg x) h₂').mpr hu
  unfold annularCutoff
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hs₁)).mpr (by linarith)),
      Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hs₂)).mpr (by linarith)), one_mul]

theorem annularCutoff_zero {r₀ r₁ r₂ r₃ : ℝ}
    (h₀ : 0 < r₀) (h₁ : r₀ < r₁) (h₂ : r₁ ≤ r₂) (h₃ : r₂ < r₃)
    {x : Point} (hx : radius x ≤ r₀ ∨ r₃ ≤ radius x) : annularCutoff r₀ r₁ r₂ r₃ x = 0 := by
  have h₁' := (h₀.trans h₁).le
  have h₂' := h₁'.trans h₂
  have h₃' := h₂'.trans h₃.le
  unfold annularCutoff
  rcases hx with hx | hx
  · have hs := (sq_le_sq₀ (radius_nonneg x) h₀.le).mpr hx
    have hd := (sq_le_sq₀ h₀.le h₁').mpr h₁.le
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs)
      (sub_nonneg.mpr hd)), zero_mul]
  · have hs := (sq_le_sq₀ h₃' (radius_nonneg x)).mpr hx
    have hd := (sq_le_sq₀ h₂' h₃').mpr h₃.le
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs)
      (sub_nonneg.mpr hd)), mul_zero]

/-- Extend the annular momentum residual by its time jets with support in
the same annulus as the original force. -/
theorem exists_annular_momentum_force {T θ δ r₀ r₁ r₂ r₃ : ℝ}
    {ρ : ScalarField} {u : VectorField} {U : Set SpaceTime}
    (hT : 0 < T) (hδ : 0 < δ)
    (h₀ : 0 < r₀) (h₁ : r₀ < r₁) (h₂ : r₁ ≤ r₂) (h₃ : r₂ < r₃)
    (hU : IsOpen U) (hpre : timeStrip T ⊆ U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hu : ContDiffOn ℝ ∞ u U) (hpos : ∀ z ∈ U, 0 < ρ z)
    (hband : Ioo (T - δ) (T + δ) ×ˢ {x : Point | r₀ ≤ radius x ∧ radius x ≤ r₃} ⊆ U)
    (hzero : ∀ z ∈ timeStrip T, radius z.2 < r₁ ∨ r₂ < radius z.2 → momentumForce θ ρ u z = 0)
    (hrad : vectorRadial T (momentumForce θ ρ u)) :
    ∃ f : VectorField, solvesMomentum T θ ρ u f ∧ vectorRadial T f ∧
      ContDiffOn ℝ ∞ f (timeStrip T) ∧
      ContDiffOn ℝ ∞ f
        (Ioo (T - min δ T / 4) (T + min δ T / 4) ×ˢ (univ : Set Point)) ∧
      ∀ z, z.1 ∈ Ico 0 T ∨ T ≤ z.1 →
        radius z.2 < r₁ ∨ r₂ < radius z.2 → f z = 0 := by
  let f : VectorField := fun z => annularCutoff r₀ r₁ r₂ r₃ z.2 • momentumForce θ ρ u z
  have hfU : ContDiffOn ℝ ∞ f U :=
    ((annularCutoff_contDiff r₀ r₁ r₂ r₃).comp contDiff_snd).contDiffOn.smul
      (momentumForce_contDiffOn hU hρ hu hpos)
  have hfsupp (z : SpaceTime) (hz : radius z.2 ≤ r₀ ∨ r₃ ≤ radius z.2) : f z = 0 := by
    simp only [f, annularCutoff_zero h₀ h₁ h₂ h₃ hz, zero_smul]
  have hfeq (z : SpaceTime) (hz : z ∈ timeStrip T) : f z = momentumForce θ ρ u z := by
    by_cases hr : r₁ ≤ radius z.2 ∧ radius z.2 ≤ r₂
    · simp only [f, annularCutoff_one h₀ h₁ h₂ h₃ hr.1 hr.2, one_smul]
    · have hz' := hzero z hz ((not_and_or.mp hr).imp lt_of_not_ge lt_of_not_ge)
      simp only [f, hz', smul_zero]
  have hfBand : ContDiffOn ℝ ∞ f (Ioo (T - δ) (T + δ) ×ˢ (univ : Set Point)) := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hr : r₀ ≤ radius z.2 ∧ radius z.2 ≤ r₃
    · have hmem := hband ⟨hz.1, hr⟩
      exact (hfU z hmem).contDiffAt (hU.mem_nhds hmem)
    · have hout : radius z.2 < r₀ ∨ r₃ < radius z.2 :=
        (not_and_or.mp hr).imp lt_of_not_ge lt_of_not_ge
      have heq : f =ᶠ[𝓝 z] (fun _ => (0 : Point)) := by
        have hc := (continuous_radius.comp continuous_snd).continuousAt (x := z)
        rcases hout with hlo | hhi
        · filter_upwards [hc.eventually (eventually_lt_nhds hlo)] with w hw using hfsupp w (Or.inl hw.le)
        · filter_upwards [hc.eventually (eventually_gt_nhds hhi)] with w hw using hfsupp w (Or.inr hw.le)
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hd : 0 < min δ T := lt_min hδ hT
  let K : Set Point := {x | r₁ ≤ radius x ∧ radius x ≤ r₂}
  have hfSmall : ContDiffOn ℝ ∞ f (Ioo (T - min δ T) (T + min δ T) ×ˢ (univ : Set Point)) :=
    hfBand.mono fun z hz => ⟨⟨by linarith [hz.1.1, min_le_left δ T],
      by linarith [hz.1.2, min_le_left δ T]⟩, hz.2⟩
  have hzeroBand (t : ℝ) (ht : t ∈ Ioo (T - min δ T) T) (x : Point) (hx : x ∉ K) :
      f (t, x) = 0 := by
    have hpre' : (t, x) ∈ timeStrip T := ⟨⟨by linarith [ht.1, min_le_right δ T], ht.2⟩, mem_univ x⟩
    rw [hfeq _ hpre']
    exact hzero _ hpre' ((not_and_or.mp hx).imp lt_of_not_ge lt_of_not_ge)
  obtain ⟨F, hF, hFs, hFzero⟩ := exists_force_extension_preserving_support (K := K) hd hfSmall hzeroBand
  have hFeq (z : SpaceTime) (hz : z ∈ timeStrip T) : F z = momentumForce θ ρ u z :=
    (hF z hz.1.2).trans (hfeq z hz)
  refine ⟨F, ?_, ?_, (hfU.mono hpre).congr (fun z hz => hF z hz.1.2), hFs, ?_⟩
  · intro z hz i
    rw [hFeq z hz]
    exact solvesMomentum_momentumForce (fun z hz => hpos z (hpre hz)) z hz i
  · obtain ⟨G, hG⟩ := hrad
    exact ⟨G, fun z hz => (hFeq z hz).trans (hG z hz)⟩
  · intro z ht hr
    rcases ht with ht | ht
    · rw [hFeq z ⟨ht, mem_univ _⟩]
      exact hzero z ⟨ht, mem_univ _⟩ hr
    · exact hFzero z ht (fun hk => hr.elim (fun h => (not_lt_of_ge hk.1) h)
        (fun h => (not_lt_of_ge hk.2) h))

end

end RadialImplosion
