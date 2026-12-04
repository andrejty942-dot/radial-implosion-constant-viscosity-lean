module

public import RadialImplosion.CenterDisk
public import RadialImplosion.CenterIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.CompactOpen
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace RadialImplosion.Center

noncomputable section

abbrev CenterParameterDisk := closedBall (0 : ℂ) (0.01 : ℝ)
abbrev CenterParameterInterior := ball (0 : ℂ) (0.01 : ℝ)
abbrev CenterFamilyDomain := CenterParameterDisk ×ˢ Disk
abbrev CenterFamilyContinuous := C(CenterFamilyDomain, ℂ)

instance : CompactSpace CenterFamilyDomain :=
  isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : ℂ) 0.01).prod
    (isCompact_closedBall (0 : ℂ) (1 / 2)))

/-- Holomorphy holds in either disk with the other variable fixed, including
on the boundary of the other disk. -/
def CenterHolomorphicSlices (F : ℂ × ℂ → ℂ) : Prop :=
  (∀ θ ∈ CenterParameterDisk, DifferentiableOn ℂ (fun z => F (θ, z)) (ball 0 (1 / 2))) ∧
  (∀ z ∈ Disk, DifferentiableOn ℂ (fun θ => F (θ, z)) CenterParameterInterior)

def centerFamilyExtension (f : CenterFamilyContinuous) (p : ℂ × ℂ) : ℂ := by
  classical
  exact if hp : p ∈ CenterFamilyDomain then f ⟨p, hp⟩ else 0

@[simp] theorem centerFamilyExtension_apply (f : CenterFamilyContinuous) {p : ℂ × ℂ}
    (hp : p ∈ CenterFamilyDomain) : centerFamilyExtension f p = f ⟨p, hp⟩ := by
  simp [centerFamilyExtension, hp]

theorem continuousOn_centerFamilyExtension (f : CenterFamilyContinuous) :
    ContinuousOn (centerFamilyExtension f) CenterFamilyDomain := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact f.continuous.congr (fun p => (centerFamilyExtension_apply f p.2).symm)

theorem CenterHolomorphicSlices.congr {F G : ℂ × ℂ → ℂ} (hF : CenterHolomorphicSlices F)
    (h : EqOn G F CenterFamilyDomain) : CenterHolomorphicSlices G :=
  ⟨fun θ hθ => (hF.1 θ hθ).congr fun _ hz => h ⟨hθ, ball_subset_closedBall hz⟩,
    fun z hz => (hF.2 z hz).congr fun _ hθ => h ⟨ball_subset_closedBall hθ, hz⟩⟩

def centerFamilyAnalytic : Set CenterFamilyContinuous :=
  {f | CenterHolomorphicSlices (centerFamilyExtension f)}

abbrev CenterAnalyticFamily := centerFamilyAnalytic

theorem centerFamilyAnalytic_closed : IsClosed centerFamilyAnalytic := by
  apply IsSeqClosed.isClosed
  intro u f hu huf
  have uniform {S : Set ℂ} {e : ℂ → ℂ × ℂ} (he : MapsTo e S CenterFamilyDomain) :
      TendstoLocallyUniformlyOn (fun n z => centerFamilyExtension (u n) (e z))
        (fun z => centerFamilyExtension f (e z)) atTop S := by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    rw [tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [huf.eventually (ball_mem_nhds f hε)] with n hn z hz
    rw [centerFamilyExtension_apply f (he hz), centerFamilyExtension_apply (u n) (he hz), dist_comm]
    exact (ContinuousMap.dist_apply_le_dist (f := u n) (g := f) _).trans_lt hn
  constructor
  · intro θ hθ
    exact (uniform (e := fun z => (θ, z)) (fun _ hz => ⟨hθ, ball_subset_closedBall hz⟩)).differentiableOn
      (Eventually.of_forall fun n => (hu n).1 θ hθ) isOpen_ball
  · intro z hz
    exact (uniform (e := fun θ => (θ, z)) (fun _ hθ => ⟨ball_subset_closedBall hθ, hz⟩)).differentiableOn
      (Eventually.of_forall fun n => (hu n).2 z hz) isOpen_ball

instance : CompleteSpace CenterAnalyticFamily := centerFamilyAnalytic_closed.completeSpace_coe

def ofCenterFamily (F : ℂ × ℂ → ℂ) (hC : ContinuousOn F CenterFamilyDomain)
    (hD : CenterHolomorphicSlices F) : CenterAnalyticFamily := by
  let f : CenterFamilyContinuous := ⟨CenterFamilyDomain.domRestrict F,
    continuousOn_iff_continuous_domRestrict.mp hC⟩
  exact ⟨f, hD.congr (fun _ hp => centerFamilyExtension_apply f hp)⟩

private def familyAnalyticSubspace : Submodule ℝ CenterFamilyContinuous where
  carrier := centerFamilyAnalytic
  zero_mem' := by
    change CenterHolomorphicSlices (centerFamilyExtension 0)
    exact (show CenterHolomorphicSlices (fun _ => 0) from
      ⟨fun _ _ => differentiableOn_const _, fun _ _ => differentiableOn_const _⟩).congr
      (fun _ hp => centerFamilyExtension_apply _ hp)
  add_mem' := by
    intro f g hf hg
    change CenterHolomorphicSlices (centerFamilyExtension f) at hf
    change CenterHolomorphicSlices (centerFamilyExtension g) at hg
    change CenterHolomorphicSlices (centerFamilyExtension (f + g))
    exact (show CenterHolomorphicSlices (fun p => centerFamilyExtension f p + centerFamilyExtension g p) from
      ⟨fun θ hθ => (hf.1 θ hθ).add (hg.1 θ hθ), fun z hz => (hf.2 z hz).add (hg.2 z hz)⟩).congr
      (fun _ hp => by simp [hp])
  smul_mem' := by
    intro c f hf
    change CenterHolomorphicSlices (centerFamilyExtension f) at hf
    change CenterHolomorphicSlices (centerFamilyExtension (c • f))
    exact (show CenterHolomorphicSlices (fun p => (c : ℂ) * centerFamilyExtension f p) from
      ⟨fun θ hθ => (differentiableOn_const _).mul (hf.1 θ hθ),
        fun z hz => (differentiableOn_const _).mul (hf.2 z hz)⟩).congr
      (fun _ hp => by simp [hp, Complex.real_smul])

/-- Integral inverse of the regular singular center operator for complex
exponent. The power uses the nonnegative real integration variable. -/
def complexCenterIntegral (α : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (α - 1) * f ((t ^ 2 : ℝ) • z)

theorem complexCenterIntegral_real (α : ℝ) (f : ℂ → ℂ) :
    complexCenterIntegral α f = centerIntegral α f := by
  funext z
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  change (t : ℂ) ^ ((α : ℂ) - 1) * f ((t ^ 2 : ℝ) • z) =
    (t ^ (α - 1) : ℝ) • f ((t ^ 2 : ℝ) • z)
  simp only [Complex.real_smul]
  have he := Complex.ofReal_cpow ht.1 (α - 1)
  push_cast at he
  rw [he]

private theorem center_scale_mem {r : ℝ} {t : ℝ} {z : ℂ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hz : z ∈ closedBall (0 : ℂ) r) :
    (t ^ 2 : ℝ) • z ∈ closedBall (0 : ℂ) r := by
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) h).trans
    (by simpa only [mem_closedBall, dist_zero_right] using hz)

private theorem center_scale_mem_ball {r : ℝ} {t : ℝ} {z : ℂ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hz : z ∈ ball (0 : ℂ) r) :
    (t ^ 2 : ℝ) • z ∈ ball (0 : ℂ) r := by
  have h := center_scale_mem ht (mem_closedBall.mpr (le_refl (dist z 0)))
  exact mem_ball.mpr ((mem_closedBall.mp h).trans_lt (mem_ball.mp hz))

private theorem complexCenterIntegrand_continuousOn {α : ℂ} {f : ℂ → ℂ} {z : ℂ}
    (ha : 1 < α.re) (hC : ContinuousOn f Disk) (hz : z ∈ Disk) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ (α - 1) * f ((t ^ 2 : ℝ) • z)) (Icc 0 1) :=
  (Complex.continuous_ofReal_cpow_const (by simpa only [Complex.sub_re, Complex.one_re, sub_pos] using ha)).continuousOn.mul
    (hC.comp ((continuous_id.pow 2).smul continuous_const).continuousOn (fun _ ht => center_scale_mem ht hz))

theorem complexCenterIntegral_norm_le {α : ℂ} {f : ℂ → ℂ} {z : ℂ} {M : ℝ}
    (ha : 1 < α.re) (hz : z ∈ Disk) (hM : ∀ z ∈ Disk, ‖f z‖ ≤ M) :
    ‖complexCenterIntegral α f z‖ ≤ M / α.re := by
  have hp : 0 < α.re - 1 := sub_pos.mpr ha
  have hw : (∫ t in (0 : ℝ)..1, t ^ (α.re - 1)) = 1 / α.re := by
    rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel,
      Real.one_rpow, Real.zero_rpow (by linarith : α.re ≠ 0), sub_zero]
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, t ^ (α.re - 1) * M := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      · refine ae_of_all _ fun t ht => ?_
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re, Complex.one_re]
        exact mul_le_mul_of_nonneg_left (hM _ (center_scale_mem (Ioc_subset_Icc_self ht) hz))
          (Real.rpow_nonneg ht.1.le _)
      · exact ((Real.continuous_rpow_const hp.le).mul continuous_const).intervalIntegrable 0 1
    _ = _ := by rw [intervalIntegral.integral_mul_const, hw, one_div, mul_comm, div_eq_mul_inv]

theorem complexCenterIntegral_sub {α : ℂ} {f g : ℂ → ℂ} {z : ℂ}
    (ha : 1 < α.re) (hf : ContinuousOn f Disk) (hg : ContinuousOn g Disk) (hz : z ∈ Disk) :
    complexCenterIntegral α (f - g) z = complexCenterIntegral α f z - complexCenterIntegral α g z := by
  unfold complexCenterIntegral
  rw [← intervalIntegral.integral_sub
    ((complexCenterIntegrand_continuousOn ha hf hz).intervalIntegrable_of_Icc zero_le_one)
    ((complexCenterIntegrand_continuousOn ha hg hz).intervalIntegrable_of_Icc zero_le_one)]
  exact intervalIntegral.integral_congr fun t _ => mul_sub _ _ _

/-- Integration on the unit interval preserves separate holomorphy of a
continuous family on the center disks. -/
theorem centerFamily_integral {G : ℝ → ℂ × ℂ → ℂ}
    (hC : ContinuousOn (Function.uncurry G) (Icc (0 : ℝ) 1 ×ˢ CenterFamilyDomain))
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, CenterHolomorphicSlices (G t)) :
    let F := fun p : ℂ × ℂ => ∫ t in (0 : ℝ)..1, G t p
    ContinuousOn F CenterFamilyDomain ∧ CenterHolomorphicSlices F := by
  let unit (t : ℝ) := projIcc (0 : ℝ) 1 zero_le_one t
  let f (u : ℝ × CenterFamilyDomain) := G (unit u.1) u.2
  have hunit : Continuous unit := continuous_projIcc
  have hf : Continuous f := by
    have hm : Continuous (fun u : ℝ × CenterFamilyDomain =>
      ((unit u.1 : ℝ), (u.2 : ℂ × ℂ))) :=
      (continuous_subtype_val.comp (hunit.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp continuous_snd)
    exact continuousOn_univ.mp (hC.comp hm.continuousOn (fun u _ => ⟨(unit u.1).2, u.2.2⟩))
  let g : C(ℝ, CenterFamilyContinuous) := (⟨f, hf⟩ : C(ℝ × CenterFamilyDomain, ℂ)).curry
  have hg (t : ℝ) : g t ∈ centerFamilyAnalytic :=
    (hD (unit t) (unit t).2).congr (fun _ hp => centerFamilyExtension_apply (g t) hp)
  have hint : IntervalIntegrable (fun t => g t) volume 0 1 := g.continuous.intervalIntegrable _ _
  let G₀ : CenterFamilyContinuous := ∫ t in (0 : ℝ)..1, g t
  have hG₀ : G₀ ∈ centerFamilyAnalytic := by
    let μ := volume.restrict (Ioc (0 : ℝ) 1)
    have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
    rw [show G₀ = ∫ t, g t ∂μ by exact intervalIntegral.integral_of_le zero_le_one]
    exact (familyAnalyticSubspace.convex).integral_mem centerFamilyAnalytic_closed
      (ae_of_all _ hg) ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint)
  have he (p : ℂ × ℂ) (hp : p ∈ CenterFamilyDomain) :
      centerFamilyExtension G₀ p = ∫ t in (0 : ℝ)..1, G t p := by
    rw [centerFamilyExtension_apply _ hp]
    let e : CenterFamilyContinuous →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ ⟨p, hp⟩
    change e G₀ = _
    dsimp only [G₀]
    rw [← e.intervalIntegral_comp_comm hint]
    apply intervalIntegral.integral_congr
    intro t ht
    have h : t ∈ Icc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at ht
    change G (unit t) p = G t p
    unfold unit
    rw [projIcc_of_mem _ h]
  exact ⟨(continuousOn_centerFamilyExtension G₀).congr fun p hp => (he p hp).symm,
    hG₀.congr fun p hp => (he p hp).symm⟩

/-- The center integral preserves continuity on the two closed disks and
holomorphy in each variable. -/
theorem complexCenterIntegral_family {α : ℂ → ℂ} {F : ℂ × ℂ → ℂ}
    (hαC : ContinuousOn α CenterParameterDisk)
    (hαD : DifferentiableOn ℂ α CenterParameterInterior)
    (hα : ∀ θ ∈ CenterParameterDisk, 1 < (α θ).re)
    (hFC : ContinuousOn F CenterFamilyDomain) (hFD : CenterHolomorphicSlices F) :
    let G := fun p : ℂ × ℂ => complexCenterIntegral (α p.1) (fun z => F (p.1, z)) p.2
    ContinuousOn G CenterFamilyDomain ∧ CenterHolomorphicSlices G := by
  let G (t : ℝ) (p : ℂ × ℂ) := (t : ℂ) ^ (α p.1 - 1) * F (p.1, (t ^ 2 : ℝ) • p.2)
  apply centerFamily_integral (G := G)
  · have ht : Continuous (fun u : ℝ × (ℂ × ℂ) => u.1) := continuous_fst
    have hθ : Continuous (fun u : ℝ × (ℂ × ℂ) => u.2.1) := continuous_fst.comp continuous_snd
    have hz : Continuous (fun u : ℝ × (ℂ × ℂ) => u.2.2) := continuous_snd.comp continuous_snd
    have hθ' : ContinuousOn (fun u : ℝ × (ℂ × ℂ) => α u.2.1) (Icc 0 1 ×ˢ CenterFamilyDomain) :=
      hαC.comp hθ.continuousOn (fun u hu => hu.2.1)
    have hF : ContinuousOn (fun u : ℝ × (ℂ × ℂ) =>
        F (u.2.1, (u.1 ^ 2 : ℝ) • u.2.2)) (Icc 0 1 ×ˢ CenterFamilyDomain) :=
      hFC.comp (hθ.prodMk ((ht.pow 2).smul hz)).continuousOn
        (fun _ hu => ⟨hu.2.1, center_scale_mem hu.1 hu.2.2⟩)
    have hpow : ContinuousOn (fun u : ℝ × (ℂ × ℂ) =>
        (u.1 : ℂ) ^ (α u.2.1 - 1)) (Icc 0 1 ×ˢ CenterFamilyDomain) := by
      intro u hu
      have hr : 0 < (α u.2.1 - 1).re := by
        simpa only [Complex.sub_re, Complex.one_re, sub_pos] using hα u.2.1 hu.2.1
      have hcp := Complex.continuousAt_ofReal_cpow u.1 (α u.2.1 - 1) (Or.inl hr)
      exact hcp.comp_continuousWithinAt (f := fun v : ℝ × (ℂ × ℂ) => (v.1, α v.2.1 - 1))
        (ht.continuousWithinAt.prodMk ((hθ' u hu).sub continuousWithinAt_const))
    exact hpow.mul hF
  · intro u hu
    constructor
    · intro θ hθ
      change DifferentiableOn ℂ
        ((fun _ : ℂ => (u : ℂ) ^ (α θ - 1)) * fun z => F (θ, (u ^ 2 : ℝ) • z)) (ball 0 (1 / 2))
      apply (differentiableOn_const _).mul
      apply (hFD.1 θ hθ).comp
      · exact (((u ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ).differentiable.differentiableOn
      · exact fun _ hz => center_scale_mem_ball hu hz
    · intro z hz
      have hp : DifferentiableOn ℂ (fun θ => (u : ℂ) ^ (α θ - 1)) CenterParameterInterior :=
        (hαD.sub (differentiableOn_const _)).const_cpow (c := (u : ℂ)) (Or.inr fun θ hθ => by
          intro he
          have hh := hα θ (ball_subset_closedBall hθ)
          have hd := congrArg Complex.re he
          change (α θ - 1).re = 0 at hd
          simp only [Complex.sub_re, Complex.one_re] at hd
          linarith)
      exact hp.mul (hFD.2 _ (center_scale_mem hu hz))


end

end RadialImplosion.Center
