import ConstantViscosity.TailEndpoint
import RadialImplosion.ODEGluing
import Mathlib.Analysis.Calculus.FDeriv.Extend

open Filter RadialImplosion Set
open scoped ContDiff Topology

namespace ConstantViscosity

variable [ProfileNormalization]

/-- End data and the exact trajectory in the compactified far field. -/
structure ExactTailAt (logA B : ℝ) where
  w : C(Icc (0 : ℝ) tailH, ℝ)
  mass_denominator : ∀ s ∈ Icc (0 : ℝ) tailH, 0.9069 <
    tailMassDenominator 0 (tailArcSpeed tailH_pos.le B w) s
  smooth_at_zero :
    ContDiffWithinAt ℝ ∞ (tailLogDensity 0 logA (tailArcSpeed tailH_pos.le B w)) (Ici 0) 0 ∧
      ContDiffWithinAt ℝ ∞ (tailArcSpeed tailH_pos.le B w) (Ici 0) 0
  state_hasDerivAt : ∀ {t : ℝ}, -1 / t ∈ Ioo (0 : ℝ) tailH →
    HasDerivAt (reconstructedTailState tailH_pos.le 0 logA B w)
      (tailField 0 t (reconstructedTailState tailH_pos.le 0 logA B w t)) t

private theorem tailField_contDiffAt {t : ℝ} {Z : State} (ht : t ≠ 0)
    (hd : 1 + (-1 / t) * Z 1 / b 0 ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (tailField 0)) (t, Z) := by
  have htime : ContDiffAt ℝ ∞ (fun p : ℝ × State => -1 / p.1) (t, Z) :=
    contDiffAt_const.div contDiff_fst.contDiffAt ht
  have hstate (i : Fin 3) : ContDiffAt ℝ ∞ (fun p : ℝ × State => p.2 i) (t, Z) :=
    (ContinuousLinearMap.proj i : State →L[ℝ] ℝ).contDiff.contDiffAt.comp (t, Z) contDiff_snd.contDiffAt
  have hF : ContDiffAt ℝ ∞
      (fun p : ℝ × State => tailF 0 (-1 / p.1) (p.2 1) (16 * p.2 2)) (t, Z) := by
    unfold tailF
    apply ContDiffAt.div
    · fun_prop
    · fun_prop
    · exact hd
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;>
    (simp only [tailField, Function.uncurry, Matrix.cons_val_zero', Matrix.cons_val_succ'];
      fun_prop)

omit [ProfileNormalization] in
private theorem nearTail_coordinate {t : ℝ} (ht : t ≤ -50) : -1 / t ∈ Icc (0 : ℝ) tailH := by
  have hp : 0 < -t := by linarith
  rw [neg_div, ← div_neg]
  refine ⟨div_nonneg (by norm_num) hp.le, (div_le_iff₀ hp).mpr ?_⟩
  norm_num [tailH]
  linarith

omit [ProfileNormalization] in
private theorem nearTail_coordinate_interior {t : ℝ} (ht : t < -50) :
    -1 / t ∈ Ioo (0 : ℝ) tailH := by
  have hp : 0 < -t := by linarith
  rw [neg_div, ← div_neg]
  refine ⟨div_pos (by norm_num) hp, (div_lt_iff₀ hp).mpr ?_⟩
  norm_num [tailH]
  linarith

theorem ExactTailAt.state_denominator {logA B : ℝ} (S : ExactTailAt logA B)
    {t : ℝ} (ht : t ≤ -50) :
    0.9069 < 1 + (-1 / t) * reconstructedTailState tailH_pos.le 0 logA B S.w t 1 / b 0 :=
  S.mass_denominator _ (nearTail_coordinate ht)

theorem ExactTailAt.state_continuousAt {logA B : ℝ} (S : ExactTailAt logA B)
    {t : ℝ} (ht : t ≤ -50) :
    ContinuousAt (reconstructedTailState tailH_pos.le 0 logA B S.w) t := by
  let w := S.w ∘ projIcc 0 tailH tailH_pos.le
  let ψ := tailSpeed B w
  let P := tailLogDensity 0 logA ψ
  let s (t : ℝ) := -1 / t
  have hw : Continuous w := S.w.continuous.comp continuous_projIcc
  have hψd (r : ℝ) : HasDerivAt ψ (w r) r := tailSpeed_hasDerivAt hw
  have hψ : Continuous ψ := continuous_iff_continuousAt.mpr fun r => (hψd r).continuousAt
  have hs := nearTail_coordinate ht
  have hden (r : ℝ) (hr : r ∈ Icc 0 (s t)) : tailMassDenominator 0 ψ r ≠ 0 :=
    (lt_trans (by norm_num : (0 : ℝ) < 0.9069) (S.mass_denominator r ⟨hr.1, hr.2.trans hs.2⟩)).ne'
  have hP : ContinuousAt P (s t) :=
    (tailLogDensity_hasDerivAt (logA := logA) hs.1 hψ (by norm_num [b_zero]) hden (hψd (s t))).continuousAt
  have hc : ContinuousAt s t := continuousAt_const.div continuousAt_id (by linarith : t ≠ 0)
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact hP.comp (f := s) hc
  · exact hψ.continuousAt.comp (f := s) hc
  · exact (hw.continuousAt.comp (f := s) hc).div_const _

/-- The exact bounded branch solves the tail ODE up to the first shooting
node, including its left derivative at the node. -/
theorem ExactTailAt.state_hasDerivWithinAt {logA B : ℝ} (S : ExactTailAt logA B)
    {t : ℝ} (ht : t ∈ Iic (-50 : ℝ)) :
    HasDerivWithinAt (reconstructedTailState tailH_pos.le 0 logA B S.w)
      (tailField 0 t (reconstructedTailState tailH_pos.le 0 logA B S.w t)) (Iic (-50)) t := by
  let Z := reconstructedTailState tailH_pos.le 0 logA B S.w
  have hder (r : ℝ) (hr : r < -50) : HasDerivAt Z (tailField 0 r (Z r)) r :=
    S.state_hasDerivAt (nearTail_coordinate_interior hr)
  rcases lt_or_eq_of_le (show t ≤ (-50 : ℝ) from ht) with hlt | he
  · exact (hder t hlt).hasDerivWithinAt
  · subst t
    have hcont : ContinuousAt Z (-50) := S.state_continuousAt le_rfl
    have hden : 1 + (-1 / (-50 : ℝ)) * Z (-50) 1 / b 0 ≠ 0 :=
      (lt_trans (by norm_num : (0 : ℝ) < 0.9069) (S.state_denominator le_rfl)).ne'
    have hf := (tailField_contDiffAt (by norm_num : (-50 : ℝ) ≠ 0) hden).continuousAt
    have hFc : ContinuousAt (fun u => tailField 0 u (Z u)) (-50) :=
      hf.comp (f := fun u => (u, Z u)) (continuousAt_id.prodMk hcont)
    apply hasDerivWithinAt_Iic_of_tendsto_deriv (s := Iio (-50))
      (fun r hr => (hder r hr).differentiableAt.differentiableWithinAt)
      hcont.continuousWithinAt self_mem_nhdsWithin
    have hI : ∀ᶠ r in 𝓝[<] (-50 : ℝ), r ∈ Iio (-50) := self_mem_nhdsWithin
    exact hFc.continuousWithinAt.congr' (hI.mono fun r hr => (hder r hr).deriv.symm)

theorem ExactTailAt.state_smooth {logA B : ℝ} (S : ExactTailAt logA B) :
    ContDiffOn ℝ ∞ (reconstructedTailState tailH_pos.le 0 logA B S.w) (Iic (-50)) := by
  apply contDiffOn_of_ode_along_graph (uniqueDiffOn_Iic _) (fun _ ht => S.state_hasDerivWithinAt ht)
  intro t ht
  have hneg : t < 0 := lt_of_le_of_lt ht (by norm_num)
  exact tailField_contDiffAt hneg.ne
    (lt_trans (by norm_num : (0 : ℝ) < 0.9069) (S.state_denominator ht)).ne'

/-- The bounded branch and the tail shooting mesh join at the first node. -/
theorem ExactTailAt.extend_to_match {logA B : ℝ} (S : ExactTailAt logA B)
    {Z : ℝ → State} (hstart : reconstructedTailState tailH_pos.le 0 logA B S.w (-50) = Z (-50))
    (hZ : ∀ t ∈ Icc (-50 : ℝ) (-1 / matchS),
      HasDerivWithinAt Z (tailField 0 t (Z t)) (Icc (-50) (-1 / matchS)) t)
    (hden : ∀ t ∈ Icc (-50 : ℝ) (-1 / matchS), 1 + (-1 / t) * Z t 1 / b 0 ≠ 0) :
    ∃ z : ℝ → State,
      EqOn z (reconstructedTailState tailH_pos.le 0 logA B S.w) (Iic (-50)) ∧
      EqOn z Z (Icc (-50) (-1 / matchS)) ∧
      ContDiffOn ℝ ∞ z (Iic (-1 / matchS)) ∧
      (∀ t ∈ Iic (-1 / matchS), HasDerivWithinAt z (tailField 0 t (z t)) (Iic (-1 / matchS)) t) ∧
      (∀ t ∈ Iic (-1 / matchS), 1 + (-1 / t) * z t 1 / b 0 ≠ 0) := by
  let t₁ : ℝ := -1 / matchS
  have hLeft : (Iic t₁ ∩ Iic (-50)) = Iic (-50) :=
    inter_eq_right.mpr (Iic_subset_Iic.mpr (by norm_num [t₁, matchS]))
  have hRight : (Iic t₁ ∩ Ici (-50)) = Icc (-50) t₁ := by
    ext t
    exact and_comm
  have hlo (t : ℝ) (ht : t ∈ Iic (-50 : ℝ)) :
      ContDiffAt ℝ ∞ (Function.uncurry (tailField 0))
        (t, reconstructedTailState tailH_pos.le 0 logA B S.w t) := by
    have hneg : t < 0 := lt_of_le_of_lt ht (by norm_num)
    exact tailField_contDiffAt hneg.ne
      (lt_trans (by norm_num : (0 : ℝ) < 0.9069) (S.state_denominator ht)).ne'
  have hhi (t : ℝ) (ht : t ∈ Icc (-50 : ℝ) t₁) :
      ContDiffAt ℝ ∞ (Function.uncurry (tailField 0)) (t, Z t) := by
    have hneg : t < 0 := lt_of_le_of_lt ht.2 (by norm_num [t₁, matchS])
    exact tailField_contDiffAt hneg.ne (hden t ht)
  obtain ⟨z, hzL, hzR, hzC, hzD⟩ := exists_smooth_solution_across_cut (D := Iic t₁)
    (uniqueDiffOn_Iic _) hstart (by rw [hLeft]; exact fun _ ht => S.state_hasDerivWithinAt ht)
      (by rw [hRight]; exact hZ) (by rw [hLeft]; exact hlo) (by rw [hRight]; exact hhi)
  rw [hLeft] at hzL
  rw [hRight] at hzR
  refine ⟨z, hzL, hzR, hzC, hzD, ?_⟩
  intro t ht
  rcases le_total t (-50) with h | h
  · rw [hzL h]
    exact (lt_trans (by norm_num : (0 : ℝ) < 0.9069) (S.state_denominator h)).ne'
  · rw [hzR ⟨h, ht⟩]
    exact hden t ⟨h, ht⟩

omit [ProfileNormalization] in
private theorem tail_time_le {s h : ℝ} (hs : 0 < s) (hsh : s ≤ h) : -1 / s ≤ -1 / h := by
  simpa only [neg_div] using neg_le_neg (one_div_le_one_div_of_le hs hsh)

omit [ProfileNormalization] in
private theorem smooth_compactified_trace {F G g : ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Iic (-1 / matchS)))
    (hG : ContDiffWithinAt ℝ ∞ G (Ici 0) 0)
    (hnear : EqOn g G (Icc 0 tailH))
    (htrace : ∀ s ∈ Ioc (0 : ℝ) matchS, g s = F (-1 / s)) :
    ContDiffOn ℝ ∞ g (Icc 0 matchS) := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with he | hpos
  · subst s
    apply (hG.mono Icc_subset_Ici_self).congr_of_eventuallyEq_of_mem _ hs
    have hh : 0 < tailH := by norm_num [tailH]
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hh)] with u hu hu'
    exact hnear ⟨hu.1, hu'.le⟩
  · have hs' : s ∈ Ioc 0 matchS := ⟨hpos, hs.2⟩
    have ht : ContDiffAt ℝ ∞ (fun u : ℝ => -1 / u) s := contDiffAt_const.div contDiffAt_id hpos.ne'
    have hm : MapsTo (fun u : ℝ => -1 / u) (Ioc 0 matchS) (Iic (-1 / matchS)) :=
      fun _ hu => tail_time_le hu.1 hu.2
    have hc := (hF _ (hm hs')).comp s ht.contDiffWithinAt hm
    apply (hc.congr_of_mem htrace hs').mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hpos)] with u hu hu'
    exact ⟨hu', hu.2⟩

/-- The joined tail at finite shooting times gives smooth compactified
profiles, with the prescribed traces at infinity. -/
theorem ExactTailAt.compactified_profiles {logA B : ℝ} (S : ExactTailAt logA B)
    {Z : ℝ → State} (hZ : ContDiffOn ℝ ∞ Z (Iic (-1 / matchS)))
    (hnear : EqOn Z (reconstructedTailState tailH_pos.le 0 logA B S.w) (Iic (-50))) :
    ∃ φ ψ : ℝ → ℝ, ContDiffOn ℝ ∞ φ (Icc 0 matchS) ∧ ContDiffOn ℝ ∞ ψ (Icc 0 matchS) ∧
      φ 0 = Real.exp logA ∧ ψ 0 = B ∧
      ∀ s ∈ Ioc (0 : ℝ) matchS, φ s = Real.exp (Z (-1 / s) 0) ∧ ψ s = Z (-1 / s) 1 := by
  let ψ₀ := tailArcSpeed tailH_pos.le B S.w
  let P₀ := tailLogDensity 0 logA ψ₀
  let ψ (s : ℝ) := if s ≤ tailH then ψ₀ s else Z (-1 / s) 1
  let P (s : ℝ) := if s ≤ tailH then P₀ s else Z (-1 / s) 0
  have hP₀ : ContDiffWithinAt ℝ ∞ P₀ (Ici 0) 0 := S.smooth_at_zero.1
  have hvalue (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) matchS) :
      P s = Z (-1 / s) 0 ∧ ψ s = Z (-1 / s) 1 := by
    by_cases h : s ≤ tailH
    · have ht : -1 / s ∈ Iic (-50 : ℝ) := by
        have hle := tail_time_le hs.1 h
        norm_num [tailH] at hle
        exact hle
      have hrev : -1 / (-1 / s) = s := by field_simp [hs.1.ne']
      rw [hnear ht]
      constructor <;> simp only [P, ψ, ite_eq_left h, reconstructedTailState,
        hrev, ψ₀, P₀, tailArcSpeed, Matrix.cons_val_zero, Matrix.cons_val_one]
    · simp [P, ψ, h]
  have hP : ContDiffOn ℝ ∞ P (Icc 0 matchS) := smooth_compactified_trace
    (contDiffOn_pi.mp hZ 0) hP₀ (fun _ hs => ite_eq_left hs.2) (fun s hs => (hvalue s hs).1)
  have hψ : ContDiffOn ℝ ∞ ψ (Icc 0 matchS) := smooth_compactified_trace
    (contDiffOn_pi.mp hZ 1) S.smooth_at_zero.2 (fun _ hs => ite_eq_left hs.2) (fun s hs => (hvalue s hs).2)
  have h₀ : (0 : ℝ) ≤ tailH := tailH_pos.le
  refine ⟨fun s => Real.exp (P s), ψ, Real.contDiff_exp.comp_contDiffOn hP, hψ, ?_, ?_, ?_⟩
  · simp [P, P₀, h₀]
  · simp [ψ, ψ₀, tailArcSpeed, h₀]
  · intro s hs
    exact ⟨congrArg Real.exp (hvalue s hs).1, (hvalue s hs).2⟩

end ConstantViscosity
