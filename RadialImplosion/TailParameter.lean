module

public import RadialImplosion.TailContraction
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace RadialImplosion

variable [ProfileNormalization]

/-- Varying the stiffness and the forcing continuously gives continuity in
the uniform norm, including the compactified endpoint. -/
theorem continuous_tailKernelMap {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    {h : ℝ} (hh : 0 ≤ h) {κ : P → ℝ} (hκ : ∀ p, 0 < κ p) (hκC : Continuous κ)
    {g : P → C(Icc (0 : ℝ) h, ℝ)} (hg : Continuous g) :
    Continuous (fun p => tailKernelMap hh (hκ p) (g p)) := by
  let I := Icc (0 : ℝ) h
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let K (x : P × I) (z : ℝ) := Real.exp (-κ x.1 * z) *
    g x.1 (projIcc 0 h hh ((x.2 : ℝ) / (1 + (x.2 : ℝ) * z)))
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun x : P × I => κ x.1 * ∫ z, K x z ∂μ)
  apply (hκC.comp continuous_fst).mul
  apply continuous_iff_continuousAt.mpr
  intro x
  let κ₀ := κ x.1 / 2
  let M := ‖g x.1‖ + 1
  have hκ₀ : 0 < κ₀ := half_pos (hκ x.1)
  have hκnear : ∀ᶠ y in 𝓝 x, κ₀ < κ y.1 :=
    (hκC.comp continuous_fst).continuousAt.eventually (eventually_gt_nhds (half_lt_self (hκ x.1)))
  have hMnear : ∀ᶠ y in 𝓝 x, ‖g y.1‖ < M :=
    (hg.comp continuous_fst).norm.continuousAt.eventually (eventually_lt_nhds (lt_add_one _))
  have hz : ∀ᵐ z ∂μ, 0 < z := ae_restrict_mem measurableSet_Ioi
  refine continuousAt_of_dominated (bound := fun z => Real.exp (-κ₀ * z) * M) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun y => by
      have hm : Measurable (fun z : ℝ => (y.2 : ℝ) / (1 + (y.2 : ℝ) * z)) := by fun_prop
      exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable).mul
        (((g y.1).continuous.comp continuous_projIcc).measurable.comp hm)).aestronglyMeasurable
  · filter_upwards [hκnear, hMnear] with y hyκ hyM
    filter_upwards [hz] with z hz'
    dsimp [K]
    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hyκ.le) hz'.le))
      (by rw [← Real.norm_eq_abs]; exact ((g y.1).norm_coe_le_norm _).trans hyM.le)
      (abs_nonneg _) (Real.exp_nonneg _)
  · exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hκ₀) 0).mul_const M
  · filter_upwards [hz] with z hz'
    have hs : Continuous (fun y : P × I => (y.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
    have hc : Continuous (fun y : P × I => (y.2 : ℝ) / (1 + (y.2 : ℝ) * z)) :=
      hs.div (continuous_const.add (hs.mul continuous_const)) fun y =>
        (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (mul_nonneg y.2.2.1 hz'.le)).ne'
    have harg : Continuous (fun y : P × I => projIcc 0 h hh ((y.2 : ℝ) / (1 + (y.2 : ℝ) * z))) :=
      continuous_projIcc.comp hc
    have hgev := continuous_eval.comp ((hg.comp continuous_fst).prodMk harg)
    exact ((Real.continuous_exp.comp ((hκC.comp continuous_fst).neg.mul continuous_const)).mul
      hgev).continuousAt

/-- A family of fixed points is continuous on a common contraction domain
if the operator at each fixed trial input is continuous in the parameter. -/
theorem continuous_of_uniform_fixedPoints {P E : Type*} [TopologicalSpace P] [MetricSpace E]
    {D : Set E} {F : P → E → E} {u : P → E} {q : ℝ≥0} (hq : q < 1)
    (hLip : ∀ p, LipschitzOnWith q (F p) D) (hu : ∀ p, u p ∈ D)
    (hfix : ∀ p, F p (u p) = u p) (hF : ∀ v ∈ D, Continuous (fun p => F p v)) :
    Continuous u := by
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hq' : (q : ℝ) < 1 := hq
  have hδ : 0 < (1 - (q : ℝ)) * ε := mul_pos (sub_pos.mpr hq') hε
  have hlim := Metric.tendsto_nhds.mp ((hF (u p) (hu p)).continuousAt (x := p))
  filter_upwards [hlim ((1 - (q : ℝ)) * ε) hδ] with p' hp'
  have hb : dist (F p' (u p')) (F p (u p)) ≤
      (q : ℝ) * dist (u p') (u p) + dist (F p' (u p)) (F p (u p)) :=
    (dist_triangle (F p' (u p')) (F p' (u p)) (F p (u p))).trans
      (add_le_add ((hLip p').dist_le_mul _ (hu p') _ (hu p)) le_rfl)
  rw [hfix p', hfix p] at hb
  have hineq : (1 - (q : ℝ)) * dist (u p') (u p) < (1 - (q : ℝ)) * ε := by
    calc
      _ = dist (u p') (u p) - (q : ℝ) * dist (u p') (u p) := by ring
      _ ≤ dist (F p' (u p)) (u p) := by linarith only [hb]
      _ < _ := by simpa only [hfix p] using hp'
  exact lt_of_mul_lt_mul_left hineq (sub_pos.mpr hq').le

theorem continuous_tailArcSpeed {P : Type*} [TopologicalSpace P] {h : ℝ} (hh : 0 ≤ h)
    {B s : P → ℝ} {w : P → C(Icc (0 : ℝ) h, ℝ)}
    (hB : Continuous B) (hs : Continuous s) (hw : Continuous w) :
    Continuous (fun p => tailArcSpeed hh (B p) (w p) (s p)) := by
  apply hB.add
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume) _ hs
  have hproj : Continuous (projIcc 0 h hh) := continuous_projIcc
  exact continuous_eval.comp ((hw.comp continuous_fst).prodMk (hproj.comp continuous_snd))

theorem continuous_tailArcLog {P : Type*} [TopologicalSpace P] {h : ℝ} (hh : 0 ≤ h)
    {θ logA B s : P → ℝ} {w : P → C(Icc (0 : ℝ) h, ℝ)}
    (hθ : Continuous θ) (hB : Continuous B) (hs : Continuous s) (hw : Continuous w)
    (hsI : ∀ p, s p ∈ Icc (0 : ℝ) h) (hγ : ∀ p, gamma - θ p ≠ 0) (hb : ∀ p, b (θ p) ≠ 0)
    (hd : ∀ p, ∀ z ∈ Icc (0 : ℝ) h, tailMassDenominator (θ p) (tailArcSpeed hh (B p) (w p)) z ≠ 0) :
    Continuous (fun p => tailArcLog hh (θ p) (logA p) (B p) (w p) (s p)) := by
  let ψ (p : P) := tailArcSpeed hh (B p) (w p)
  let d (p : P) := tailMassDenominator (θ p) (ψ p)
  let u (z : ℝ) : ℝ := projIcc 0 h hh z
  let F (p : P) (z : ℝ) := ψ p (u z) / d p (u z)
  have hu : Continuous u := continuous_subtype_val.comp continuous_projIcc
  have hbC : Continuous (fun p => b (θ p)) := by unfold b a; fun_prop (disch := apply hγ)
  have hβC : Continuous (fun p => beta (θ p)) := by
    unfold beta a
    fun_prop (disch := first | apply hγ | apply hb)
  have hψC : Continuous (fun x : P × ℝ => ψ x.1 (u x.2)) :=
    continuous_tailArcSpeed hh (hB.comp continuous_fst) (hu.comp continuous_snd) (hw.comp continuous_fst)
  have hsψC : Continuous (fun p => ψ p (s p)) := continuous_tailArcSpeed hh hB hs hw
  have hdsC : Continuous (fun p => d p (s p)) :=
    continuous_const.add ((hs.mul hsψC).div hbC hb)
  have hFC : Continuous (Function.uncurry F) := by
    apply hψC.div (continuous_const.add (((hu.comp continuous_snd).mul hψC).div
      (hbC.comp continuous_fst) (fun x => hb x.1)))
    exact fun x => hd x.1 (u x.2) (projIcc 0 h hh x.2).2
  have hInt := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hFC hs
  have h3 : Continuous (fun _ : P => (3 : ℝ)) := continuous_const
  have hc := ((h3.sub hβC).mul hInt).sub (hdsC.log (fun p => hd p (s p) (hsI p)))
  refine hc.congr ?_
  intro p
  have he : (∫ z in 0..s p, F p z) = ∫ z in 0..s p, ψ p z / d p z := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le (hsI p).1] at hz
    dsimp only [F, u]
    rw [projIcc_of_mem hh ⟨hz.1, hz.2.trans (hsI p).2⟩]
  change (3 - beta (θ p)) * (∫ z in 0..s p, F p z) - Real.log (d p (s p)) = _
  simp only [he, tailArcLog, tailLogDensity, ψ, d]
  ring

theorem continuous_tailNonlinearMap {P : Type*} [TopologicalSpace P] {h : ℝ} (hh : 0 ≤ h)
    {θ logA B : P → ℝ} (w : C(Icc (0 : ℝ) h, ℝ))
    (hθ : Continuous θ) (hA : Continuous logA) (hB : Continuous B)
    (hγ : ∀ p, gamma - θ p ≠ 0) (hb : ∀ p, b (θ p) ≠ 0)
    (hd : ∀ p, ∀ z ∈ Icc (0 : ℝ) h, tailMassDenominator (θ p) (tailArcSpeed hh (B p) w) z ≠ 0) :
    Continuous (fun p => tailNonlinearMap hh (hb p) (logA p) (B p) w (hd p)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let I := Icc (0 : ℝ) h
  let s (x : P × I) : ℝ := x.2
  have hs : Continuous s := continuous_subtype_val.comp continuous_snd
  have hθC := hθ.comp (continuous_fst : Continuous (Prod.fst : P × I → P))
  have hAC := hA.comp (continuous_fst : Continuous (Prod.fst : P × I → P))
  have hBC := hB.comp (continuous_fst : Continuous (Prod.fst : P × I → P))
  have hψ := continuous_tailArcSpeed hh hBC hs (continuous_const (y := w))
  have hlog := continuous_tailArcLog hh (logA := fun x : P × I => logA x.1)
    hθC hBC hs (continuous_const (y := w)) (fun x => x.2.2)
    (fun x => hγ x.1) (fun x => hb x.1) (fun x => hd x.1)
  change Continuous (fun x : P × I => tailNonlinearValue hh (θ x.1) (logA x.1) (B x.1) w (s x))
  simp only [tailNonlinearValue, show ∀ x : P × I, projIcc 0 h hh (s x) = x.2 from
    fun x => projIcc_of_mem hh x.2.2]
  have hw := w.continuous.comp (continuous_snd : Continuous (Prod.snd : P × I → I))
  have hD (x : P × I) : 1 + s x * tailArcSpeed hh (B x.1) w (s x) / b (θ x.1) ≠ 0 :=
    hd x.1 _ x.2.2
  have hγ' (x : P × I) : gamma - θ x.1 ≠ 0 := hγ x.1
  have hb' (x : P × I) : b (θ x.1) ≠ 0 := hb x.1
  have hbC : Continuous (fun x : P × I => b (θ x.1)) := by unfold b a; fun_prop (disch := apply hγ')
  have hβC : Continuous (fun x : P × I => beta (θ x.1)) := by
    unfold beta a
    fun_prop (disch := first | apply hγ' | apply hb')
  have hσC : Continuous (fun x : P × I => sigma (θ x.1)) := by unfold sigma; fun_prop (disch := apply hb')
  unfold tailRelativeForce tailF tailViscousScale
  dsimp only
  fun_prop (disch := first | apply hD | apply hb')

end RadialImplosion
