import RadialImplosion.TailContraction
import RadialImplosion.TailParameter
import RadialImplosion.TailProfile
import ConstantViscosity.Matching
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Filter MeasureTheory Metric Set RadialImplosion
open scoped ContDiff Topology NNReal

namespace ConstantViscosity

noncomputable section

def tailH : ℝ := 1 / 50

lemma tailH_pos : 0 < tailH := by norm_num [tailH]

def tailBox : Set Parameter := closedBall referenceParameter matchingRadius

lemma referenceParameter_mem_tailBox : referenceParameter ∈ tailBox :=
  mem_closedBall_self (by norm_num [matchingRadius])

lemma tailBox_eps_pos {p : Parameter} (hp : p ∈ tailBox) : 0 < p 0 := by
  have h0 : |p 0 - referenceParameter 0| ≤ matchingRadius := by
    rw [← Real.norm_eq_abs, ← Pi.sub_apply]
    exact (norm_le_pi_norm (p - referenceParameter) 0).trans
      (by simpa [tailBox, mem_closedBall, dist_eq_norm] using hp)
  have href : referenceParameter 0 = 0.5387308100335 := by norm_num [referenceParameter]
  have hm : matchingRadius = 1e-8 := rfl
  linarith [(abs_le.mp h0).1]

lemma zero_mem_parameterInterval : (0 : ℝ) ∈ parameterInterval := by
  norm_num [parameterInterval]

/-- Truncated power series operations on lists of real coefficients. -/
def rpsAdd (a b : List ℝ) : List ℝ :=
  List.zipWith (· + ·) a b

def rpsNeg (a : List ℝ) : List ℝ :=
  a.map (-·)

def rpsSub (a b : List ℝ) : List ℝ :=
  rpsAdd a (rpsNeg b)

def rpsScale (c : ℝ) (a : List ℝ) : List ℝ :=
  a.map (c * ·)

def rpsMul (a b : List ℝ) : List ℝ :=
  (List.range a.length).map fun n =>
    ∑ k ∈ Finset.range (n + 1), a.getD k 0 * b.getD (n - k) 0

def rpsInv (a : List ℝ) : List ℝ :=
  let a0 := a.getD 0 0
  let rec loop : ℕ → List ℝ → List ℝ
    | 0, acc => acc
    | m + 1, acc =>
      let n := acc.length
      let s := ∑ k ∈ Finset.Ico 1 (n + 1), a.getD k 0 * acc.getD (n - k) 0
      loop m (acc ++ [-s / a0])
  if a.length = 0 then [] else loop (a.length - 1) [a0⁻¹]

def rpsExp (a : List ℝ) : List ℝ :=
  let e0 := Real.exp (a.getD 0 0)
  let rec loop : ℕ → List ℝ → List ℝ
    | 0, acc => acc
    | m + 1, acc =>
      let n := acc.length
      let s := ∑ k ∈ Finset.Ico 1 (n + 1), (k : ℝ) * a.getD k 0 * acc.getD (n - k) 0
      loop m (acc ++ [s / (n : ℝ)])
  if a.length = 0 then [] else loop (a.length - 1) [e0]

def rpsEval (c : List ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range c.length, c.getD k 0 * x ^ k

def rpsDeriv (c : List ℝ) : List ℝ :=
  (List.range (c.length - 1)).map fun k => ((k + 1 : ℕ) : ℝ) * c.getD (k + 1) 0

lemma rpsEval_hasDerivAt (c : List ℝ) (x : ℝ) :
    HasDerivAt (rpsEval c) (rpsEval (rpsDeriv c) x) x := by
  unfold rpsEval
  have hd : HasDerivAt (fun t => ∑ k ∈ Finset.range c.length, c.getD k 0 * t ^ k)
      (∑ k ∈ Finset.range c.length, c.getD k 0 * ((k : ℝ) * x ^ (k - 1))) x := by
    apply HasDerivAt.fun_sum
    intro k _
    exact (hasDerivAt_pow k x).const_mul (c.getD k 0)
  refine hd.congr_deriv ?_
  cases hlen : c.length with
  | zero => simp [rpsDeriv, hlen]
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    have hdl : (rpsDeriv c).length = n := by simp [rpsDeriv, hlen]
    rw [hdl]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp only [rpsDeriv, hlen, Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hk, Option.map_some, Option.getD_some, Nat.cast_succ]
    ring

/-- Polynomial recursion matching `work/cert-tail/check.py` at `θ = 0`. -/
def tailRhsStep (ε logA : ℝ) (s l p w : List ℝ) : List ℝ × List ℝ :=
  let b0 : ℝ := 4 / 5
  let beta0 : ℝ := 3 / 4
  let sigma0 : ℝ := 1 / 4
  let gamma0 : ℝ := 5 / 3
  let nu := 2 * ε * Real.exp (-logA)
  let power := Real.exp ((gamma0 - 1) * logA)
  let one := 1 :: List.replicate (s.length - 1) 0
  let d := rpsAdd one (rpsScale (1 / b0) (rpsMul s p))
  let F := rpsMul (rpsSub (rpsScale (2 - sigma0 - beta0) p) (rpsScale (1 / b0) (rpsMul s w))) (rpsInv d)
  let L := rpsSub (rpsScale (-sigma0) p) (rpsScale (1 / b0) (rpsMul s w))
  let U := rpsAdd (rpsScale beta0 one) (rpsScale (1 / b0) (rpsMul s F))
  let visc := rpsAdd (rpsSub (rpsScale (1 - sigma0) L) (rpsScale 2 p))
    (rpsScale ((sigma0 + 1 / b0) / b0) (rpsMul s w))
  let m := rpsExp l
  let mGamma := rpsExp (rpsScale gamma0 l)
  let H := rpsSub (rpsSub (rpsSub (rpsMul (rpsSub one (rpsMul m d)) w)
    (rpsScale sigma0 (rpsMul m (rpsMul p p))))
    (rpsScale power (rpsMul mGamma U)))
    (rpsScale nu visc)
  (F, H)

def tailPoly (p : Parameter) (N : ℕ) : List ℝ × List ℝ × List ℝ :=
  let ε := p 0
  let logA := p 1
  let B := p 2
  let b0 : ℝ := 4 / 5
  let kappa := b0 * b0 / (2 * ε * Real.exp (-logA))
  let rec loop : ℕ → List ℝ → List ℝ → List ℝ → List ℝ × List ℝ × List ℝ
    | 0, ell, psi, W => (ell, psi, W)
    | m + 1, ell, psi, W =>
      let n := W.length
      let s := [0, 1] ++ List.replicate (n - 1) 0
      let s' := s.take (n + 1)
      let (F, H) := tailRhsStep ε logA s' ell psi (W ++ [0])
      let wn := if n = 0 then H.getD 0 0 else H.getD n 0 - ((n - 1 : ℕ) : ℝ) * W.getD (n - 1) 0 / kappa
      let nextW := W ++ [wn]
      let nextPsi := psi ++ [wn / ((n + 1 : ℕ) : ℝ)]
      let nextEll := ell ++ [F.getD n 0 / ((n + 1 : ℕ) : ℝ)]
      loop m nextEll nextPsi nextW
  loop (N + 1) [0] [B] []

/-- Exact kernel identity for any `C¹` function on `[0, h]`:
`𝒦_κ (s² W'(s) / κ + W(s)) = W`. -/
theorem tailKernelMap_of_deriv_on_segment {h κ : ℝ} (hh : 0 ≤ h) (hκ : 0 < κ)
    {W W' : ℝ → ℝ} (hW : ContinuousOn W (Icc 0 h))
    (hW' : ∀ s ∈ Ioc 0 h, HasDerivAt W (W' s) s)
    (hW'c : ContinuousOn W' (Icc 0 h)) :
    let gFun : ℝ → ℝ := fun s => s ^ 2 * W' s / κ + W s
    ∀ s ∈ Icc 0 h,
      (if s = 0 then gFun 0
       else κ * ∫ z in Ioi (0 : ℝ), Real.exp (-κ * z) * gFun (s / (1 + s * z))) = W s := by
  intro gFun s hs
  by_cases hs0 : s = 0
  · subst hs0
    simp [gFun]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    simp only [hs0, ↓reduceIte]
    let arg (z : ℝ) : ℝ := s / (1 + s * z)
    have harg_mem {z : ℝ} (hz : 0 ≤ z) : arg z ∈ Icc 0 h := by
      have hden : 0 < 1 + s * z := by positivity
      exact ⟨div_nonneg hs_pos.le hden.le,
        (div_le_iff₀ hden).mpr (by nlinarith [hs.2, mul_nonneg hs_pos.le hz])⟩
    have harg_deriv {z : ℝ} (hz : 0 ≤ z) :
        HasDerivAt arg (-(s ^ 2) / (1 + s * z) ^ 2) z := by
      have hden : 1 + s * z ≠ 0 := by positivity
      have h1 : HasDerivAt (fun t => 1 + s * t) s z := by
        have ha := (hasDerivAt_const z (1 : ℝ)).add ((hasDerivAt_id z).const_mul s)
        simpa only [Pi.add_def, id_eq, zero_add, mul_one] using ha
      convert (hasDerivAt_const z s).fun_div h1 hden using 1
      ring
    let F (z : ℝ) : ℝ := -Real.exp (-κ * z) * W (arg z)
    have hF_deriv : ∀ z ∈ Ici (0 : ℝ),
        HasDerivAt F (κ * (Real.exp (-κ * z) * gFun (arg z))) z := by
      intro z hz
      have h1 : HasDerivAt (fun t => -Real.exp (-κ * t)) (κ * Real.exp (-κ * z)) z := by
        have hlin : HasDerivAt (fun t => -κ * t) (-κ) z := by
          simpa using (hasDerivAt_id z).const_mul (-κ)
        convert (hlin.exp).neg using 1
        ring
      have h2 : HasDerivAt (fun t => W (arg t))
          (W' (arg z) * (-(s ^ 2) / (1 + s * z) ^ 2)) z :=
        (hW' (arg z) ⟨div_pos hs_pos (by have hz' : 0 ≤ z := hz; positivity),
          (harg_mem hz).2⟩).comp z (harg_deriv hz)
      have h3 := h1.mul h2
      refine h3.congr_deriv ?_
      dsimp [gFun, arg]
      have hz' : 0 ≤ z := hz
      have hden : 1 + s * z ≠ 0 := by positivity
      field_simp [hκ.ne', hden]
      ring
    have hF_tendsto : Tendsto F atTop (𝓝 0) := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hW
      have hbound : ∀ᶠ z in atTop, ‖F z‖ ≤ M * Real.exp (-κ * z) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
        have hW_le := hM (arg z) (harg_mem hz)
        rw [norm_mul, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (mul_le_mul_of_nonneg_left hW_le (Real.exp_pos _).le).trans_eq (mul_comm _ _)
      have hlim : Tendsto (fun z => M * Real.exp (-κ * z)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := M)).mul
          (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hκ)))
      exact squeeze_zero_norm' hbound hlim
    have hcont : ContinuousOn (fun z => κ * (Real.exp (-κ * z) * gFun (arg z))) (Ici 0) := by
      intro z hz
      have hz' : 0 ≤ z := hz
      have harg_c : ContinuousAt arg z :=
        continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
          (by positivity)
      have hW_c : ContinuousWithinAt (fun t => W (arg t)) (Ici 0) z :=
        (hW (arg z) (harg_mem hz)).comp harg_c.continuousWithinAt (fun t ht => harg_mem ht)
      have hW'_c : ContinuousWithinAt (fun t => W' (arg t)) (Ici 0) z :=
        (hW'c (arg z) (harg_mem hz)).comp harg_c.continuousWithinAt (fun t ht => harg_mem ht)
      have hg_c : ContinuousWithinAt (fun t => gFun (arg t)) (Ici 0) z :=
        (((harg_c.continuousWithinAt.pow 2).mul hW'_c).div_const κ).add hW_c
      exact (continuousAt_const.continuousWithinAt).mul
        (((Real.continuous_exp.continuousAt.comp
          (continuousAt_const.mul continuousAt_id)).continuousWithinAt).mul hg_c)
    have hint : IntegrableOn (fun z => κ * (Real.exp (-κ * z) * gFun (arg z))) (Ioi 0) := by
      obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((((continuousOn_id.pow 2).mul hW'c).div_const κ).add hW)
      have hdom : IntegrableOn (fun z => κ * Mg * Real.exp (-κ * z)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (neg_neg_of_pos hκ) 0).const_mul _
      refine hdom.mono' ?_ ?_
      · exact (hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        rw [norm_mul, norm_mul, Real.norm_of_nonneg hκ.le, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hg_le : ‖gFun (arg z)‖ ≤ Mg := by
          dsimp [gFun]
          exact hMg (arg z) (harg_mem (le_of_lt hz))
        calc
          κ * (Real.exp (-κ * z) * ‖gFun (arg z)‖) ≤ κ * (Real.exp (-κ * z) * Mg) := by
            gcongr
          _ = κ * Mg * Real.exp (-κ * z) := by ring
    have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hint hF_tendsto
    have hI_simp : (∫ z in Ioi (0 : ℝ), κ * (Real.exp (-κ * z) * gFun (arg z))) =
        κ * ∫ z in Ioi (0 : ℝ), Real.exp (-κ * z) * gFun (arg z) := by
      rw [integral_const_mul]
    rw [← hI_simp, hI]
    simp [F, arg]

theorem tailKernelMap_of_deriv {h κ : ℝ} (hh : 0 ≤ h) (hκ : 0 < κ)
    {W W' : ℝ → ℝ} (hW : ContinuousOn W (Icc 0 h))
    (hW' : ∀ s, HasDerivAt W (W' s) s)
    (hW'c : ContinuousOn W' (Icc 0 h)) :
    let gFun : ℝ → ℝ := fun s => s ^ 2 * W' s / κ + W s
    ∀ s ∈ Icc 0 h,
      (if s = 0 then gFun 0
       else κ * ∫ z in Ioi (0 : ℝ), Real.exp (-κ * z) * gFun (s / (1 + s * z))) = W s :=
  tailKernelMap_of_deriv_on_segment hh hκ hW (fun s _ => hW' s) hW'c

/-- Given contraction, mass denominator, and polynomial residual bounds on `tailBox`,
constructs the unique exact tail fixed point on `[0, tailH]` for every `p ∈ tailBox`,
together with one-sided smoothness at `0`, the ODE trajectory property, and parameter continuity. -/
theorem tail_exact_of_bounds
    {dMin Lw Lψ Lℓ em ew : ℝ} {q : ℝ≥0}
    (hd : 0 < dMin) (hLw : 0 ≤ Lw) (hLψ : 0 ≤ Lψ) (hLℓ : 0 ≤ Lℓ)
    (hem : 0 ≤ em) (hew : 0 ≤ ew) (hq : q < 1)
    (hLip : Lw + tailH * Lψ + tailH ^ 2 * ((3 - beta 0) / (2 * dMin ^ 2) + 1 / (b 0 * dMin)) * Lℓ ≤ (q : ℝ))
    (hball : (q : ℝ) * 1 + (ew + Lℓ * tailH * em) ≤ 1)
    (W W' : Parameter → ℝ → ℝ)
    (hW' : ∀ p ∈ tailBox, ∀ s, HasDerivAt (W p) (W' p s) s)
    (hW'c : ∀ p ∈ tailBox, ContinuousOn (W' p) (Icc 0 tailH))
    (seedW : Parameter → C(Icc (0 : ℝ) tailH, ℝ))
    (hseedW_cont : ContinuousOn seedW tailBox)
    (hseedW_eq : ∀ p ∈ tailBox, ∀ s, seedW p (projIcc 0 tailH tailH_pos.le s) =
      W p (projIcc 0 tailH tailH_pos.le s))
    (hD : ∀ p ∈ tailBox, ∀ w ∈ closedBall (seedW p) 1, ∀ s ∈ Icc (0 : ℝ) tailH,
      dMin ≤ tailMassDenominator 0 (tailArcSpeed tailH_pos.le (p 2) w) s)
    (hForce : ∀ (p : Parameter) (hp : p ∈ tailBox), ∀ w ∈ closedBall (seedW p) 1, ∀ v ∈ closedBall (seedW p) 1,
      ∀ s ∈ Icc (0 : ℝ) tailH,
      letI : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
      |tailNonlinearValue tailH_pos.le 0 (p 1) (p 2) w s -
          tailNonlinearValue tailH_pos.le 0 (p 1) (p 2) v s| ≤
        Lw * |w (projIcc 0 tailH tailH_pos.le s) - v (projIcc 0 tailH tailH_pos.le s)| +
        Lψ * |tailArcSpeed tailH_pos.le (p 2) w s - tailArcSpeed tailH_pos.le (p 2) v s| +
        Lℓ * |tailArcLog tailH_pos.le 0 (p 1) (p 2) w s - tailArcLog tailH_pos.le 0 (p 1) (p 2) v s|)
    (hSeedErr : ∀ (p : Parameter) (hp : p ∈ tailBox), ∀ s ∈ Icc (0 : ℝ) tailH,
      letI : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
      let κ := tailStiffness 0 (p 1)
      |(s ^ 2 * W' p s / κ + W p s) -
          tailNonlinearValue tailH_pos.le 0 (p 1) (p 2) (seedW p) s| ≤ ew + Lℓ * tailH * em) :
    ∃ w : Parameter → C(Icc (0 : ℝ) tailH, ℝ),
      (∀ p ∈ tailBox, w p ∈ closedBall (seedW p) 1 ∧
        dist (w p) (seedW p) ≤ (ew + Lℓ * tailH * em) / (1 - (q : ℝ))) ∧
      ContinuousOn w tailBox ∧
      (∀ p ∈ tailBox, ∀ s ∈ Icc (0 : ℝ) tailH,
        dMin ≤ tailMassDenominator 0 (tailArcSpeed tailH_pos.le (p 2) (w p)) s) ∧
      (∀ (p : Parameter) (hp : p ∈ tailBox),
        letI : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
        let Wf := (w p) ∘ projIcc 0 tailH tailH_pos.le
        let ψ := tailSpeed (p 2) Wf
        let P := tailLogDensity 0 (p 1) ψ
        ContDiffWithinAt ℝ ∞ P (Ici 0) 0 ∧ ContDiffWithinAt ℝ ∞ ψ (Ici 0) 0 ∧
          ContDiffWithinAt ℝ ∞ Wf (Ici 0) 0) ∧
      (∀ (p : Parameter) (hp : p ∈ tailBox), ∀ t : ℝ, -1 / t ∈ Ioo (0 : ℝ) tailH →
        letI : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
        HasDerivAt (reconstructedTailState tailH_pos.le 0 (p 1) (p 2) (w p))
          (tailField 0 t (reconstructedTailState tailH_pos.le 0 (p 1) (p 2) (w p) t)) t) := by
  have hb0 : 0 < b 0 := by rw [b_zero]; norm_num
  have hβ0 : beta 0 ≤ 3 := by rw [beta_zero]; norm_num
  have hδ_pos : 0 ≤ ew + Lℓ * tailH * em :=
    add_nonneg hew (mul_nonneg (mul_nonneg hLℓ tailH_pos.le) hem)
  have hex : ∀ p : tailBox, ∃ w g : C(Icc (0 : ℝ) tailH, ℝ), w ∈ closedBall (seedW p.1) 1 ∧
      dist w (seedW p.1) ≤ (ew + Lℓ * tailH * em) / (1 - (q : ℝ)) ∧
      (letI : ProfileNormalization := ⟨p.1 0, tailBox_eps_pos p.2⟩
       tailKernelMap tailH_pos.le (tailStiffness_pos (logA := p.1 1) hb0.ne') g = w) ∧
      (∀ s ∈ Icc (0 : ℝ) tailH, dMin ≤ tailMassDenominator 0 (tailArcSpeed tailH_pos.le (p.1 2) w) s) ∧
      (∀ s ∈ Icc (0 : ℝ) tailH,
        letI : ProfileNormalization := ⟨p.1 0, tailBox_eps_pos p.2⟩
        g (projIcc 0 tailH tailH_pos.le s) = tailNonlinearValue tailH_pos.le 0 (p.1 1) (p.1 2) w s) := by
    intro p
    letI : ProfileNormalization := ⟨p.1 0, tailBox_eps_pos p.2⟩
    have hδ_bound : dist (tailKernelMap tailH_pos.le (tailStiffness_pos (logA := p.1 1) hb0.ne')
        (tailNonlinearMap tailH_pos.le hb0.ne' (p.1 1) (p.1 2) (seedW p.1) (fun s hs =>
          (hd.trans_le (hD p.1 p.2 (seedW p.1) (mem_closedBall_self zero_le_one) s hs)).ne')))
        (seedW p.1) ≤ ew + Lℓ * tailH * em := by
      let Wf := W p.1
      let Wf' := W' p.1
      let κ := tailStiffness 0 (p.1 1)
      have hκ : 0 < κ := tailStiffness_pos hb0.ne'
      have hWf_cont : ContinuousOn Wf (Icc 0 tailH) :=
        (continuous_iff_continuousAt.mpr fun x => (hW' p.1 p.2 x).continuousAt).continuousOn
      let gW : C(Icc (0 : ℝ) tailH, ℝ) :=
        ⟨fun s => (s : ℝ) ^ 2 * Wf' s / κ + Wf s, by
          have h1 : ContinuousOn (fun s : ℝ => s ^ 2 * Wf' s / κ + Wf s) (Icc 0 tailH) :=
            (((continuousOn_id.pow 2).mul (hW'c p.1 p.2)).div_const κ).add hWf_cont
          exact continuousOn_iff_continuous_restrict.mp h1⟩
      have hKW : tailKernelMap tailH_pos.le hκ gW = seedW p.1 := by
        ext s
        have hker := tailKernelMap_of_deriv tailH_pos.le hκ hWf_cont (hW' p.1 p.2) (hW'c p.1 p.2) s s.2
        have heq_fun : tailKernelMap tailH_pos.le hκ gW s =
            (if (s : ℝ) = 0 then (gW ⟨0, ⟨le_rfl, tailH_pos.le⟩⟩ : ℝ)
             else κ * ∫ z in Ioi (0 : ℝ), Real.exp (-κ * z) *
               gW (projIcc 0 tailH tailH_pos.le ((s : ℝ) / (1 + (s : ℝ) * z)))) := by
          by_cases hs0 : (s : ℝ) = 0
          · have hs' : s = ⟨0, ⟨le_rfl, tailH_pos.le⟩⟩ := Subtype.ext hs0
            subst hs'
            simp only [↓reduceIte]
            change tailKernel κ (fun x => gW (projIcc 0 tailH tailH_pos.le x)) 0 = _
            rw [tailKernel_at_zero hκ]
            simp
          · simp only [hs0, ↓reduceIte, tailKernelMap, ContinuousMap.coe_mk,
              Function.comp_apply, tailKernel, neg_mul]
        rw [heq_fun]
        have hcongr : (if (s : ℝ) = 0 then (gW ⟨0, ⟨le_rfl, tailH_pos.le⟩⟩ : ℝ)
            else κ * ∫ z in Ioi (0 : ℝ), Real.exp (-κ * z) *
              gW (projIcc 0 tailH tailH_pos.le ((s : ℝ) / (1 + (s : ℝ) * z)))) =
            (if (s : ℝ) = 0 then (0 : ℝ) ^ 2 * Wf' 0 / κ + Wf 0
             else κ * ∫ z in Ioi (0 : ℝ), Real.exp (-κ * z) *
               (((s : ℝ) / (1 + (s : ℝ) * z)) ^ 2 * Wf' ((s : ℝ) / (1 + (s : ℝ) * z)) / κ +
                 Wf ((s : ℝ) / (1 + (s : ℝ) * z)))) := by
          split_ifs with hs0
          · change (0 : ℝ) ^ 2 * Wf' 0 / κ + Wf 0 = (0 : ℝ) ^ 2 * Wf' 0 / κ + Wf 0
            rfl
          · congr 1
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
            have hmem : (s : ℝ) / (1 + (s : ℝ) * z) ∈ Icc 0 tailH := by
              have hs0' : 0 ≤ (s : ℝ) := s.2.1
              have hden : 0 < 1 + (s : ℝ) * z := by linarith [mul_nonneg hs0' hz.le]
              exact ⟨div_nonneg hs0' hden.le,
                (div_le_iff₀ hden).mpr (by nlinarith [s.2.2, mul_nonneg hs0' hz.le])⟩
            rw [projIcc_of_mem tailH_pos.le hmem]
            rfl
        rw [hcongr, hker]
        have hsp := hseedW_eq p.1 p.2 s
        simpa [projIcc_of_mem tailH_pos.le s.2] using hsp.symm
      calc
        dist (tailKernelMap tailH_pos.le (tailStiffness_pos (logA := p.1 1) hb0.ne')
            (tailNonlinearMap tailH_pos.le hb0.ne' (p.1 1) (p.1 2) (seedW p.1)
              (fun s hs => (hd.trans_le (hD p.1 p.2 (seedW p.1) (mem_closedBall_self zero_le_one) s hs)).ne')))
            (seedW p.1)
          = dist (tailKernelMap tailH_pos.le (tailStiffness_pos (logA := p.1 1) hb0.ne')
              (tailNonlinearMap tailH_pos.le hb0.ne' (p.1 1) (p.1 2) (seedW p.1)
                (fun s hs => (hd.trans_le (hD p.1 p.2 (seedW p.1) (mem_closedBall_self zero_le_one) s hs)).ne')))
              (tailKernelMap tailH_pos.le hκ gW) := by rw [hKW]
        _ ≤ dist (tailNonlinearMap tailH_pos.le hb0.ne' (p.1 1) (p.1 2) (seedW p.1)
              (fun s hs => (hd.trans_le (hD p.1 p.2 (seedW p.1) (mem_closedBall_self zero_le_one) s hs)).ne')) gW :=
            tailKernelMap_nonexpansive tailH_pos.le hκ _ gW
        _ ≤ ew + Lℓ * tailH * em := by
          refine (ContinuousMap.dist_le hδ_pos).mpr fun s => ?_
          rw [Real.dist_eq, tailNonlinearMap_apply, abs_sub_comm]
          exact hSeedErr p.1 p.2 s s.2
    exact exists_exact_tail_of_contraction_bounds tailH_pos.le hb0 hβ0 hd zero_le_one
      hLψ hLℓ (seedW p.1) hq (hD p.1 p.2) (hForce p.1 p.2) ⟨hLw, hLip⟩ hδ_bound hball
  classical
  let w : Parameter → C(Icc (0 : ℝ) tailH, ℝ) := fun p =>
    if hp : p ∈ tailBox then Classical.choose (hex ⟨p, hp⟩) else 0
  have hw_spec (p : tailBox) := Classical.choose_spec (hex p)
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases hw_spec ⟨p, hp⟩ with ⟨g, hg_mem, hdist, -⟩
    exact ⟨by simpa [w, hp] using hg_mem, by simpa [w, hp] using hdist⟩
  · -- Continuity on `tailBox` via `continuous_of_uniform_fixedPoints`?
    -- Note: `seedW p` varies with `p`, so we shift to `u p := w p - seedW p` in `closedBall 0 1`!
    let F (p : tailBox) (v : C(Icc (0 : ℝ) tailH, ℝ)) : C(Icc (0 : ℝ) tailH, ℝ) :=
      letI : ProfileNormalization := ⟨p.1 0, tailBox_eps_pos p.2⟩
      tailKernelMap tailH_pos.le (tailStiffness_pos (logA := p.1 1) hb0.ne')
        (tailNonlinearOperator (logA := p.1 1) tailH_pos.le hb0 hd (seedW p.1) (hD p.1 p.2)
          (v + seedW p.1)) - seedW p.1
    have hF_lip (p : tailBox) : LipschitzOnWith q (F p) (closedBall 0 1) := by
      letI : ProfileNormalization := ⟨p.1 0, tailBox_eps_pos p.2⟩
      have hK := tailNonlinearOperator_lipschitz (logA := p.1 1) tailH_pos.le hb0 hβ0 hd hLψ hLℓ
        (seedW p.1) (hD p.1 p.2) (hForce p.1 p.2) ⟨hLw, hLip⟩
      have hker := tailKernelMap_nonexpansive tailH_pos.le (tailStiffness_pos (logA := p.1 1) hb0.ne')
      apply LipschitzOnWith.of_dist_le_mul
      intro u hu v hv
      have hu' : u + seedW p.1 ∈ closedBall (seedW p.1) 1 := by
        simpa [mem_closedBall, dist_eq_norm] using hu
      have hv' : v + seedW p.1 ∈ closedBall (seedW p.1) 1 := by
        simpa [mem_closedBall, dist_eq_norm] using hv
      dsimp [F]
      rw [dist_sub_right]
      calc
        dist (tailKernelMap _ _ (tailNonlinearOperator _ _ _ _ _ (u + seedW p.1)))
            (tailKernelMap _ _ (tailNonlinearOperator _ _ _ _ _ (v + seedW p.1)))
            ≤ dist (tailNonlinearOperator _ _ _ _ _ (u + seedW p.1))
                (tailNonlinearOperator _ _ _ _ _ (v + seedW p.1)) := hker _ _
        _ ≤ (q : ℝ) * dist (u + seedW p.1) (v + seedW p.1) := hK.dist_le_mul _ hu' _ hv'
        _ = (q : ℝ) * dist u v := by simp [dist_eq_norm]
    let u (p : tailBox) : C(Icc (0 : ℝ) tailH, ℝ) := w p.1 - seedW p.1
    have hu_mem (p : tailBox) : u p ∈ closedBall 0 1 := by
      rcases hw_spec p with ⟨g, hg_mem, -⟩
      have hw1 : w p.1 ∈ closedBall (seedW p.1) 1 := by simpa [w, p.2] using hg_mem
      simpa [u, mem_closedBall, dist_eq_norm] using hw1
    have hu_fix (p : tailBox) : F p (u p) = u p := by
      letI : ProfileNormalization := ⟨p.1 0, tailBox_eps_pos p.2⟩
      rcases hw_spec p with ⟨g, hg_mem, -, hfix, -, hforce⟩
      have hw1 : w p.1 ∈ closedBall (seedW p.1) 1 := by simpa [w, p.2] using hg_mem
      have hOp : tailNonlinearOperator (logA := p.1 1) tailH_pos.le hb0 hd (seedW p.1) (hD p.1 p.2)
          (u p + seedW p.1) = tailNonlinearMap tailH_pos.le hb0.ne' (p.1 1) (p.1 2) (w p.1)
            (fun s hs => (hd.trans_le (hD p.1 p.2 (w p.1) hw1 s hs)).ne') := by
        have huw : u p + seedW p.1 = w p.1 := by dsimp [u]; abel
        rw [huw]
        exact tailNonlinearOperator_eq_map tailH_pos.le hb0 hd (hD p.1 p.2) hw1
      have hg_eq : g =
          tailNonlinearMap tailH_pos.le hb0.ne' (p.1 1) (p.1 2) (w p.1)
            (fun s hs => (hd.trans_le (hD p.1 p.2 (w p.1) hw1 s hs)).ne') := by
        ext s
        have hg := hforce s s.2
        have hw_eq : Classical.choose (hex p) = w p.1 := by simp [w, p.2]
        rw [hw_eq] at hg
        simpa [tailNonlinearMap_apply, projIcc_of_mem tailH_pos.le s.2] using hg
      dsimp [F]
      rw [hOp, ← hg_eq]
      have hw_eq : Classical.choose (hex p) = w p.1 := by simp [w, p.2]
      rw [hfix, hw_eq]
    have hF_cont : ∀ v ∈ closedBall (0 : C(Icc (0 : ℝ) tailH, ℝ)) 1,
        Continuous (fun p : tailBox => F p v) := by
      intro v hv
      letI : ProfileNormalization := ⟨1, one_pos⟩
      have hseedC : Continuous (fun p : tailBox => seedW p.1) :=
        continuousOn_iff_continuous_domRestrict.mp hseedW_cont
      have hvsC : Continuous (fun p : tailBox => v + seedW p.1) := continuous_const.add hseedC
      have hv_mem (p : tailBox) : v + seedW p.1 ∈ closedBall (seedW p.1) 1 := by
        simpa [mem_closedBall, dist_eq_norm] using hv
      have hnonlinC : Continuous (fun p : tailBox =>
          letI : ProfileNormalization := ⟨p.1 0, tailBox_eps_pos p.2⟩
          tailNonlinearOperator (logA := p.1 1) tailH_pos.le hb0 hd (seedW p.1) (hD p.1 p.2)
            (v + seedW p.1)) := by
        have heq : (fun p : tailBox =>
            letI : ProfileNormalization := ⟨p.1 0, tailBox_eps_pos p.2⟩
            tailNonlinearOperator (logA := p.1 1) tailH_pos.le hb0 hd (seedW p.1) (hD p.1 p.2)
              (v + seedW p.1)) =
            fun p : tailBox =>
              letI : ProfileNormalization := ⟨p.1 0, tailBox_eps_pos p.2⟩
              tailNonlinearMap tailH_pos.le hb0.ne' (p.1 1) (p.1 2) (v + seedW p.1)
                (fun s hs => (hd.trans_le (hD p.1 p.2 _ (hv_mem p) s hs)).ne') := by
          funext p
          letI : ProfileNormalization := ⟨p.1 0, tailBox_eps_pos p.2⟩
          exact tailNonlinearOperator_eq_map tailH_pos.le hb0 hd (hD p.1 p.2) (hv_mem p)
        rw [heq]
        apply ContinuousMap.continuous_of_continuous_uncurry
        let I := Icc (0 : ℝ) tailH
        let s (x : tailBox × I) : ℝ := x.2
        have hs : Continuous s := continuous_subtype_val.comp continuous_snd
        have hBC : Continuous (fun x : tailBox × I => x.1.1 2) :=
          (continuous_apply 2).comp (continuous_subtype_val.comp continuous_fst)
        have hAC : Continuous (fun x : tailBox × I => x.1.1 1) :=
          (continuous_apply 1).comp (continuous_subtype_val.comp continuous_fst)
        have hepsC : Continuous (fun x : tailBox × I => x.1.1 0) :=
          (continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)
        have hwsC : Continuous (fun x : tailBox × I => v + seedW x.1.1) :=
          hvsC.comp continuous_fst
        have hψ := continuous_tailArcSpeed tailH_pos.le hBC hs hwsC
        have hγ : ∀ (_ : tailBox), gamma - 0 ≠ 0 := fun _ => by norm_num [gamma]
        have hb : ∀ (_ : tailBox), b 0 ≠ 0 := fun _ => hb0.ne'
        have hd' : ∀ p : tailBox, ∀ z ∈ Icc (0 : ℝ) tailH,
            tailMassDenominator 0 (tailArcSpeed tailH_pos.le (p.1 2) (v + seedW p.1)) z ≠ 0 :=
          fun p z hz => (hd.trans_le (hD p.1 p.2 _ (hv_mem p) z hz)).ne'
        have hlog := continuous_tailArcLog tailH_pos.le (logA := fun x : tailBox × I => x.1.1 1)
          continuous_const hBC hs hwsC (fun x => x.2.2) (fun x => hγ x.1) (fun x => hb x.1) (fun x => hd' x.1)
        have hD' (x : tailBox × I) : 1 + s x * tailArcSpeed tailH_pos.le (x.1.1 2) (v + seedW x.1.1) (s x) / b 0 ≠ 0 :=
          hd' x.1 _ x.2.2
        have hw_eval : Continuous (fun x : tailBox × I => (v + seedW x.1.1) (projIcc 0 tailH tailH_pos.le (s x))) :=
          continuous_eval.comp (hwsC.prodMk (continuous_projIcc (a := 0) (b := tailH) (h := tailH_pos.le) |>.comp hs))
        change Continuous (fun x : tailBox × I =>
          letI : ProfileNormalization := ⟨x.1.1 0, tailBox_eps_pos x.1.2⟩
          tailNonlinearValue tailH_pos.le 0 (x.1.1 1) (x.1.1 2) (v + seedW x.1.1) (s x))
        unfold tailNonlinearValue tailRelativeForce tailF tailViscousScale epsilon
        dsimp only
        fun_prop (disch := first | exact hD' ‹_› | exact hb0.ne')
      have hκC : Continuous (fun p : tailBox =>
          @tailStiffness ⟨p.1 0, tailBox_eps_pos p.2⟩ 0 (p.1 1)) := by
        unfold tailStiffness tailViscousScale epsilon
        dsimp only
        have heps : Continuous (fun p : tailBox => p.1 0) :=
          (continuous_apply 0).comp continuous_subtype_val
        have hlogA : Continuous (fun p : tailBox => p.1 1) :=
          (continuous_apply 1).comp continuous_subtype_val
        have hne : ∀ p : tailBox, 2 * p.1 0 * Real.exp ((0 - 1) * p.1 1) ≠ 0 := fun p => by
          have := tailBox_eps_pos p.2
          positivity
        exact continuous_const.div
          ((continuous_const.mul heps).mul (Real.continuous_exp.comp (continuous_const.mul hlogA)))
          hne
      have hκ_pos : ∀ p : tailBox, 0 <
          @tailStiffness ⟨p.1 0, tailBox_eps_pos p.2⟩ 0 (p.1 1) := fun p =>
        @tailStiffness_pos ⟨p.1 0, tailBox_eps_pos p.2⟩ 0 (p.1 1) hb0.ne'
      have hker := @continuous_tailKernelMap ⟨1, one_pos⟩ _ _ _ _ tailH_pos.le _ hκ_pos hκC _ hnonlinC
      exact hker.sub hseedC
    have huC : Continuous u := by
      letI : ProfileNormalization := ⟨1, one_pos⟩
      exact continuous_of_uniform_fixedPoints hq hF_lip hu_mem hu_fix hF_cont
    have hwC : Continuous (fun p : tailBox => w p.1) := by
      have : (fun p : tailBox => w p.1) = fun p => u p + seedW p.1 := by
        funext p; dsimp [u]; abel
      rw [this]
      exact huC.add (continuousOn_iff_continuous_domRestrict.mp hseedW_cont)
    exact continuousOn_iff_continuous_domRestrict.mpr (hwC.congr fun p => by simp [w, p.2])
  · intro p hp s hs
    rcases hw_spec ⟨p, hp⟩ with ⟨g, -, -, -, hd_g, -⟩
    simpa [w, hp] using hd_g s hs
  · intro p hp
    letI : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
    rcases hw_spec ⟨p, hp⟩ with ⟨g, -, -, hfix, hd_g, hforce⟩
    have hw_eq : Classical.choose (hex ⟨p, hp⟩) = w p := by simp [w, hp]
    rw [hw_eq] at hfix hd_g hforce
    exact tailKernel_fixedPoint_smooth_at_zero tailH_pos hb0.ne' hfix
      (fun s hs => (hd.trans_le (hd_g s hs)).ne') hforce
  · intro p hp t ht
    letI : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
    rcases hw_spec ⟨p, hp⟩ with ⟨g, -, -, hfix, hd_g, hforce⟩
    have hw_eq : Classical.choose (hex ⟨p, hp⟩) = w p := by simp [w, hp]
    rw [hw_eq] at hfix hd_g hforce
    exact reconstructedTailState_hasDerivAt tailH_pos.le hb0.ne' hfix
      (fun s hs => (hd.trans_le (hd_g s hs)).ne') hforce ht

end

end ConstantViscosity
