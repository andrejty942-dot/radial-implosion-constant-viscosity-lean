import RadialImplosion.CenterWeightedNorm
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.RingTheory.PowerSeries.Basic

namespace RadialImplosion.Center

noncomputable section

open PowerSeries
open scoped ENNReal

private def scaleCoeff (p : PowerSeries ℂ) (n : ℕ) : ℂ :=
  coeff n p * (1 / 2 : ℂ) ^ n

private theorem norm_scaleCoeff (p : PowerSeries ℂ) (n : ℕ) :
    ‖scaleCoeff p n‖ = centerWeightedTerm (fun k => coeff k p) n := by
  simp [scaleCoeff, centerWeightedTerm, norm_pow]

private theorem memLp_coeff_iff (p : PowerSeries ℂ) :
    Memℓp (scaleCoeff p) 1 ↔ Summable (centerWeightedTerm (fun k => coeff k p)) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, norm_scaleCoeff]

/-- The coefficient algebra used in Appendix A, with radius (1/2). -/
def centerSeriesRing : Subring (PowerSeries ℂ) where
  carrier := {p | Summable (centerWeightedTerm (fun n => coeff n p))}
  zero_mem' := by
    change Summable (fun n : ℕ => ‖coeff n (0 : PowerSeries ℂ)‖ * (1 / 2 : ℝ) ^ n)
    simp
  one_mem' := by
    change Summable (centerWeightedTerm (fun n => coeff n (1 : PowerSeries ℂ)))
    have h (n : ℕ) (hn : n ≠ 0) : centerWeightedTerm (fun n => coeff n (1 : PowerSeries ℂ)) n = 0 := by
      simp [centerWeightedTerm, PowerSeries.coeff_one, hn]
    exact summable_of_ne_finset_zero (s := {0}) (fun n hn => h n (by simpa using hn))
  add_mem' {p q} hp hq := by
    change Summable (centerWeightedTerm (fun n => coeff n (p + q)))
    apply (hp.add hq).of_nonneg_of_le (fun n => by unfold centerWeightedTerm; positivity)
    intro n
    simp only [centerWeightedTerm, map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
  neg_mem' {p} hp := by
    change Summable (fun n => ‖coeff n p‖ * (1 / 2 : ℝ) ^ n) at hp
    change Summable (fun n => ‖coeff n (-p)‖ * (1 / 2 : ℝ) ^ n)
    simpa only [map_neg, norm_neg] using hp
  mul_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    simpa only [PowerSeries.coeff_mul] using (centerWeighted_mul hp hq).1

abbrev CenterSeries := ↥centerSeriesRing

private def toLp : CenterSeries →+ lp (fun _ : ℕ => ℂ) 1 where
  toFun p := ⟨scaleCoeff p, (memLp_coeff_iff p).2 p.2⟩
  map_zero' := by
    apply Subtype.ext
    funext n
    simp [scaleCoeff]
  map_add' p q := by
    apply Subtype.ext
    funext n
    change scaleCoeff ((p : PowerSeries ℂ) + q) n = scaleCoeff p n + scaleCoeff q n
    simp only [scaleCoeff, map_add, add_mul]

private theorem toLp_apply (p : CenterSeries) (n : ℕ) :
    toLp p n = scaleCoeff p n := rfl

private theorem toLp_injective : Function.Injective toLp := by
  intro p q he
  apply Subtype.ext
  ext n
  have hn := congrArg (fun z : lp (fun _ : ℕ => ℂ) 1 => z n) he
  simp only [toLp_apply, scaleCoeff] at hn
  exact mul_right_cancel₀ (pow_ne_zero n (by norm_num)) hn

private theorem toLp_surjective : Function.Surjective toLp := by
  intro f
  let p := PowerSeries.mk (fun n => f n / (1 / 2 : ℂ) ^ n)
  have hp (n : ℕ) : scaleCoeff p n = f n := by
    simp only [p, scaleCoeff, coeff_mk]
    rw [div_mul_cancel₀ _ (pow_ne_zero n (by norm_num))]
  refine ⟨⟨p, (memLp_coeff_iff p).1 ?_⟩, ?_⟩
  · have he : scaleCoeff p = fun n => f n := funext hp
    rw [he]
    exact lp.memℓp f
  · apply Subtype.ext
    exact funext hp

instance : NormedAddCommGroup CenterSeries :=
  NormedAddCommGroup.induced _ _ toLp toLp_injective

theorem centerSeries_norm (p : CenterSeries) :
    ‖p‖ = centerWeightedNorm (fun n => coeff n (p : PowerSeries ℂ)) := by
  change ‖toLp p‖ = _
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one, toLp_apply,
    norm_scaleCoeff, centerWeightedNorm]

instance : NormedCommRing CenterSeries where
  dist_eq := by intros; rw [dist_eq_norm_neg_add]
  norm_mul_le p q := by
    rw [centerSeries_norm, centerSeries_norm, centerSeries_norm]
    simpa only [Subring.coe_mul, PowerSeries.coeff_mul] using (centerWeighted_mul p.2 q.2).2

instance : CompleteSpace CenterSeries := by
  let e := Equiv.ofBijective toLp ⟨toLp_injective, toLp_surjective⟩
  have he : Isometry (e : CenterSeries → _) := Isometry.of_dist_eq fun _ _ => rfl
  exact (show CenterSeries ≃ᵢ lp (fun _ : ℕ => ℂ) 1 from ⟨e, he⟩).completeSpace_iff.2 inferInstance

/-- Constant and independent-variable series with the manuscript's
normalization of the weighted norm. -/
def centerSeriesConstant (c : ℂ) : CenterSeries :=
  ⟨C c, by
    change Summable (centerWeightedTerm (fun n => coeff n (C c)))
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have hn' : n ≠ 0 := by simpa using hn
    simp [centerWeightedTerm, coeff_C, hn']⟩

def centerSeriesVariable : CenterSeries :=
  ⟨X, by
    change Summable (centerWeightedTerm (fun n => coeff n (X : PowerSeries ℂ)))
    apply summable_of_ne_finset_zero (s := {1})
    intro n hn
    have hn' : n ≠ 1 := by simpa using hn
    simp [centerWeightedTerm, coeff_X, hn']⟩

theorem centerSeriesConstant_norm (c : ℂ) : ‖centerSeriesConstant c‖ = ‖c‖ := by
  rw [centerSeries_norm]
  unfold centerWeightedNorm
  rw [tsum_eq_single 0]
  · simp [centerWeightedTerm, centerSeriesConstant]
  · intro n hn
    simp [centerWeightedTerm, centerSeriesConstant, coeff_C, hn]

theorem centerSeriesVariable_norm : ‖centerSeriesVariable‖ = 1 / 2 := by
  rw [centerSeries_norm]
  unfold centerWeightedNorm
  rw [tsum_eq_single 1]
  · simp [centerWeightedTerm, centerSeriesVariable, coeff_X]
  · intro n hn
    simp [centerWeightedTerm, centerSeriesVariable, coeff_X, hn]

def centerSeriesResolvent {decay : ℂ} (hd : 1.54 ≤ decay.re) (p : CenterSeries)
    (hp : coeff 0 (p : PowerSeries ℂ) = 0) : CenterSeries :=
  ⟨PowerSeries.mk (fun n => coeff n (p : PowerSeries ℂ) / (2 * (n : ℂ) + decay)), by
    change Summable (centerWeightedTerm (fun n => coeff n (PowerSeries.mk _)))
    simp only [coeff_mk]
    exact (centerWeighted_resolvent hd hp p.2).1⟩

theorem centerSeriesResolvent_norm {decay : ℂ} (hd : 1.54 ≤ decay.re) (p : CenterSeries)
    (hp : coeff 0 (p : PowerSeries ℂ) = 0) :
    ‖centerSeriesResolvent hd p hp‖ ≤ ‖p‖ / 3.54 := by
  rw [centerSeries_norm, centerSeries_norm]
  simpa only [centerSeriesResolvent, coeff_mk] using (centerWeighted_resolvent hd hp p.2).2

private theorem norm_product_difference (a a' b b' : CenterSeries) :
    ‖a * b - a' * b'‖ ≤ ‖a‖ * ‖b - b'‖ + ‖a - a'‖ * ‖b'‖ := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

/-- Assemble the final Lipschitz inequality of Appendix A in the weighted
coefficient algebra, given the separate exponential, (J_c), and (E_c)
estimates on the coefficient ball. -/
theorem centerSeries_nonlin_step_bound {decay η : ℂ} (hd : 1.54 ≤ decay.re)
    (hη : ‖η‖ ≤ 0.931)
    {s s' j j' e e' v v' : CenterSeries}
    (hs : ‖s'‖ ≤ 0.04) (he : ‖e‖ ≤ 0.117) (hj : ‖j'‖ ≤ 0.195)
    (hv : ‖v‖ ≤ 1.036)
    (hE : ‖e - e'‖ ≤ 3 * ‖s - s'‖) (hJ : ‖j - j'‖ ≤ 0.863 * ‖s - s'‖)
    (hV : ‖v - v'‖ ≤ (1.036 * 0.862) * ‖s - s'‖) :
    let scale := centerSeriesVariable * centerSeriesConstant η
    let g := scale * (v * j) + e * s
    let g' := scale * (v' * j') + e' * s'
    ∀ (hzero : coeff 0 (g : PowerSeries ℂ) = 0) (hzero' : coeff 0 (g' : PowerSeries ℂ) = 0),
      ‖centerSeriesResolvent hd g hzero - centerSeriesResolvent hd g' hzero'‖ ≤
        0.21 * ‖s - s'‖ := by
  intro scale g g' hzero hzero'
  have hd₀ : 0 ≤ ‖s - s'‖ := norm_nonneg _
  have hscale : ‖scale‖ ≤ (1 / 2 : ℝ) * 0.931 := by
    exact (norm_mul_le _ _).trans (by
      rw [centerSeriesVariable_norm, centerSeriesConstant_norm]
      exact mul_le_mul_of_nonneg_left hη (by norm_num))
  have hJ' : ‖v * j - v' * j'‖ ≤ (1.036 * 0.863 + (1.036 * 0.862) * 0.195) * ‖s - s'‖ := by
    refine (norm_product_difference _ _ _ _).trans ?_
    calc
      _ ≤ 1.036 * (0.863 * ‖s - s'‖) + (1.036 * 0.862 * ‖s - s'‖) * 0.195 :=
        add_le_add (mul_le_mul hv hJ (norm_nonneg _) (by norm_num))
          (mul_le_mul hV hj (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  have hE' : ‖e * s - e' * s'‖ ≤ (0.117 + 3 * 0.04) * ‖s - s'‖ := by
    refine (norm_product_difference _ _ _ _).trans ?_
    calc
      _ ≤ 0.117 * ‖s - s'‖ + (3 * ‖s - s'‖) * 0.04 :=
        add_le_add (mul_le_mul_of_nonneg_right he hd₀)
          (mul_le_mul hE hs (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  have hg : ‖g - g'‖ ≤
      ((1 / 2 : ℝ) * 0.931 * (1.036 * 0.863 + (1.036 * 0.862) * 0.195) +
        (0.117 + 3 * 0.04)) * ‖s - s'‖ := by
    rw [show g - g' = scale * (v * j - v' * j') + (e * s - e' * s') by dsimp [g, g']; ring]
    calc
      _ ≤ ‖scale * (v * j - v' * j')‖ + ‖e * s - e' * s'‖ := norm_add_le _ _
      _ ≤ ‖scale‖ * ‖v * j - v' * j'‖ + ‖e * s - e' * s'‖ :=
        add_le_add (norm_mul_le _ _) le_rfl
      _ ≤ _ := by
        convert add_le_add (mul_le_mul hscale hJ' (norm_nonneg _) (by norm_num)) hE' using 1 <;> ring
  have hz : coeff 0 ((g - g' : CenterSeries) : PowerSeries ℂ) = 0 := by
    change coeff 0 ((g : PowerSeries ℂ) - (g' : PowerSeries ℂ)) = 0
    rw [map_sub, hzero, hzero', sub_self]
  have heq : centerSeriesResolvent hd g hzero - centerSeriesResolvent hd g' hzero' =
      centerSeriesResolvent hd (g - g') hz := by
    apply Subtype.ext
    ext n
    simp [centerSeriesResolvent, sub_div]
  rw [heq]
  refine (centerSeriesResolvent_norm hd _ hz).trans ?_
  let K : ℝ := (1 / 2) * 0.931 * (1.036 * 0.863 + (1.036 * 0.862) * 0.195) +
    (0.117 + 3 * 0.04)
  change ‖g - g'‖ ≤ K * ‖s - s'‖ at hg
  calc
    _ ≤ (K * ‖s - s'‖) / 3.54 := div_le_div_of_nonneg_right hg (by norm_num)
    _ = (K / 3.54) * ‖s - s'‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [K]) hd₀

end

end RadialImplosion.Center
