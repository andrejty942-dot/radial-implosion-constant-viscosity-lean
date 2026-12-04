module

public import RadialImplosion.TailMass
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set

namespace RadialImplosion

noncomputable section

theorem tailSpeed_difference_bound {B h s δ : ℝ} {w v : ℝ → ℝ}
    (hs : s ∈ Icc (0 : ℝ) h)
    (hw : Continuous w) (hv : Continuous v)
    (hd : ∀ t ∈ Icc (0 : ℝ) h, |w t - v t| ≤ δ) :
    |tailSpeed B w s - tailSpeed B v s| ≤ s * δ := by
  unfold tailSpeed
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hw.intervalIntegrable 0 s) (hv.intervalIntegrable 0 s)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := s) (C := δ) (f := fun t => w t - v t) (fun t ht => by
      rw [uIoc_of_le hs.1] at ht
      exact hd t ⟨ht.1.le, ht.2.trans hs.2⟩)
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1, mul_comm] using hint

private theorem log_difference_bound {x y d : ℝ} (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / d := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Ici d) (f := Real.log) (f' := fun z => z⁻¹) (C := d⁻¹)
    (fun z hz => (Real.hasDerivAt_log (ne_of_gt (hd.trans_le hz))).hasDerivWithinAt)
    (fun z hz => by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hd.trans_le hz))]
      exact inv_anti₀ hd hz) (convex_Ici d) hy hx
  simpa only [Real.norm_eq_abs, div_eq_mul_inv, mul_comm] using h

/-- The reconstructed mass variable has the quadratic Lipschitz factor
used by the bounded-tail contraction in Appendix B. -/
theorem tailLogDensity_difference_bound {θ logA h s δ d : ℝ} {ψ φ : ℝ → ℝ}
    (hs : s ∈ Icc (0 : ℝ) h) (hδ : 0 ≤ δ) (hd : 0 < d) (hb : 0 < b θ)
    (hβ : beta θ ≤ 3) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hdψ : ∀ t ∈ Icc (0 : ℝ) h, d ≤ tailMassDenominator θ ψ t)
    (hdφ : ∀ t ∈ Icc (0 : ℝ) h, d ≤ tailMassDenominator θ φ t)
    (hdiff : ∀ t ∈ Icc (0 : ℝ) h, |ψ t - φ t| ≤ t * δ) :
    |tailLogDensity θ logA ψ s - tailLogDensity θ logA φ s| ≤
      s ^ 2 * ((3 - beta θ) / (2 * d ^ 2) + 1 / (b θ * d)) * δ := by
  let D := tailMassDenominator θ ψ
  let E := tailMassDenominator θ φ
  have hD : Continuous D := by unfold D tailMassDenominator; fun_prop
  have hE : Continuous E := by unfold E tailMassDenominator; fun_prop
  have hD0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) h) : 0 < D t := hd.trans_le (hdψ t ht)
  have hE0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) h) : 0 < E t := hd.trans_le (hdφ t ht)
  have hψint : IntervalIntegrable (fun t => ψ t / D t) volume 0 s := by
    apply ContinuousOn.intervalIntegrable_of_Icc hs.1
    exact hψ.continuousOn.div hD.continuousOn (fun t ht => (hD0 t ⟨ht.1, ht.2.trans hs.2⟩).ne')
  have hφint : IntervalIntegrable (fun t => φ t / E t) volume 0 s := by
    apply ContinuousOn.intervalIntegrable_of_Icc hs.1
    exact hφ.continuousOn.div hE.continuousOn (fun t ht => (hE0 t ⟨ht.1, ht.2.trans hs.2⟩).ne')
  have hquot (t : ℝ) (ht : t ∈ Icc (0 : ℝ) h) :
      |ψ t / D t - φ t / E t| ≤ t * δ / d ^ 2 := by
    have he : ψ t / D t - φ t / E t = (ψ t - φ t) / (D t * E t) := by
      apply (eq_div_iff (mul_ne_zero (hD0 t ht).ne' (hE0 t ht).ne')).mpr
      field_simp [(hD0 t ht).ne', (hE0 t ht).ne']
      dsimp only [D, E, tailMassDenominator]
      ring
    rw [he, abs_div, abs_of_pos (mul_pos (hD0 t ht) (hE0 t ht))]
    have hdd : d ^ 2 ≤ D t * E t := by
      simpa only [pow_two] using mul_le_mul (hdψ t ht) (hdφ t ht) hd.le (hD0 t ht).le
    exact div_le_div₀ (mul_nonneg ht.1 hδ) (hdiff t ht) (sq_pos_of_pos hd) hdd
  have hInt : |∫ t in (0 : ℝ)..s, ψ t / D t - φ t / E t| ≤ s ^ 2 * δ / (2 * d ^ 2) := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hs.1
      (f := fun t => ψ t / D t - φ t / E t) (g := fun t => t * δ / d ^ 2)
      (ae_of_all _ fun t ht => hquot t ⟨ht.1.le, ht.2.trans hs.2⟩)
      ((continuous_id.mul continuous_const).div_const _ |>.intervalIntegrable (0 : ℝ) s)
    rw [intervalIntegral.integral_div, intervalIntegral.integral_mul_const, integral_id] at hi
    rw [Real.norm_eq_abs] at hi
    calc
      _ ≤ (s ^ 2 - (0 : ℝ) ^ 2) / 2 * δ / d ^ 2 := hi
      _ = _ := by ring
  have hden : |D s - E s| ≤ s ^ 2 * δ / b θ := by
    have he : D s - E s = s * (ψ s - φ s) / b θ := by dsimp [D, E, tailMassDenominator]; ring
    rw [he, abs_div, abs_mul, abs_of_nonneg hs.1, abs_of_pos hb]
    calc
      _ ≤ s * (s * δ) / b θ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hdiff s hs) hs.1) hb.le
      _ = _ := by ring
  have hlog : |Real.log (D s) - Real.log (E s)| ≤ s ^ 2 * δ / (b θ * d) :=
    (log_difference_bound hd (hdψ s hs) (hdφ s hs)).trans (by
      calc
        |D s - E s| / d ≤ (s ^ 2 * δ / b θ) / d := div_le_div_of_nonneg_right hden hd.le
        _ = _ := by ring)
  have he : tailLogDensity θ logA ψ s - tailLogDensity θ logA φ s =
      (3 - beta θ) * (∫ t in (0 : ℝ)..s, ψ t / D t - φ t / E t) -
      (Real.log (D s) - Real.log (E s)) := by
    rw [intervalIntegral.integral_sub hψint hφint]
    unfold tailLogDensity D E
    ring
  rw [he]
  calc
    _ ≤ |(3 - beta θ) * (∫ t in (0 : ℝ)..s, ψ t / D t - φ t / E t)| +
        |Real.log (D s) - Real.log (E s)| := by
          simpa only [Real.norm_eq_abs] using
            (norm_sub_le ((3 - beta θ) * (∫ t in (0 : ℝ)..s, ψ t / D t - φ t / E t))
              (Real.log (D s) - Real.log (E s)))
    _ = (3 - beta θ) * |∫ t in (0 : ℝ)..s, ψ t / D t - φ t / E t| +
        |Real.log (D s) - Real.log (E s)| := by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hβ)]
    _ ≤ (3 - beta θ) * (s ^ 2 * δ / (2 * d ^ 2)) + s ^ 2 * δ / (b θ * d) :=
      add_le_add (mul_le_mul_of_nonneg_left hInt (sub_nonneg.mpr hβ)) hlog
    _ = _ := by ring

end

end RadialImplosion
