module

public import RadialImplosion.BlowUp
public import RadialImplosion.AnnularForce
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic

@[expose] public section

open Metric MeasureTheory Set Filter
open scoped BigOperators

namespace RadialImplosion

noncomputable section

theorem norm_le_radius (x : Point) : ‖x‖ ≤ radius x := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _ : 0 ≤ radius x)).2
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (f := fun j : Fin 3 => (x j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem relativeEnergyDensity_exterior {ρInfinity t : ℝ} {ρ : ScalarField} {u : VectorField}
    {x : Point} (hρ : ρ (t, x) = ρInfinity) (hu : u (t, x) = 0) :
    relativeEnergyDensity ρInfinity ρ u t x = 0 := by
  simp [relativeEnergyDensity, hρ, hu, radius_zero]

theorem relativeEnergyDensity_measurable {ρInfinity t : ℝ} {ρ : ScalarField} {u : VectorField}
    (hρ : Measurable (fun x => ρ (t, x))) (hu : Measurable (fun x => u (t, x))) :
    Measurable (relativeEnergyDensity ρInfinity ρ u t) := by
  have hv : Measurable (fun x => radius (u (t, x))) := continuous_radius.measurable.comp hu
  have hkin : Measurable (fun x => ρ (t, x) * radius (u (t, x)) ^ 2 / 2) :=
    (hρ.mul (hv.pow_const (2 : ℕ))).div_const 2
  have htherm : Measurable (fun x =>
      ((ρ (t, x)) ^ gamma - ρInfinity ^ gamma -
        gamma * ρInfinity ^ (gamma - 1) * (ρ (t, x) - ρInfinity)) / (gamma * (gamma - 1))) :=
    (((hρ.pow_const gamma).sub measurable_const).sub
      (measurable_const.mul (hρ.sub measurable_const))).div_const _
  exact hkin.add htherm

/-- A time-independent inverse-power bound below the dimension gives a single
finite relative-energy majorant for the whole interval. -/
theorem uniformlyFiniteEnergy_of_radial_majorant {T ρInfinity rOut q C₀ C₁ : ℝ}
    {ρ : ScalarField} {u : VectorField} (hq₀ : 0 ≤ q) (hq : q < 3)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hmeas : ∀ t ∈ Ico 0 T, AEStronglyMeasurable (relativeEnergyDensity ρInfinity ρ u t) volume)
    (hout : ∀ t ∈ Ico 0 T, ∀ x : Point, rOut ≤ radius x → ρ (t, x) = ρInfinity ∧ u (t, x) = 0)
    (hbound : ∀ t ∈ Ico 0 T, ∀ x : Point, x ≠ 0 → radius x < rOut →
      |relativeEnergyDensity ρInfinity ρ u t x| ≤ C₀ + C₁ * radius x ^ (-q)) :
    uniformlyFiniteEnergy T ρInfinity ρ u := by
  let S : Set Point := ball 0 (rOut + 1)
  let P : Point → ℝ := fun x => ‖x‖ ^ (-q)
  let g : Point → ℝ := S.indicator fun x => C₀ + C₁ * P x
  have hd : Module.finrank ℝ Point = 3 := Module.finrank_fin_fun ℝ
  have hd₁ : 1 ≤ Module.finrank ℝ Point := by rw [hd]; decide
  have hdq : q < (Module.finrank ℝ Point : ℝ) := by simpa only [hd, Nat.cast_ofNat] using hq
  have hPm : AEStronglyMeasurable P volume :=
    ((measurable_norm : Measurable (fun x : Point => ‖x‖)).pow_const (-q)).aestronglyMeasurable
  have hP : IntegrableOn P S := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := q) hd₁ hdq ?_ hPm
    exact Eventually.of_forall fun x => by
      simp only [P, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul, le_rfl]
  have hc : IntegrableOn (fun _ : Point => C₀) S :=
    integrableOn_const (measure_ball_lt_top.ne)
  have hgS : IntegrableOn (fun x : Point => C₀ + C₁ * P x) S := hc.add (hP.const_mul C₁)
  have hg : Integrable g := (integrable_indicator_iff (show MeasurableSet S from measurableSet_ball)).2 hgS
  have hg0 (x : Point) : 0 ≤ g x := by
    by_cases hx : x ∈ S
    · simp only [g, indicator_of_mem hx]
      exact add_nonneg hC₀ (mul_nonneg hC₁ (Real.rpow_nonneg (norm_nonneg _) _))
    · simp only [g, indicator_of_notMem hx, le_rfl]
  refine ⟨∫ x, g x, fun t ht => ?_⟩
  have ha : ∀ᵐ x : Point ∂volume, x ≠ 0 := by simp [ae_iff]
  have hb : ∀ᵐ x : Point ∂volume, ‖relativeEnergyDensity ρInfinity ρ u t x‖ ≤ g x := by
    filter_upwards [ha] with x hx
    rw [Real.norm_eq_abs]
    by_cases hr : radius x < rOut
    · have hmem : x ∈ S := mem_ball_zero_iff.mpr ((norm_le_radius x).trans_lt (by linarith))
      have hpow : radius x ^ (-q) ≤ P x :=
        Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx) (norm_le_radius x) (neg_nonpos.mpr hq₀)
      simp only [g, indicator_of_mem hmem]
      exact (hbound t ht x hx hr).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow hC₁))
    · obtain ⟨hρ, hu⟩ := hout t ht x (le_of_not_gt hr)
      simpa only [relativeEnergyDensity_exterior hρ hu, abs_zero] using hg0 x
  have hint := hg.mono' (hmeas t ht) hb
  exact ⟨hint, integral_mono_ae hint hg (hb.mono fun x h => (le_abs_self _).trans
    (by simpa only [Real.norm_eq_abs] using h))⟩

/-- The radial decay exponents in the manuscript imply the uniform energy
bound. This uses the relative energy, including its terms linear in density. -/
theorem uniformlyFiniteEnergy_of_radial_bounds {T θ ρInfinity rOut Cρ Cu : ℝ}
    {ρ : ScalarField} {u : VectorField}
    (hθ : θ ∈ parameterInterval) (hInf : 0 < ρInfinity) (hCρ : 0 ≤ Cρ) (hCu : 0 ≤ Cu)
    (hmeas : ∀ t ∈ Ico 0 T, Measurable (fun x => ρ (t, x)) ∧ Measurable (fun x => u (t, x)))
    (hpos : ∀ z ∈ timeStrip T, 0 < ρ z)
    (hout : ∀ t ∈ Ico 0 T, ∀ x : Point, rOut ≤ radius x → ρ (t, x) = ρInfinity ∧ u (t, x) = 0)
    (hdecay : ∀ t ∈ Ico 0 T, ∀ x : Point, x ≠ 0 → radius x < rOut →
      ρ (t, x) ≤ Cρ * radius x ^ (-beta θ) ∧ radius (u (t, x)) ≤ Cu * radius x ^ (-sigma θ)) :
    uniformlyFiniteEnergy T ρInfinity ρ u := by
  have hγ : 1 < gamma := by norm_num [gamma]
  have hγ₀ : 0 < gamma := zero_lt_one.trans hγ
  have hβ : 0 ≤ beta θ := by
    obtain ⟨ha, _, hb, _⟩ := scale_bounds hθ
    exact div_nonneg ha.le (by linarith)
  obtain ⟨he, hq⟩ := energy_exponent hθ
  let L := gamma * ρInfinity ^ (gamma - 1)
  let D := gamma * (gamma - 1)
  let A := (ρInfinity ^ gamma + L * (1 + ρInfinity)) / D
  let B := Cρ * Cu ^ 2 / 2 + (1 + L) * Cρ ^ gamma / D
  have hL : 0 ≤ L := mul_nonneg hγ₀.le (Real.rpow_nonneg hInf.le _)
  have hD : 0 < D := mul_pos hγ₀ (sub_pos.mpr hγ)
  have hA : 0 ≤ A := div_nonneg (add_nonneg (Real.rpow_nonneg hInf.le _)
    (mul_nonneg hL (by linarith))) hD.le
  have hB : 0 ≤ B := add_nonneg (by positivity)
    (div_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hCρ _)) hD.le)
  refine uniformlyFiniteEnergy_of_radial_majorant (mul_nonneg hγ₀.le hβ) hq hA hB
    (fun t ht => (relativeEnergyDensity_measurable (hmeas t ht).1 (hmeas t ht).2).aestronglyMeasurable)
    hout ?_
  intro t ht x hx hxr
  let r := radius x
  let d := ρ (t, x)
  let v := radius (u (t, x))
  have hr : 0 < r := (norm_pos_iff.mpr hx).trans_le (norm_le_radius x)
  have hd : 0 < d := hpos (t, x) ⟨ht, mem_univ x⟩
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  obtain ⟨hdB, hvB⟩ := hdecay t ht x hx hxr
  have hdPow : d ^ gamma ≤ Cρ ^ gamma * r ^ (-(gamma * beta θ)) := by
    have hb : d ^ gamma ≤ (Cρ * r ^ (-beta θ)) ^ gamma :=
      Real.rpow_le_rpow hd.le hdB hγ₀.le
    rw [Real.mul_rpow hCρ (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le] at hb
    rwa [show -beta θ * gamma = -(gamma * beta θ) by ring] at hb
  have hlin : d ≤ 1 + d ^ gamma := by
    by_cases h : d ≤ 1
    · linarith [Real.rpow_nonneg hd.le gamma]
    · have ht := Real.rpow_le_rpow_of_exponent_le (lt_of_not_ge h).le hγ.le
      rw [Real.rpow_one] at ht
      linarith
  have hvPow : v ^ 2 ≤ (Cu * r ^ (-sigma θ)) ^ 2 :=
    (sq_le_sq₀ hv (mul_nonneg hCu (Real.rpow_nonneg hr.le _))).mpr hvB
  have hexp : -beta θ + (-sigma θ) * (2 : ℝ) = -(gamma * beta θ) := by linarith
  have hkin : d * v ^ 2 / 2 ≤ (Cρ * Cu ^ 2 / 2) * r ^ (-(gamma * beta θ)) := by
    calc
      _ ≤ (Cρ * r ^ (-beta θ)) * (Cu * r ^ (-sigma θ)) ^ 2 / 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul hdB hvPow (sq_nonneg v) (mul_nonneg hCρ (Real.rpow_nonneg hr.le _))) (by norm_num)
      _ = (Cρ * Cu ^ 2 / 2) * (r ^ (-beta θ) * (r ^ (-sigma θ)) ^ 2) := by ring
      _ = _ := by
        rw [← Real.rpow_mul_natCast hr.le (-sigma θ) 2, ← Real.rpow_add hr]
        push_cast
        rw [hexp]
  have habs (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : |x - y| ≤ x + y := by
    simpa only [sub_eq_add_neg, abs_neg, abs_of_nonneg hx, abs_of_nonneg hy] using abs_add_le x (-y)
  have htherm : |d ^ gamma - ρInfinity ^ gamma - L * (d - ρInfinity)| ≤
      ρInfinity ^ gamma + L * (1 + ρInfinity) + (1 + L) * (Cρ ^ gamma * r ^ (-(gamma * beta θ))) := by
    calc
      _ ≤ |d ^ gamma - ρInfinity ^ gamma| + |L * (d - ρInfinity)| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (d ^ gamma - ρInfinity ^ gamma) (-(L * (d - ρInfinity)))
      _ ≤ d ^ gamma + ρInfinity ^ gamma + L * (d + ρInfinity) := by
        rw [abs_mul, abs_of_nonneg hL]
        exact add_le_add (habs _ _ (Real.rpow_nonneg hd.le _) (Real.rpow_nonneg hInf.le _))
          (mul_le_mul_of_nonneg_left (habs _ _ hd.le hInf.le) hL)
      _ ≤ d ^ gamma + ρInfinity ^ gamma + L * (1 + d ^ gamma + ρInfinity) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hlin le_rfl) hL)
      _ = ρInfinity ^ gamma + L * (1 + ρInfinity) + (1 + L) * d ^ gamma := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hdPow (by linarith))
  change |d * v ^ 2 / 2 + (d ^ gamma - ρInfinity ^ gamma - L * (d - ρInfinity)) / D| ≤
    A + B * r ^ (-(gamma * beta θ))
  calc
    _ ≤ |d * v ^ 2 / 2| + |(d ^ gamma - ρInfinity ^ gamma - L * (d - ρInfinity)) / D| := abs_add_le _ _
    _ ≤ (Cρ * Cu ^ 2 / 2) * r ^ (-(gamma * beta θ)) +
        (ρInfinity ^ gamma + L * (1 + ρInfinity) +
          (1 + L) * (Cρ ^ gamma * r ^ (-(gamma * beta θ)))) / D := by
      rw [abs_of_nonneg (div_nonneg (mul_nonneg hd.le (sq_nonneg v)) (by norm_num)), abs_div,
        abs_of_pos hD]
      exact add_le_add hkin (div_le_div_of_nonneg_right htherm hD.le)
    _ = _ := by dsimp only [A, B]; ring

end

end RadialImplosion
