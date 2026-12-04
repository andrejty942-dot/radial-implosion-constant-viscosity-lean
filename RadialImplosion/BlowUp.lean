module

public import RadialImplosion.Statement
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open scoped Topology
open Filter Set

namespace RadialImplosion

theorem radius_zero : radius (0 : Point) = 0 := by
  simp [radius]

theorem radius_axis_zero : radius (axis 0) = 1 := by
  norm_num [radius, axis, Fin.sum_univ_three]

theorem radius_smul (c : ℝ) (x : Point) : radius (c • x) = |c| * radius x := by
  unfold radius
  have h : (∑ i, ((c • x) i) ^ 2) = c ^ 2 * (∑ i, (x i) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (c * x i) ^ 2 = c ^ 2 * (x i) ^ 2
    ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem remaining_time_tendsto (T : ℝ) :
    Tendsto (fun t : ℝ => T - t) (𝓝[<] T) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hc : Continuous (fun t : ℝ => T - t) := continuous_const.sub continuous_id
    simpa using (hc.continuousAt (x := T)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [eventually_mem_nhdsWithin (a := T) (s := Iio T)] with t ht
    exact sub_pos.mpr (mem_Iio.mp ht)

theorem eventually_in_time (T : ℝ) (hT : 0 < T) :
    ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := by
  have ha : ∀ᶠ t in 𝓝[<] T, 0 < t :=
    (eventually_gt_nhds hT).filter_mono nhdsWithin_le_nhds
  filter_upwards [ha, eventually_mem_nhdsWithin (a := T) (s := Iio T)] with t ht ht'
  exact ⟨ht.le, ht'⟩

theorem density_blowup_of_similarity {T θ rInner : ℝ} {ρ : ScalarField} {u : VectorField}
    {R V : ℝ → ℝ} (hT : 0 < T) (hr : 0 < rInner) (hθ : θ ∈ parameterInterval)
    (hshape : similarityOn T θ rInner ρ u R V) (hR : 0 < R 0) :
    densityBlowsUp T ρ := by
  have ha := (scale_bounds hθ).1
  have htime := (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos ha)).comp
    (remaining_time_tendsto T)
  have hproduct := Filter.Tendsto.atTop_mul_const hR htime
  refine hproduct.congr' ?_
  filter_upwards [eventually_in_time T hT] with t ht
  have h := (hshape (t, 0) ⟨ht, mem_univ _⟩ (by simpa [radius_zero] using hr)).1
  simpa [radius_zero] using h.symm

/-- A nonzero profile value at a fixed similarity radius yields an
unbounded physical speed in every fixed ball. -/
theorem speed_blowup_of_similarity {T θ rInner : ℝ} {ρ : ScalarField} {u : VectorField}
    {R V : ℝ → ℝ} (hT : 0 < T) (hr : 0 < rInner) (hθ : θ ∈ parameterInterval)
    (hshape : similarityOn T θ rInner ρ u R V)
    (ξ : ℝ) (hξ : 0 < ξ) (hV : V ξ ≠ 0) :
    speedBlowsUp T u := by
  obtain ⟨_, _, hb, hb'⟩ := scale_bounds hθ
  have hb0 : 0 < b θ := by linarith
  let rPath (t : ℝ) := ξ * Real.rpow (T - t) (b θ)
  have hτ := (remaining_time_tendsto T).mono_right nhdsWithin_le_nhds
  have hsmall : Tendsto rPath (𝓝[<] T) (𝓝 0) := by
    have hp := (Real.continuousAt_rpow_const 0 (b θ) (Or.inr hb0.le)).tendsto.comp hτ
    have hconst : Tendsto (fun _ : ℝ => ξ) (𝓝[<] T) (𝓝 ξ) := tendsto_const_nhds
    simpa [rPath, Real.zero_rpow (ne_of_gt hb0)] using hconst.mul hp
  have hlarge := Filter.Tendsto.atTop_mul_const (abs_pos.mpr hV)
    ((tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hb')).comp (remaining_time_tendsto T))
  intro r hrad M
  have hcut : ∀ᶠ t in 𝓝[<] T, rPath t < min r rInner :=
    hsmall.eventually (eventually_lt_nhds (lt_min hrad hr))
  have hspeed : ∀ᶠ t in 𝓝[<] T, M < Real.rpow (T - t) (b θ - 1) * |V ξ| :=
    hlarge.eventually (eventually_gt_atTop M)
  filter_upwards [eventually_in_time T hT, hcut, hspeed] with t ht htcut hspd
  have hτ0 : 0 < T - t := sub_pos.mpr ht.2
  have hbpow : 0 < Real.rpow (T - t) (b θ) := Real.rpow_pos_of_pos hτ0 _
  have hrPath : 0 < rPath t := mul_pos hξ hbpow
  let x : Point := rPath t • axis 0
  have hx : radius x = rPath t := by simp [x, radius_smul, radius_axis_zero, abs_of_pos hrPath]
  have hcoord : radius x / Real.rpow (T - t) (b θ) = ξ := by
    rw [hx]
    exact mul_div_cancel_right₀ ξ hbpow.ne'
  have hinner : radius x < rInner := hx.trans_lt (lt_min_iff.mp htcut).2
  refine ⟨x, hx.trans_lt (lt_min_iff.mp htcut).1, ?_⟩
  have heq := (hshape (t, x) ⟨ht, mem_univ _⟩ hinner).2
  dsimp only at heq
  have hvpow : 0 < Real.rpow (T - t) (b θ - 1) := Real.rpow_pos_of_pos hτ0 _
  rw [heq, hcoord, radius_smul, hx, abs_div, abs_of_pos hrPath,
    div_mul_cancel₀ _ hrPath.ne', abs_mul, abs_of_pos hvpow]
  exact hspd

end RadialImplosion
