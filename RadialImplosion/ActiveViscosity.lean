module

public import RadialImplosion.Statement
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.Compact

@[expose] public section

open Filter Set
open scoped Topology

namespace RadialImplosion

private theorem second_deriv_nonpos_of_local_max {f : ℝ → ℝ} {x : ℝ}
    (hmax : IsLocalMax f x) (hC2 : ContDiffAt ℝ 2 f x) :
    deriv (deriv f) x ≤ 0 := by
  by_contra hn
  have hpos : 0 < deriv (deriv f) x := lt_of_not_ge hn
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero
    hC2.continuousAt
  have heq : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hmax, hmin] with y hymax hymin
    exact le_antisymm hymax hymin
  have hdeq := heq.deriv
  have hzero : deriv (fun _ : ℝ => f x) = fun _ => 0 := by
    funext y
    simp
  have hsecond := hdeq.deriv_eq
  have hz : deriv (deriv f) x = 0 := by simpa [hzero] using hsecond
  linarith

/-- A nonzero decaying velocity profile cannot have identically vanishing
profile viscosity when the density stays positive. -/
theorem exists_active_profileViscosity_of_nonzero_decay
    {θ : ℝ} {R V : ℝ → ℝ}
    (hR : ∀ ξ > 0, 0 < R ξ)
    (hVcont : ContinuousOn V (Ici 0)) (hV0 : V 0 = 0)
    (hVtendsto : Tendsto V atTop (𝓝 0))
    (hVsmooth : ContDiffOn ℝ 2 V (Ioi 0))
    (hVnz : ∃ ξ > 0, V ξ ≠ 0) :
    ∃ ξ > 0, profileViscosity θ R V ξ ≠ 0 := by
  obtain ⟨a, ha, hVa⟩ := hVnz
  have hm : 0 < |V a| := abs_pos.mpr hVa
  have htail : ∀ᶠ x in atTop, |V x| < |V a| := by
    have h := (Metric.tendsto_nhds.1 hVtendsto.abs) |V a| hm
    filter_upwards [h] with x hx
    simpa [dist_eq_norm] using hx
  have hlarge : ∀ᶠ x in atTop, a < x := eventually_gt_atTop a
  obtain ⟨L, hLtail, hLa⟩ := (htail.and hlarge).exists
  have hLpos : 0 < L := lt_trans ha hLa
  have hcont : ContinuousOn (fun x => |V x|) (Icc (0 : ℝ) L) :=
    hVcont.abs.mono Icc_subset_Ici_self
  obtain ⟨x, hx, hmaxAbs⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, hLpos.le⟩⟩ hcont
  have hxa : |V a| ≤ |V x| := hmaxAbs ⟨le_of_lt ha, hLa.le⟩
  have hx0 : x ≠ 0 := by
    intro heq
    subst x
    rw [hV0, abs_zero] at hxa
    linarith
  have hxL : x ≠ L := by
    intro heq
    have hxaL : |V a| ≤ |V L| := by simpa [heq] using hxa
    linarith
  have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
  have hxlt : x < L := lt_of_le_of_ne hx.2 hxL
  have hVx : V x ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hxa
    linarith
  let s : ℝ := if 0 < V x then 1 else -1
  let f : ℝ → ℝ := fun y => s * V y
  have hsabs : |s| = 1 := by
    dsimp [s]
    split_ifs <;> norm_num
  have hsV : s * V x = |V x| := by
    dsimp [s]
    split_ifs with hp
    · rw [abs_of_pos hp]; ring
    · have hn : V x < 0 := lt_of_le_of_ne (le_of_not_gt hp) hVx
      rw [abs_of_neg hn]; ring
  have hmaxfOn : IsMaxOn f (Icc (0 : ℝ) L) x := by
    intro y hy
    calc
      f y ≤ |f y| := le_abs_self _
      _ = |V y| := by simp [f, hsabs]
      _ ≤ |V x| := hmaxAbs hy
      _ = f x := hsV.symm
  have hmaxf : IsLocalMax f x := hmaxfOn.isLocalMax
    (Icc_mem_nhds hxpos hxlt)
  have hC2V : ContDiffAt ℝ 2 V x :=
    (hVsmooth x hxpos).contDiffAt (Ioi_mem_nhds hxpos)
  have hC2f : ContDiffAt ℝ 2 f x := by
    simpa [f, smul_eq_mul] using ContDiffAt.const_smul s hC2V
  have hderiv0 : deriv f x = 0 := hmaxf.deriv_eq_zero
  have hsecond := second_deriv_nonpos_of_local_max hmaxf hC2f
  have hderivV : deriv V x = 0 := by
    change deriv (fun y => s * V y) x = 0 at hderiv0
    rw [deriv_const_mul_field] at hderiv0
    exact (mul_eq_zero.mp hderiv0).resolve_left (by
      dsimp [s]
      split_ifs <;> norm_num)
  have hbracket : deriv (deriv V) x - 2 * V x / x ^ 2 ≠ 0 := by
    by_cases hp : 0 < V x
    · have hsec : deriv (deriv V) x ≤ 0 := by
        have := hsecond
        change deriv (deriv (fun y => s * V y)) x ≤ 0 at this
        rw [deriv_const_mul_field' s, deriv_const_mul_field' s] at this
        simpa [s, hp] using this
      have hneg : deriv (deriv V) x - 2 * V x / x ^ 2 < 0 := by
        have : 0 < 2 * V x / x ^ 2 := by positivity
        linarith
      exact ne_of_lt hneg
    · have hn : V x < 0 := lt_of_le_of_ne (le_of_not_gt hp) hVx
      have hsec : 0 ≤ deriv (deriv V) x := by
        have := hsecond
        change deriv (deriv (fun y => s * V y)) x ≤ 0 at this
        rw [deriv_const_mul_field' s, deriv_const_mul_field' s] at this
        simpa [s, hp, hn] using this
      have hpos' : 0 < deriv (deriv V) x - 2 * V x / x ^ 2 := by
        have hden : 0 < x ^ 2 := sq_pos_of_pos hxpos
        have hnum : 0 < -2 * V x := by
          calc
            0 < 2 * (-V x) := mul_pos (by norm_num) (neg_pos.mpr hn)
            _ = -2 * V x := by ring
        have : 0 < -2 * V x / x ^ 2 := div_pos hnum hden
        calc
          0 < -2 * V x / x ^ 2 := this
          _ ≤ deriv (deriv V) x + (-2 * V x / x ^ 2) := by linarith [hsec]
          _ = deriv (deriv V) x - 2 * V x / x ^ 2 := by ring
      exact ne_of_gt hpos'
  refine ⟨x, hxpos, ?_⟩
  unfold profileViscosity
  rw [hderivV]
  have hfactor : Real.rpow (R x) (θ - 1) ≠ 0 :=
    (Real.rpow_pos_of_pos (hR x hxpos) (θ - 1)).ne'
  have hinner : deriv (deriv V) x + 2 * (0 : ℝ) / x - 2 * V x / x ^ 2 +
      θ * deriv R x / R x * 0 = deriv (deriv V) x - 2 * V x / x ^ 2 := by ring_nf
  rw [hinner]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hfactor) hbracket

end RadialImplosion
