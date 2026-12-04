module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped Topology

namespace RadialImplosion

private theorem singular_le_of_barrier {a f y : ℝ → ℝ} {h C L : ℝ}
    (hy : ∀ s ∈ Ioo 0 h, HasDerivAt y ((f s - a s * y s) / s ^ 2) s)
    (hg : ∀ s ∈ Ioo 0 h, |s ^ 2 * y s| ≤ C)
    (ha : ∀ s ∈ Ioo 0 h, 3 * s ≤ a s)
    (hf : ∀ s ∈ Ioo 0 h, f s < a s * L) :
    ∀ s ∈ Ioo 0 h, y s ≤ L := by
  let g (s : ℝ) := s ^ 3 * (y s - L)
  let D (s : ℝ) := s * ((3 * s - a s) * (y s - L) + (f s - a s * L))
  have hd (s : ℝ) (hs : s ∈ Ioo 0 h) : HasDerivAt g (D s) s := by
    apply (((hasDerivAt_id s).pow 3).fun_mul ((hy s hs).sub_const L)).congr_deriv
    dsimp [g, D]
    field_simp [hs.1.ne']
    <;> ring
  intro s hs
  by_contra! hsbad
  have hs0 : 0 < s := hs.1
  have hG : 0 < g s := mul_pos (pow_pos hs0 3) (sub_pos.mpr hsbad)
  let ε := g s / 2
  let M := C + h ^ 2 * |L| + 1
  have hε : 0 < ε := half_pos hG
  have hM : 0 < M := by
    dsimp [M]
    have hC : 0 ≤ C := (abs_nonneg _).trans (hg s hs)
    positivity
  let r := min (s / 2) (ε / M)
  have hr0 : 0 < r := lt_min (half_pos hs0) (div_pos hε hM)
  have hrs : r < s := (min_le_left _ _).trans_lt (half_lt_self hs0)
  have hr : r ∈ Ioo 0 h := ⟨hr0, hrs.trans hs.2⟩
  have hinit : g r ≤ ε := by
    have hL : -(r ^ 2 * L) ≤ h ^ 2 * |L| := by
      calc
        _ ≤ r ^ 2 * |L| := by
          rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left (neg_le_abs L) (sq_nonneg r)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hr0.le hr.2.le 2) (abs_nonneg _)
    calc
      g r = r * (r ^ 2 * y r - r ^ 2 * L) := by dsimp [g]; ring
      _ ≤ r * M := mul_le_mul_of_nonneg_left (by
        have hY := (le_abs_self (r ^ 2 * y r)).trans (hg r hr)
        dsimp [M]
        linarith) hr0.le
      _ ≤ ε := (le_div_iff₀ hM).mp (min_le_right _ _)
  have hsub : Icc r s ⊆ Ioo 0 h :=
    fun _ hx => ⟨hr0.trans_le hx.1, hx.2.trans_lt hs.2⟩
  have hbound : g s ≤ ε := by
    apply image_le_of_deriv_right_lt_deriv_boundary (f' := D)
      (fun x hx => (hd x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (hsub ⟨hx.1, hx.2.le⟩)).hasDerivWithinAt)
      (B := fun _ => ε) (B' := fun _ => 0) hinit (fun x => hasDerivAt_const x ε) ?_
      ⟨hrs.le, le_rfl⟩
    intro x hx heq
    have hx' := hsub ⟨hx.1, hx.2.le⟩
    have hx0 : 0 < x := hx'.1
    have hh : 0 ≤ y x - L := by
      have he : 0 < x ^ 3 * (y x - L) := by simpa only [← heq] using hε
      rcases (mul_pos_iff.mp he) with h | h
      · exact h.2.le
      · exact False.elim ((not_lt_of_ge (pow_nonneg hx0.le 3)) h.1)
    exact mul_neg_of_pos_of_neg hx0 (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha x hx')) hh)
      (sub_neg.mpr (hf x hx')))
  dsimp [ε] at hbound
  linarith

/-- Polynomially bounded derivatives of the tail cannot contain the
growing homogeneous solution. This gives their one-sided limit. -/
theorem singular_tail_derivative_tendsto {a f y : ℝ → ℝ} {h C a₀ f₀ : ℝ}
    (hh : 0 < h) (ha₀ : 0 < a₀)
    (ha : Tendsto a (𝓝[>] 0) (𝓝 a₀))
    (hf : Tendsto f (𝓝[>] 0) (𝓝 f₀))
    (hy : ∀ s ∈ Ioo 0 h, HasDerivAt y ((f s - a s * y s) / s ^ 2) s)
    (hg : ∀ s ∈ Ioo 0 h, |s ^ 2 * y s| ≤ C) :
    Tendsto y (𝓝[>] 0) (𝓝 (f₀ / a₀)) := by
  let l := f₀ / a₀
  have hl : a₀ * l = f₀ := by dsimp [l]; field_simp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let L := l + ε / 2
  let K := l - ε / 2
  have hL : f₀ < a₀ * L := by dsimp [L]; nlinarith [mul_pos ha₀ hε]
  have hK : a₀ * K < f₀ := by dsimp [K]; nlinarith [mul_pos ha₀ hε]
  have hzero : Tendsto (fun s : ℝ => 3 * s) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => 3 * s) := continuous_const.mul continuous_id
    have ht : Tendsto (fun s : ℝ => 3 * s) (𝓝[>] 0) (𝓝 (3 * (0 : ℝ))) :=
      hc.continuousWithinAt
    rwa [mul_zero] at ht
  have hnear : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      s ∈ Ioo 0 h ∧ 3 * s ≤ a s ∧ f s < a s * L ∧ a s * K < f s := by
    filter_upwards [(nhdsGT_basis (0 : ℝ)).mem_of_mem hh, hzero.eventually_lt ha ha₀,
      hf.eventually_lt (ha.mul tendsto_const_nhds) hL,
      (ha.mul tendsto_const_nhds).eventually_lt hf hK] with s hs hsA hsL hsK
    exact ⟨hs, hsA.le, hsL, hsK⟩
  obtain ⟨δ, hδ, hsub⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hnear
  have hup := singular_le_of_barrier
    (fun s hs => hy s (hsub hs).1) (fun s hs => hg s (hsub hs).1)
    (fun s hs => (hsub hs).2.1) (fun s hs => (hsub hs).2.2.1)
  have hdown : ∀ s ∈ Ioo 0 δ, -y s ≤ -K := by
    have hd (s : ℝ) (hs : s ∈ Ioo 0 δ) :
        HasDerivAt (fun t => -y t) ((-f s - a s * (-y s)) / s ^ 2) s := by
      apply ((hy s (hsub hs).1).neg).congr_deriv
      ring
    have hb (s : ℝ) (hs : s ∈ Ioo 0 δ) : |s ^ 2 * (-y s)| ≤ C := by
      simpa only [mul_neg, abs_neg] using hg s (hsub hs).1
    exact singular_le_of_barrier (y := fun t => -y t) (f := fun t => -f t) hd hb
      (fun s hs => (hsub hs).2.1) (fun s hs => by
        rw [mul_neg, neg_lt_neg_iff]
        exact (hsub hs).2.2.2)
  filter_upwards [(nhdsGT_basis (0 : ℝ)).mem_of_mem hδ] with s hs
  rw [Real.dist_eq, abs_lt]
  change -ε < y s - l ∧ y s - l < ε
  have hu : y s ≤ L := hup s hs
  have hl' : -y s ≤ -K := hdown s hs
  dsimp [L] at hu
  dsimp [K] at hl'
  constructor <;> linarith

/-- A bounded solution of the homogeneous equation on the tail is zero
when the positive stiffness dominates the polynomial barrier. -/
theorem singular_tail_homogeneous_zero {y : ℝ → ℝ} {h κ C : ℝ}
    (hκ : 0 < κ) (hsmall : 3 * h ≤ κ)
    (hy : ∀ s ∈ Ioo 0 h, HasDerivAt y (-κ * y s / s ^ 2) s)
    (hb : ∀ s ∈ Ioo 0 h, |s ^ 2 * y s| ≤ C) :
    ∀ s ∈ Ioo 0 h, y s = 0 := by
  have hsign (g : ℝ → ℝ)
      (hg : ∀ s ∈ Ioo 0 h, HasDerivAt g (-κ * g s / s ^ 2) s)
      (hgb : ∀ s ∈ Ioo 0 h, |s ^ 2 * g s| ≤ C) :
      ∀ s ∈ Ioo 0 h, g s ≤ 0 := by
    intro s hs
    by_contra! hpos
    let L := g s / 2
    have hL : 0 < L := half_pos hpos
    have hh := singular_le_of_barrier (a := fun _ => κ) (f := fun _ => 0)
      (h := h) (C := C) (L := L) (y := g)
      (fun t ht => (hg t ht).congr_deriv (by ring)) hgb
      (fun t ht => (mul_le_mul_of_nonneg_left ht.2.le (by norm_num)).trans hsmall)
      (fun _ _ => mul_pos hκ hL) s hs
    dsimp [L] at hh
    linarith
  have hn (s : ℝ) (hs : s ∈ Ioo 0 h) :
      HasDerivAt (fun t => -y t) (-κ * (-y s) / s ^ 2) s :=
    ((hy s hs).neg).congr_deriv (by ring)
  have hnb (s : ℝ) (hs : s ∈ Ioo 0 h) : |s ^ 2 * (-y s)| ≤ C := by
    simpa only [mul_neg, abs_neg] using hb s hs
  intro s hs
  exact le_antisymm (hsign y hy hb s hs) (by linarith [hsign (fun t => -y t) hn hnb s hs])

end RadialImplosion
