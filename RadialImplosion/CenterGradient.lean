module

public import RadialImplosion.BlowUp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped ContDiff

namespace RadialImplosion

private theorem radius_axis (i : Fin 3) : radius (axis i) = 1 := by
  fin_cases i <;> norm_num [radius, axis, Fin.sum_univ_three]

/-- Radiality and the mass equation determine the center velocity gradient
from the exact temporal density law. The smooth fields may extend across
the initial time, where the density law itself is imposed from the right. -/
theorem center_gradient_of_smooth_mass {T θ r : ℝ} {ρ : ScalarField} {u : VectorField}
    {R V : ℝ → ℝ} {U : Set SpaceTime} (hU : IsOpen U) (hpre : timeStrip T ⊆ U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hu : ContDiffOn ℝ ∞ u U)
    (hpos : ∀ z ∈ timeStrip T, 0 < ρ z) (hRad : vectorRadial T u)
    (hMass : solvesMass T ρ u) (hr : 0 < r)
    (hShape : similarityOn T θ r ρ u R V) : centerVelocityGradient T θ u := by
  intro t ht
  have hz : (t, (0 : Point)) ∈ timeStrip T := ⟨ht, mem_univ _⟩
  have hτ : 0 < T - t := sub_pos.mpr ht.2
  obtain ⟨F, hF⟩ := hRad
  have hu0 : u (t, 0) = 0 := by rw [hF _ hz, smul_zero]
  have huLine (i j : Fin 3) (e : ℝ) :
      u (t, e • axis j) i = F t |e| * e * axis j i := by
    rw [hF _ (show (t, e • axis j) ∈ timeStrip T from ⟨ht, mem_univ _⟩),
      radius_smul, radius_axis, mul_one]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hpartial (i j : Fin 3) :
      spaceDeriv j (fun z => u z i) (t, 0) =
        deriv (fun e : ℝ => F t |e| * e * axis j i) 0 := by
    unfold spaceDeriv
    simp only [zero_add, huLine]
  let D := deriv (fun e : ℝ => F t |e| * e) 0
  have hdiag (j : Fin 3) : spaceDeriv j (fun z => u z j) (t, 0) = D := by
    rw [hpartial]
    simp [axis, D]
  have hρAt := (hρ _ (hpre hz)).contDiffAt (hU.mem_nhds (hpre hz))
  have huAt := (hu _ (hpre hz)).contDiffAt (hU.mem_nhds (hpre hz))
  have hmassSpatial (j : Fin 3) :
      spaceDeriv j (fun z => ρ z * u z j) (t, 0) = ρ (t, 0) * D := by
    let line (e : ℝ) : SpaceTime := (t, e • axis j)
    have hl : ContDiff ℝ ∞ line := contDiff_const.prodMk (contDiff_id.smul_const (axis j))
    have hρline : ContDiffAt ℝ ∞ ρ (line 0) := by simpa [line] using hρAt
    have hρl : DifferentiableAt ℝ (fun e => ρ (line e)) 0 :=
      (hρline.comp 0 hl.contDiffAt).differentiableAt (by simp)
    have hul : DifferentiableAt ℝ (fun e => u (line e) j) 0 := by
      have huline : ContDiffAt ℝ ∞ u (line 0) := by simpa [line] using huAt
      exact ((contDiffAt_pi.mp huline j).comp 0 hl.contDiffAt).differentiableAt (by simp)
    have hd : deriv (fun e => u (line e) j) 0 = D := by
      simpa [spaceDeriv, line] using hdiag j
    have hu0j : u (t, 0) j = 0 := by rw [hu0]; rfl
    simpa [spaceDeriv, line, hd, hu0j] using (hρl.hasDerivAt.fun_mul hul.hasDerivAt).deriv
  have hρlaw (s : ℝ) (hs : s ∈ Ico 0 T) : ρ (s, 0) = (T - s) ^ (-a θ) * R 0 := by
    simpa [radius_zero] using (hShape (s, 0) ⟨hs, mem_univ _⟩ (by simpa [radius_zero] using hr)).1
  have hactual : DifferentiableAt ℝ (fun s => ρ (s, 0)) t := by
    exact (hρAt.comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hmodel : HasDerivAt (fun s : ℝ => (T - s) ^ (-a θ) * R 0)
      (a θ * (T - t) ^ (-a θ - 1) * R 0) t := by
    have hp := ((Real.hasDerivAt_rpow_const (x := T - t) (p := -a θ) (Or.inl hτ.ne')).comp t
      ((hasDerivAt_id t).const_sub T)).mul_const (R 0)
    exact hp.congr_deriv (by ring)
  have hmod : HasDerivWithinAt (fun s => ρ (s, 0))
      (a θ * (T - t) ^ (-a θ - 1) * R 0) (Ico 0 T) t :=
    hmodel.hasDerivWithinAt.congr_of_mem (fun s hs => hρlaw s hs) ht
  have htime : timeDeriv ρ (t, 0) = ρ (t, 0) * (a θ / (T - t)) := by
    have he := (hactual.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ico _ _ t ht)).symm.trans
      (hmod.derivWithin (uniqueDiffOn_Ico _ _ t ht))
    change deriv (fun s => ρ (s, 0)) t = _
    rw [he, hρlaw t ht, Real.rpow_sub_one hτ.ne']
    ring
  have hm := hMass (t, 0) hz
  simp only [htime, hmassSpatial, Fin.sum_univ_three] at hm
  have htrace : ρ (t, 0) * (a θ / (T - t) + 3 * D) = 0 := by linear_combination hm
  have hD : D = centerSlope θ / (T - t) := by
    have he := (mul_eq_zero.mp htrace).resolve_left (hpos _ hz).ne'
    unfold centerSlope
    rw [show -a θ / 3 / (T - t) = -(a θ / (T - t)) / 3 by ring]
    linarith
  intro i j
  by_cases he : i = j
  · subst i
    rw [hdiag, hD]
    simp [axis]
  · rw [hpartial]
    simp [axis, he]

end RadialImplosion
