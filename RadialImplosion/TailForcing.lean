module

public import RadialImplosion.TailKernel
public import RadialImplosion.TailMassBounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped Topology

namespace RadialImplosion

variable [ProfileNormalization]

noncomputable section

def tailViscousScale (θ logA : ℝ) : ℝ :=
  2 * epsilon * Real.exp ((θ - 1) * logA)

def tailStiffness (θ logA : ℝ) : ℝ := b θ ^ 2 / tailViscousScale θ logA

def tailRelativeForce (θ logA s ℓ ψ w : ℝ) : ℝ :=
  let d := 1 + s * ψ / b θ
  let F := tailF θ s ψ w
  let L := -sigma θ * ψ - s * w / b θ
  let U := beta θ + s * F / b θ
  let J := (1 - sigma θ - θ * U) * L - 2 * ψ + s * (sigma θ + 1 / b θ) * w / b θ
  (1 - Real.exp ((1 - θ) * ℓ) * d) * w -
    Real.exp ((1 - θ) * ℓ) * sigma θ * ψ ^ 2 -
    Real.exp ((gamma - θ) * ℓ) * Real.exp ((gamma - 1) * logA) * U -
    tailViscousScale θ logA * J

theorem tailStiffness_pos {θ logA : ℝ} (hb : b θ ≠ 0) : 0 < tailStiffness θ logA := by
  unfold tailStiffness tailViscousScale
  have he : 0 < epsilon := epsilon_pos
  positivity

theorem tailRelativeForce_at_zero (θ logA B w : ℝ) :
    tailRelativeForce θ logA 0 0 B w =
      -sigma θ * B ^ 2 - Real.exp ((gamma - 1) * logA) * beta θ -
        tailViscousScale θ logA * ((1 - sigma θ - θ * beta θ) * (-sigma θ * B) - 2 * B) := by
  simp only [tailRelativeForce, zero_mul, mul_zero, zero_div, Real.exp_zero, one_mul, mul_one,
    add_zero, sub_zero, sub_self]
  ring

/-- The relative tail forcing used in the contraction is the same
viscous field used by the numerical tail integrator. -/
theorem tailRelativeForce_field {θ logA s ℓ ψ w : ℝ} (hs : s ≠ 0) :
    tailStiffness θ logA * (tailRelativeForce θ logA s ℓ ψ w - w) =
      16 * tailField θ (-1 / s) ![logA + ℓ, ψ, w / 16] 2 := by
  have hν : tailViscousScale θ logA ≠ 0 := by
    unfold tailViscousScale
    exact mul_ne_zero (mul_ne_zero (by norm_num) epsilon_pos.ne') (Real.exp_ne_zero _)
  have hν1 : tailViscousScale θ logA * Real.exp ((1 - θ) * (logA + ℓ)) =
      2 * epsilon * Real.exp ((1 - θ) * ℓ) := by
    unfold tailViscousScale
    rw [mul_assoc, ← Real.exp_add]
    congr 1
    congr 1
    ring
  have hν2 : tailViscousScale θ logA * Real.exp ((gamma - θ) * (logA + ℓ)) =
      2 * epsilon * (Real.exp ((gamma - θ) * ℓ) * Real.exp ((gamma - 1) * logA)) := by
    unfold tailViscousScale
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 1
    congr 1
    ring
  have he1 : Real.exp ((1 - θ) * (logA + ℓ)) =
      2 * epsilon * Real.exp ((1 - θ) * ℓ) / tailViscousScale θ logA :=
    (eq_div_iff hν).mpr (by simpa only [mul_comm] using hν1)
  have he2 : Real.exp ((gamma - θ) * (logA + ℓ)) =
      2 * epsilon * (Real.exp ((gamma - θ) * ℓ) * Real.exp ((gamma - 1) * logA)) /
        tailViscousScale θ logA :=
    (eq_div_iff hν).mpr (by simpa only [mul_comm] using hν2)
  have ht : -1 / (-1 / s) = s := by field_simp
  unfold tailStiffness tailRelativeForce tailField
  simp only [ht, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.head_cons, Matrix.tail_cons,
    show 16 * (w / 16) = w by ring]
  rw [he1, he2]
  field_simp [hν, epsilon_pos.ne']
  ring

/-- A fixed point of the bounded inverse gives the singular third
equation of the actual tail system at every positive coordinate. -/
theorem tailKernel_solves_relative_force {θ logA s C : ℝ} {ℓ ψ w H : ℝ → ℝ}
    (hb : b θ ≠ 0) (hs : 0 < s) (hH : Continuous H) (hHb : ∀ x, |H x| ≤ C)
    (hfix : w = tailKernel (tailStiffness θ logA) H)
    (hforce : H s = tailRelativeForce θ logA s (ℓ s) (ψ s) (w s)) :
    HasDerivAt w (16 * tailField θ (-1 / s) ![logA + ℓ s, ψ s, w s / 16] 2 / s ^ 2) s := by
  have hd := tail_kernel_hasDerivAt (tailStiffness_pos (logA := logA) hb) hs hH hHb
  rw [← hfix, hforce] at hd
  apply hd.congr_deriv
  rw [div_mul_eq_mul_div, tailRelativeForce_field hs.ne']

theorem tailKernel_at_zero {κ : ℝ} {g : ℝ → ℝ} (hκ : 0 < κ) :
    tailKernel κ g 0 = g 0 := by
  simp only [tailKernel, zero_mul, add_zero, zero_div]
  rw [MeasureTheory.integral_mul_const, tail_kernel_weight_integral hκ]
  field_simp

def reconstructedTailState {h : ℝ} (hh : 0 ≤ h) (θ logA B : ℝ)
    (w : C(Icc (0 : ℝ) h, ℝ)) (t : ℝ) : Fin 3 → ℝ :=
  let W := w ∘ projIcc 0 h hh
  let ψ := tailSpeed B W
  let P := tailLogDensity θ logA ψ
  let s := -1 / t
  ![P s, ψ s, W s / 16]

/-- An exact fixed point of the tail contraction, with mass reconstructed
by the stated formula, is an exact trajectory of the certificate field. -/
theorem reconstructedTailState_hasDerivAt {θ logA B h t : ℝ} (hh : 0 ≤ h) (hb : b θ ≠ 0)
    {g w : C(Icc (0 : ℝ) h, ℝ)}
    (hfix : tailKernelMap hh (tailStiffness_pos (logA := logA) hb) g = w)
    (hD : ∀ s ∈ Icc (0 : ℝ) h, tailMassDenominator θ (tailSpeed B (w ∘ projIcc 0 h hh)) s ≠ 0)
    (hforce : ∀ s ∈ Icc (0 : ℝ) h,
      g (projIcc 0 h hh s) = tailRelativeForce θ logA s
        (tailLogDensity θ logA (tailSpeed B (w ∘ projIcc 0 h hh)) s - logA)
        (tailSpeed B (w ∘ projIcc 0 h hh) s) (w (projIcc 0 h hh s)))
    (ht : -1 / t ∈ Ioo (0 : ℝ) h) :
    HasDerivAt (reconstructedTailState hh θ logA B w)
      (tailField θ t (reconstructedTailState hh θ logA B w t)) t := by
  let W := w ∘ projIcc 0 h hh
  let ψ := tailSpeed B W
  let P := tailLogDensity θ logA ψ
  let s := -1 / t
  have hs : 0 < s := ht.1
  have hsC : s ∈ Icc (0 : ℝ) h := ⟨ht.1.le, ht.2.le⟩
  have ht0 : t ≠ 0 := by
    intro he
    have hh := ht.1
    rw [he, div_zero] at hh
    exact (lt_irrefl 0) hh
  have hWc : Continuous W := w.continuous.comp continuous_projIcc
  have hψ : HasDerivAt ψ (W s) s := tailSpeed_hasDerivAt hWc
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr
    (fun x => (tailSpeed_hasDerivAt (B := B) (s := x) hWc).continuousAt)
  have hP : HasDerivAt P (tailF θ s (ψ s) (W s)) s := tailLogDensity_hasDerivAt hs.le hψc hb
    (fun x hx => hD x ⟨hx.1, hx.2.trans hsC.2⟩) hψ
  have hw := tailKernel_fixedPoint_hasDerivAt hh (tailStiffness_pos (logA := logA) hb) hfix ht
  rw [hforce s hsC] at hw
  have hf : HasDerivAt W
      (16 * tailField θ t ![P s, ψ s, W s / 16] 2 / s ^ 2) s := by
    apply hw.congr_deriv
    rw [div_mul_eq_mul_div, tailRelativeForce_field hs.ne']
    have hinv : -1 / s = t := by dsimp [s]; field_simp
    rw [hinv, show logA + (P s - logA) = P s by ring]
    rfl
  have hst : HasDerivAt (fun x : ℝ => -1 / x) (s ^ 2) t := by
    apply ((hasDerivAt_const t (-1 : ℝ)).fun_div (hasDerivAt_id t) ht0).congr_deriv
    dsimp [s]
    field_simp
    ring
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun x => P (-1 / x))
      (tailField θ t (reconstructedTailState hh θ logA B w t) 0) t
    have he : tailField θ t (reconstructedTailState hh θ logA B w t) 0 =
        s ^ 2 * tailF θ s (ψ s) (W s) := by
      change s ^ 2 * tailF θ s (ψ s) (16 * (W s / 16)) = _
      rw [show 16 * (W s / 16) = W s by ring]
    rw [he]
    convert hP.comp t hst using 1
    · rfl
    · ring
  · change HasDerivAt (fun x => ψ (-1 / x))
      (tailField θ t (reconstructedTailState hh θ logA B w t) 1) t
    have he : tailField θ t (reconstructedTailState hh θ logA B w t) 1 = s ^ 2 * W s := by
      change s ^ 2 * (16 * (W s / 16)) = _
      ring
    rw [he]
    convert hψ.comp t hst using 1
    · rfl
    · ring
  · change HasDerivAt (fun x => W (-1 / x) / 16) (tailField θ t ![P s, ψ s, W s / 16] 2) t
    have hd := (hf.div_const 16).comp t hst
    convert hd using 1
    · rfl
    · field_simp [hs.ne']

theorem tailFixedPoint_zero_trace {θ logA B h : ℝ} (hh : 0 ≤ h) (hb : b θ ≠ 0)
    {g w : C(Icc (0 : ℝ) h, ℝ)}
    (hfix : tailKernelMap hh (tailStiffness_pos (logA := logA) hb) g = w)
    (hforce : g (projIcc 0 h hh 0) =
      tailRelativeForce θ logA 0 0 B (w (projIcc 0 h hh 0))) :
    w (projIcc 0 h hh 0) =
      -sigma θ * B ^ 2 - Real.exp ((gamma - 1) * logA) * beta θ -
        tailViscousScale θ logA * ((1 - sigma θ - θ * beta θ) * (-sigma θ * B) - 2 * B) := by
  have he := congrArg (fun f : C(Icc (0 : ℝ) h, ℝ) => f (projIcc 0 h hh 0)) hfix
  have h0 : (projIcc 0 h hh 0 : ℝ) = 0 := by
    rw [projIcc_of_mem hh ⟨le_rfl, hh⟩]
  change tailKernel (tailStiffness θ logA) (g ∘ projIcc 0 h hh) (projIcc 0 h hh 0) =
    w (projIcc 0 h hh 0) at he
  rw [h0, tailKernel_at_zero (tailStiffness_pos (logA := logA) hb)] at he
  rw [Function.comp_apply, hforce, tailRelativeForce_at_zero] at he
  exact he.symm

end

end RadialImplosion
