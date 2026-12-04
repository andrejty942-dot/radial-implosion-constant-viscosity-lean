module

public import RadialImplosion.ProfileGluing
public import RadialImplosion.TailProfile
import Mathlib.Tactic

@[expose] public section

open Set
open scoped ContDiff

namespace RadialImplosion

noncomputable section

variable [ProfileNormalization]

def profileMatchRadius (θ : ℝ) : ℝ := Real.exp (-b θ * Real.log matchS)

theorem profileMatchRadius_gt {θ : ℝ} (hθ : θ ∈ parameterInterval) :
    1 / 5 < profileMatchRadius θ := by
  have h := centerStretch_pos hθ
  exact sub_pos.mp h

theorem tailCoordinate_at_profileMatchRadius {θ : ℝ} (hθ : θ ∈ parameterInterval) :
    tailCoordinate θ (profileMatchRadius θ) = matchS := by
  have hb : 0 < b θ := by linarith [(scale_bounds hθ).2.2.1]
  have hs : 0 < matchS := by norm_num [matchS]
  unfold tailCoordinate profileMatchRadius
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    show -b θ * Real.log matchS * (-(b θ)⁻¹) = Real.log matchS by
      field_simp [hb.ne'] <;> ring, Real.exp_log hs]

private theorem center_profile_state {θ r : ℝ} {Y : ℝ → Point}
    (hθ : θ ∈ parameterInterval) (hr : 0 < r)
    (hY : HasDerivAt Y (centerField θ (centerTimeOfRadius θ r) (Y (centerTimeOfRadius θ r)))
      (centerTimeOfRadius θ r)) :
    profileState (centerProfileDensity θ Y) (centerProfileSpeed θ Y) r = Y (centerTimeOfRadius θ r) := by
  let k := centerStretch θ
  let t := centerTimeOfRadius θ
  let q (r : ℝ) := Y (t r) 0 / 16
  have hk : k ≠ 0 := (centerStretch_pos hθ).ne'
  have ht : HasDerivAt t (1 / k) r := by
    change HasDerivAt (fun u : ℝ => (u - 1 / 5) / k) (1 / k) r
    simpa only [id_eq] using ((hasDerivAt_id r).sub_const (1 / 5)).div_const k
  have he : 1 / 5 + k * t r = r := by
    change 1 / 5 + k * ((r - 1 / 5) / k) = r
    rw [mul_div_cancel₀ _ hk]
    ring
  have hq : HasDerivAt q ((Y (t r) 1 - q r) / r) r := by
    apply (((hasDerivAt_pi.mp hY 0).comp r ht).div_const 16).congr_deriv
    change (16 * (Y (t r) 1 - q r) * (k / (1 / 5 + k * t r))) * (1 / k) / 16 = _
    rw [he]
    field_simp [hk, hr.ne'] <;> ring
  have hv : HasDerivAt (centerProfileSpeed θ Y) (Y (t r) 1) r := by
    apply ((hasDerivAt_id r).fun_mul hq).congr_deriv
    simp only [id_eq, one_mul]
    field_simp [hr.ne'] <;> ring
  funext i
  fin_cases i
  · change 16 * (r * q r / r) = Y (t r) 0
    rw [mul_div_cancel_left₀ _ hr.ne']
    dsimp [q]
    ring
  · exact hv.deriv
  · change 4 * Real.log (Real.exp (Y (t r) 2 / 4)) = Y (t r) 2
    rw [Real.log_exp]
    ring

variable [ProfileNormalization]

/-- The center mesh gives a regular profile on the full radial interval,
with the two endpoint states used by the shooting equations. -/
theorem regularProfile_of_center_arc {θ : ℝ} {Y : ℝ → Point}
    (hθ : θ ∈ parameterInterval) (hY : ContDiffOn ℝ ∞ Y (Icc 0 1))
    (hODE : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Y (centerField θ t (Y t)) (Icc 0 1) t)
    (hX : ∀ t ∈ Icc (0 : ℝ) 1, b θ + Y t 0 / 16 ≠ 0) :
    ∃ P : RegularProfileOn θ (Icc (1 / 5) (profileMatchRadius θ)),
      profileState P.R P.V (1 / 5) = Y 0 ∧
      profileState P.R P.V (profileMatchRadius θ) = Y 1 := by
  obtain ⟨G, hG, he, hd⟩ := exists_smooth_ode_extension_Icc (by norm_num : (0 : ℝ) < 1) hY hODE
  let c := profileMatchRadius θ
  let d : ℝ := 1 / 5
  let k := centerStretch θ
  let t := centerTimeOfRadius θ
  let D := Icc d c
  let R := centerProfileDensity θ G
  let V := centerProfileSpeed θ G
  have hk : 0 < k := centerStretch_pos hθ
  have hdc : d < c := profileMatchRadius_gt hθ
  have hkEq : c - d = k := rfl
  have htfun : ContDiff ℝ ∞ t := by unfold t centerTimeOfRadius; fun_prop
  have ht0 : t d = 0 := by simp [t, centerTimeOfRadius, d]
  have ht1 : t c = 1 := by change (c - d) / k = 1; rw [hkEq, div_self hk.ne']
  have htI (r : ℝ) (hr : r ∈ D) : t r ∈ Icc (0 : ℝ) 1 := by
    change (0 : ℝ) ≤ (r - d) / k ∧ (r - d) / k ≤ 1
    refine ⟨div_nonneg (sub_nonneg.mpr hr.1) hk.le, (div_le_iff₀ hk).mpr ?_⟩
    rw [one_mul, ← hkEq]
    exact sub_le_sub_right hr.2 _
  have htOpen (r : ℝ) (hr : r ∈ Ioo d c) : t r ∈ Ioo (0 : ℝ) 1 := by
    change (0 : ℝ) < (r - d) / k ∧ (r - d) / k < 1
    refine ⟨div_pos (sub_pos.mpr hr.1) hk, (div_lt_iff₀ hk).mpr ?_⟩
    rw [one_mul, ← hkEq]
    exact sub_lt_sub_right hr.2 _
  have hrpos (r : ℝ) (hr : r ∈ D) : 0 < r := lt_of_lt_of_le (by norm_num [d]) hr.1
  have hstate (i : Fin 3) : ContDiff ℝ ∞ (fun r => G (t r) i) := (contDiff_pi.mp hG i).comp htfun
  have hR : ContDiff ℝ ∞ R := ((hstate 2).div_const 4).exp
  have hV : ContDiff ℝ ∞ V := contDiff_id.mul ((hstate 0).div_const 16)
  have hRpos (r : ℝ) : 0 < R r := Real.exp_pos _
  have hden (r : ℝ) (hr : r ∈ D) : b θ + G (t r) 0 / 16 ≠ 0 := by
    rw [he (htI r hr)]
    exact hX _ (htI r hr)
  have hz : EqOn (fun r => (normalizedMassResidual θ R V r, normalizedMomentumResidual θ R V r))
      (fun _ => (0, 0)) (Ioo d c) := by
    intro r hr
    obtain ⟨hm, hp⟩ := centerProfile_equations hθ isOpen_Ioo (hrpos r (Ioo_subset_Icc_self hr))
      (htOpen r hr) (fun t ht => hd t (Ioo_subset_Icc_self ht)) (hden r (Ioo_subset_Icc_self hr))
    exact Prod.ext hm hp
  have hc : ContinuousOn (fun r => (normalizedMassResidual θ R V r, normalizedMomentumResidual θ R V r)) D := by
    intro r hr
    obtain ⟨h₁, h₂⟩ := profile_residuals_continuousAt (hrpos r hr) (hRpos r) hR.contDiffAt hV.contDiffAt
    exact (h₁.prodMk h₂).continuousWithinAt
  have hz' := hz.of_subset_closure hc continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hdc.ne])
  let P : RegularProfileOn θ D := {
    R := R, V := V, R_smooth := fun _ _ => hR.contDiffAt, V_smooth := fun _ _ => hV.contDiffAt
    R_pos := fun r _ => hRpos r
    transport_ne := fun r hr => by
      change b θ + r * (G (t r) 0 / 16) / r ≠ 0
      rw [mul_div_cancel_left₀ _ (hrpos r hr).ne']
      exact hden r hr
    mass := fun r hr => congrArg Prod.fst (hz' hr)
    momentum := fun r hr => congrArg Prod.snd (hz' hr) }
  have hP (r : ℝ) (hr : r ∈ D) : profileState P.R P.V r = Y (t r) :=
    (center_profile_state hθ (hrpos r hr) (hd _ (htI r hr))).trans (he (htI r hr))
  refine ⟨P, ?_, ?_⟩
  · simpa only [ht0] using hP d ⟨le_rfl, hdc.le⟩
  · simpa only [ht1] using hP c ⟨hdc.le, le_rfl⟩

theorem tailCoordinate_mem_of_ge {θ r : ℝ} (hθ : θ ∈ parameterInterval)
    (hr : profileMatchRadius θ ≤ r) : tailCoordinate θ r ∈ Ioc (0 : ℝ) matchS := by
  have hb : 0 < b θ := by linarith [(scale_bounds hθ).2.2.1]
  have hc : 0 < profileMatchRadius θ := Real.exp_pos _
  have hp : 0 < r := hc.trans_le hr
  refine ⟨Real.rpow_pos_of_pos hp _, ?_⟩
  rw [← tailCoordinate_at_profileMatchRadius hθ, tailCoordinate, tailCoordinate]
  exact (Real.rpow_le_rpow_iff_of_neg hp hc (neg_lt_zero.mpr (inv_pos.mpr hb))).mpr hr

/-- The tail mesh and bounded tail in the time coordinate give a regular
radial profile with the terminal state of the shooting equations. -/
theorem regularProfile_of_tail_arc {p : Point} {Z : ℝ → Point}
    (hθ : p 0 ∈ parameterInterval) (hZ : ContDiffOn ℝ ∞ Z (Iic (-1 / matchS)))
    (hODE : ∀ t ∈ Iic (-1 / matchS), HasDerivWithinAt Z (tailField (p 0) t (Z t)) (Iic (-1 / matchS)) t)
    (hD : ∀ t ∈ Iic (-1 / matchS), 1 + (-1 / t) * Z t 1 / b (p 0) ≠ 0) :
    ∃ P : RegularProfileOn (p 0) (Ici (profileMatchRadius (p 0))),
      profileState P.R P.V (profileMatchRadius (p 0)) = tailTerminal p (Z (-1 / matchS)) ∧
      EqOn P.R (tailProfileDensity (p 0) Z) (Ici (profileMatchRadius (p 0))) ∧
      EqOn P.V (tailProfileSpeed (p 0) Z) (Ici (profileMatchRadius (p 0))) := by
  obtain ⟨G, he, hG, hd⟩ := exists_smooth_ode_extension_Iic hZ hODE
  let θ := p 0
  let c := profileMatchRadius θ
  let s := tailCoordinate θ
  let t := tailTimeOfRadius θ
  let R := tailProfileDensity θ G
  let V := tailProfileSpeed θ G
  have hb : 0 < b θ := by linarith [(scale_bounds hθ).2.2.1]
  have hc : 0 < c := Real.exp_pos _
  have hs (r : ℝ) (hr : c ≤ r) : s r ∈ Ioc (0 : ℝ) matchS := tailCoordinate_mem_of_ge hθ hr
  have ht (r : ℝ) (hr : c ≤ r) : t r ∈ Iic (-1 / matchS) := by
    change -1 / s r ≤ -1 / matchS
    simpa only [neg_div] using
      (neg_le_neg (one_div_le_one_div_of_le (hs r hr).1 (hs r hr).2))
  have hto (r : ℝ) (hr : c < r) : t r ∈ Iio (-1 / matchS) := by
    have hlt : s r < matchS := by
      rw [← tailCoordinate_at_profileMatchRadius hθ, show s = tailCoordinate θ from rfl, tailCoordinate, tailCoordinate]
      exact (Real.rpow_lt_rpow_iff_of_neg (hc.trans hr) hc (neg_lt_zero.mpr (inv_pos.mpr hb))).mpr hr
    change -1 / s r < -1 / matchS
    simpa only [neg_div] using
      (neg_lt_neg (one_div_lt_one_div_of_lt (hs r hr.le).1 hlt))
  have hcoord (r : ℝ) : -1 / t r = s r := by simp [t, s, tailTimeOfRadius]
  have hden (r : ℝ) (hr : c ≤ r) : 1 + s r * G (t r) 1 / b θ ≠ 0 := by
    rw [he (ht r hr), ← hcoord r]
    exact hD _ (ht r hr)
  have hsC (r : ℝ) (hr : c ≤ r) : ContDiffAt ℝ ∞ s r :=
    Real.contDiffAt_rpow_const_of_ne (hc.trans_le hr).ne'
  have htC (r : ℝ) (hr : c ≤ r) : ContDiffAt ℝ ∞ t r :=
    contDiffAt_const.div (hsC r hr) (hs r hr).1.ne'
  have hY (i : Fin 3) (r : ℝ) (hr : c ≤ r) : ContDiffAt ℝ ∞ (fun r => G (t r) i) r :=
    (contDiffAt_pi.mp (hG _ (ht r hr)) i).comp r (htC r hr)
  have hR (r : ℝ) (hr : c ≤ r) : ContDiffAt ℝ ∞ R r :=
    (Real.contDiffAt_rpow_const_of_ne (hc.trans_le hr).ne').mul (hY 0 r hr).exp
  have hV (r : ℝ) (hr : c ≤ r) : ContDiffAt ℝ ∞ V r :=
    (contDiffAt_id.mul (hsC r hr)).mul (hY 1 r hr)
  have hRp (r : ℝ) (hr : c ≤ r) : 0 < R r :=
    mul_pos (Real.rpow_pos_of_pos (hc.trans_le hr) _) (Real.exp_pos _)
  have hres : EqOn (fun r => (normalizedMassResidual θ R V r, normalizedMomentumResidual θ R V r))
      (fun _ => (0, 0)) (Ioi c) := by
    intro r hr
    obtain ⟨hm, hp, _⟩ := tailProfile_equations hθ isOpen_Iio (hc.trans hr) (hto r hr)
      (fun u hu => hd u hu.le) (hden r hr.le)
    exact Prod.ext hm hp
  have hresC : ContinuousOn (fun r => (normalizedMassResidual θ R V r, normalizedMomentumResidual θ R V r))
      (Ici c) := by
    intro r hr
    obtain ⟨h₁, h₂⟩ := profile_residuals_continuousAt (hc.trans_le hr) (hRp r hr) (hR r hr) (hV r hr)
    exact (h₁.prodMk h₂).continuousWithinAt
  have hres' := hres.of_subset_closure hresC continuousOn_const Ioi_subset_Ici_self
    (by rw [closure_Ioi])
  let P : RegularProfileOn θ (Ici c) := {
    R := R, V := V, R_smooth := hR, V_smooth := hV, R_pos := hRp
    transport_ne := fun r hr => by
      change b θ + r * s r * G (t r) 1 / r ≠ 0
      have hf : r * s r * G (t r) 1 / r = s r * G (t r) 1 := by
        rw [mul_assoc, mul_div_cancel_left₀ _ (hc.trans_le hr).ne']
      rw [hf]
      intro hn
      apply hden r hr
      field_simp [hb.ne']
      linear_combination hn
    mass := fun r hr => congrArg Prod.fst (hres' hr)
    momentum := fun r hr => congrArg Prod.snd (hres' hr) }
  refine ⟨P, ?_, ?_, ?_⟩
  · have ht₁ : -1 / matchS ∈ Iic (-1 / matchS) := le_rfl
    have hf := tailProfile_at_match_of_deriv hθ (hd _ ht₁)
    rw [he ht₁] at hf
    convert hf using 1
    unfold profileState
    funext i
    fin_cases i <;> simp [P, profileMatchRadius] <;> ring
  · intro r hr
    change r ^ (-beta θ) * Real.exp (G (t r) 0) = r ^ (-beta θ) * Real.exp (Z (t r) 0)
    rw [he (ht r hr)]
  · intro r hr
    change r * s r * G (t r) 1 = r * s r * Z (t r) 1
    rw [he (ht r hr)]

end

end RadialImplosion
