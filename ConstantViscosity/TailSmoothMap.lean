import ConstantViscosity.TailBanachOperators
import ConstantViscosity.TailEndpoint
import ConstantViscosity.TailKernelParameter

open Filter MeasureTheory Metric RadialImplosion Set
open scoped ContDiff Topology

namespace ConstantViscosity

noncomputable section

private def tailCoordinate : TailFunctions := ⟨Subtype.val, continuous_subtype_val⟩

private def tailPsiModel (z : Parameter × TailFunctions) : TailFunctions :=
  ContinuousLinearMap.const (R := ℝ) (Icc (0 : ℝ) tailH) (z.1 2) + tailPrimitive z.2

def tailDenominatorModel (z : Parameter × TailFunctions) : TailFunctions :=
  1 + (b 0)⁻¹ • (tailCoordinate * tailPsiModel z)

private def tailMassRHSModel (z : Parameter × TailFunctions) : TailFunctions :=
  ((2 - sigma 0 - beta 0) • tailPsiModel z - (b 0)⁻¹ • (tailCoordinate * z.2)) *
    Ring.inverse (tailDenominatorModel z)

private def tailLogModel (z : Parameter × TailFunctions) : TailFunctions :=
  tailPrimitive (tailMassRHSModel z)

private def tailViscousModel (p : Parameter) : ℝ := 2 * p 0 * Real.exp (-p 1)

def tailStiffnessModel (p : Parameter) : ℝ := (b 0) ^ 2 / tailViscousModel p

private theorem tailViscousModel_eq {p : Parameter} (hp : p ∈ tailBox) :
    letI : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
    tailViscousModel p = tailViscousScale 0 (p 1) := by
  simp [tailViscousModel, tailViscousScale, epsilon]

theorem tailStiffnessModel_eq {p : Parameter} (hp : p ∈ tailBox) :
    letI : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
    tailStiffnessModel p = tailStiffness 0 (p 1) := by
  simp only [tailStiffnessModel, tailStiffness, tailViscousModel_eq hp]

theorem tailStiffnessModel_pos {p : Parameter} (hp : p ∈ tailBox) : 0 < tailStiffnessModel p := by
  have : 0 < p 0 := tailBox_eps_pos hp
  unfold tailStiffnessModel tailViscousModel
  rw [b_zero]
  positivity

private def tailNonlinearityModel (z : Parameter × TailFunctions) : TailFunctions :=
  let ψ := tailPsiModel z
  let w := z.2
  let d := tailDenominatorModel z
  let ℓ := tailLogModel z
  let L := (-sigma 0) • ψ - (b 0)⁻¹ • (tailCoordinate * w)
  let U := (beta 0) • (1 : TailFunctions) + (b 0)⁻¹ • (tailCoordinate * tailMassRHSModel z)
  let J := (1 - sigma 0) • L - (2 : ℝ) • ψ + ((sigma 0 + 1 / b 0) / b 0) • (tailCoordinate * w)
  (1 - NormedSpace.exp ℓ * d) * w - sigma 0 • (NormedSpace.exp ℓ * ψ ^ 2) -
    Real.exp ((gamma - 1) * z.1 1) • (NormedSpace.exp (gamma • ℓ) * U) -
    tailViscousModel z.1 • J

private theorem tailPsiModel_apply (z : Parameter × TailFunctions) (s : Icc (0 : ℝ) tailH) :
    tailPsiModel z s = tailArcSpeed tailH_pos.le (z.1 2) z.2 s := rfl

theorem tailDenominatorModel_apply (z : Parameter × TailFunctions) (s : Icc (0 : ℝ) tailH) :
    tailDenominatorModel z s = tailMassDenominator 0 (tailArcSpeed tailH_pos.le (z.1 2) z.2) s := by
  change 1 + (b 0)⁻¹ * ((s : ℝ) * tailPsiModel z s) = _
  rw [tailPsiModel_apply, tailMassDenominator, div_eq_mul_inv]
  ring

private theorem tailMassRHSModel_apply (z : Parameter × TailFunctions) (hd : IsUnit (tailDenominatorModel z))
    (s : Icc (0 : ℝ) tailH) :
    tailMassRHSModel z s = tailF 0 s (tailArcSpeed tailH_pos.le (z.1 2) z.2 s) (z.2 s) := by
  change (((2 - sigma 0 - beta 0) * tailPsiModel z s) - (b 0)⁻¹ * ((s : ℝ) * z.2 s)) *
    Ring.inverse (tailDenominatorModel z) s = _
  rw [ringInverse_apply hd, tailDenominatorModel_apply, tailPsiModel_apply, tailMassDenominator, tailF]
  ring

private theorem tailLogModel_apply (z : Parameter × TailFunctions) (hd : IsUnit (tailDenominatorModel z))
    (s : Icc (0 : ℝ) tailH) :
    tailLogModel z s = tailArcLog tailH_pos.le 0 (z.1 1) (z.1 2) z.2 s := by
  let ψ := tailArcSpeed tailH_pos.le (z.1 2) z.2
  let P := tailLogDensity 0 (z.1 1) ψ
  have hψ (r : ℝ) : HasDerivAt ψ (tailExtend z.2 r) r :=
    tailSpeed_hasDerivAt (tailExtend_continuous z.2)
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr fun r => (hψ r).continuousAt
  have hden (r : ℝ) (hr : r ∈ Icc 0 tailH) : tailMassDenominator 0 ψ r ≠ 0 := by
    rw [← tailDenominatorModel_apply z ⟨r, hr⟩]
    exact ((ContinuousMap.evalAlgHom ℝ ℝ ⟨r, hr⟩).isUnit_map hd).ne_zero
  have hP (r : ℝ) (hr : r ∈ uIcc (0 : ℝ) (s : ℝ)) :
      HasDerivAt P (tailExtend (tailMassRHSModel z) r) r := by
    rw [uIcc_of_le s.2.1] at hr
    have hr' : r ∈ Icc 0 tailH := ⟨hr.1, hr.2.trans s.2.2⟩
    rw [tailExtend_apply_of_mem _ hr', tailMassRHSModel_apply z hd, ← tailExtend_apply_of_mem _ hr']
    exact tailLogDensity_hasDerivAt hr.1 hψc (by norm_num [b_zero])
      (fun r' hr'' => hden r' ⟨hr''.1, hr''.2.trans hr'.2⟩) (hψ r)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hP
    ((tailExtend_continuous (tailMassRHSModel z)).intervalIntegrable 0 s)
  simpa only [tailLogModel, tailPrimitive_apply, tailArcLog, P, ψ, tailLogDensity_zero] using h

theorem tailNonlinearityModel_apply {p : Parameter} (hp : p ∈ tailBox) (w : TailFunctions)
    (hd : IsUnit (tailDenominatorModel (p, w))) (s : Icc (0 : ℝ) tailH) :
    letI : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
    tailNonlinearityModel (p, w) s = tailNonlinearValue tailH_pos.le 0 (p 1) (p 2) w s := by
  letI : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
  simp only [tailNonlinearityModel, ContinuousMap.sub_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.one_apply,
    smul_eq_mul, normedExp_apply, tailDenominatorModel_apply, tailLogModel_apply (p, w) hd,
    tailPsiModel_apply, tailMassRHSModel_apply (p, w) hd, tailViscousModel_eq hp]
  simp only [tailNonlinearValue, tailRelativeForce, tailMassDenominator, projIcc_of_mem _ s.2,
    zero_mul, sub_zero, one_mul, tailCoordinate, ContinuousMap.coe_mk]
  ring

theorem tailDenominatorModel_unit {p : Parameter} (hp : p ∈ tailBox) {w : TailFunctions}
    (hw : w ∈ closedBall (tailSeed p) 1) : IsUnit (tailDenominatorModel (p, w)) := by
  apply isUnit_of_pointwise_nonzero
  intro s
  rw [tailDenominatorModel_apply]
  exact (lt_trans (by norm_num) (tailTube_denominator hp hw s.2)).ne'

private theorem tailPsiModel_smooth : ContDiff ℝ ∞ tailPsiModel := by
  unfold tailPsiModel
  fun_prop

private theorem tailDenominatorModel_smooth : ContDiff ℝ ∞ tailDenominatorModel := by
  have h := tailPsiModel_smooth
  unfold tailDenominatorModel
  fun_prop

private theorem tailMassRHSModel_smoothAt {z : Parameter × TailFunctions}
    (hd : IsUnit (tailDenominatorModel z)) : ContDiffAt ℝ ∞ tailMassRHSModel z := by
  have hψ := tailPsiModel_smooth.contDiffAt (x := z)
  have hc := tailDenominatorModel_smooth.contDiffAt (x := z)
  have hInv : ContDiffAt ℝ ∞ Ring.inverse (tailDenominatorModel z) := by
    obtain ⟨u, hu⟩ := hd
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have hD := hInv.comp z hc
  unfold tailMassRHSModel
  fun_prop

private theorem tailLogModel_smoothAt {z : Parameter × TailFunctions}
    (hd : IsUnit (tailDenominatorModel z)) : ContDiffAt ℝ ∞ tailLogModel z :=
  tailPrimitive.contDiff.contDiffAt.comp z (tailMassRHSModel_smoothAt hd)

private theorem tailNonlinearityModel_smoothAt {z : Parameter × TailFunctions}
    (hd : IsUnit (tailDenominatorModel z)) : ContDiffAt ℝ ∞ tailNonlinearityModel z := by
  have hψ := tailPsiModel_smooth.contDiffAt (x := z)
  have hD := tailDenominatorModel_smooth.contDiffAt (x := z)
  have hℓ := tailLogModel_smoothAt hd
  have hF := tailMassRHSModel_smoothAt hd
  have hexp := normedExp_smooth (K := Icc (0 : ℝ) tailH)
  unfold tailNonlinearityModel tailViscousModel
  dsimp only
  fun_prop

private theorem tailStiffnessModel_smoothAt {p : Parameter} (hp : 0 < p 0) :
    ContDiffAt ℝ ∞ tailStiffnessModel p := by
  have hd : tailViscousModel p ≠ 0 := by unfold tailViscousModel; positivity
  unfold tailStiffnessModel
  apply contDiffAt_const.div _ hd
  unfold tailViscousModel
  fun_prop

def frozenTailSource (κ : ℝ) (z : Parameter × TailFunctions) : TailFunctions :=
  z.2 + (tailStiffnessModel z.1 / κ) • (tailNonlinearityModel z - z.2)

/-- Local fixed-point map with a constant kernel. Freezing the positive
stiffness in the linear operator leaves all bounded solutions unchanged. -/
def frozenTailMap {κ : ℝ} (hκ : 0 < κ) (z : Parameter × TailFunctions) : TailFunctions :=
  tailKernelLinear hκ (frozenTailSource κ z)

theorem frozenTailMap_smoothAt {κ : ℝ} (hκ : 0 < κ) {z : Parameter × TailFunctions}
    (he : 0 < z.1 0) (hd : IsUnit (tailDenominatorModel z)) : ContDiffAt ℝ ∞ (frozenTailMap hκ) z := by
  have hk := (tailStiffnessModel_smoothAt he).comp z contDiffAt_fst
  have hn := tailNonlinearityModel_smoothAt hd
  unfold frozenTailMap frozenTailSource
  fun_prop

/-- The fixed-point map with the actual parameter-dependent kernel. -/
def variableTailMap (z : Parameter × TailFunctions) : TailFunctions :=
  tailKernelOperator (tailStiffnessModel z.1) (tailNonlinearityModel z)

theorem variableTailMap_smoothAt {z : Parameter × TailFunctions}
    (he : 0 < z.1 0) (hκ : 0 < tailStiffnessModel z.1)
    (hd : IsUnit (tailDenominatorModel z)) : ContDiffAt ℝ ∞ variableTailMap z := by
  have hk := (tailStiffnessModel_smoothAt he).comp z contDiffAt_fst
  have hK := (tailKernelOperator_smoothAt hκ).comp z hk
  have hN := tailNonlinearityModel_smoothAt hd
  unfold variableTailMap
  fun_prop

theorem variableTailMap_eq_frozen {p : Parameter} (hp : p ∈ tailBox) (w : TailFunctions) :
    variableTailMap (p, w) = frozenTailMap (tailStiffnessModel_pos hp) (p, w) := by
  simp [variableTailMap, tailKernelOperator_pos (tailStiffnessModel_pos hp), frozenTailMap,
    frozenTailSource, (tailStiffnessModel_pos hp).ne']

theorem frozenTailSource_apply (κ : ℝ) {p : Parameter} (hp : p ∈ tailBox)
    {w : TailFunctions} (hw : w ∈ closedBall (tailSeed p) 1) (s : Icc (0 : ℝ) tailH) :
    letI : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
    frozenTailSource κ (p, w) s = w s + (tailStiffness 0 (p 1) / κ) *
      (tailNonlinearValue tailH_pos.le 0 (p 1) (p 2) w s - w s) := by
  simp only [frozenTailSource, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
    smul_eq_mul, tailStiffnessModel_eq hp, tailNonlinearityModel_apply hp w (tailDenominatorModel_unit hp hw)]

def tailEndpointModel (z : Parameter × TailFunctions) : State :=
  let s : Icc (0 : ℝ) tailH := ⟨tailH, tailH_pos.le, le_rfl⟩
  ![z.1 1 + tailLogModel z s, tailPsiModel z s, z.2 s / 16]

theorem tailEndpointModel_smoothAt {z : Parameter × TailFunctions}
    (hd : IsUnit (tailDenominatorModel z)) : ContDiffAt ℝ ∞ tailEndpointModel z := by
  let s : Icc (0 : ℝ) tailH := ⟨tailH, tailH_pos.le, le_rfl⟩
  have hℓ := (ContinuousMap.evalCLM (R := ℝ) s).contDiff.contDiffAt.comp z (tailLogModel_smoothAt hd)
  have hψ := (ContinuousMap.evalCLM (R := ℝ) s).contDiff.contDiffAt.comp z (tailPsiModel_smooth.contDiffAt)
  have hw : ContDiffAt ℝ ∞ (fun w : Parameter × TailFunctions => w.2 s) z :=
    (ContinuousMap.evalCLM (R := ℝ) s).contDiff.contDiffAt.comp z contDiffAt_snd
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · change ContDiffAt ℝ ∞ (fun x : Parameter × TailFunctions => x.1 1 + tailLogModel x s) z
    exact ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).contDiffAt.comp z contDiffAt_fst).add hℓ
  · exact hψ
  · exact hw.div_const 16

theorem tailEndpointModel_eq {p : Parameter} (hp : p ∈ tailBox) {w : TailFunctions}
    (hw : w ∈ closedBall (tailSeed p) 1) : tailEndpointModel (p, w) = exactTailInput p w := by
  let s : Icc (0 : ℝ) tailH := ⟨tailH, tailH_pos.le, le_rfl⟩
  funext i
  fin_cases i
  · change p 1 + tailLogModel (p, w) s = tailLogDensity 0 (p 1) (tailArcSpeed tailH_pos.le (p 2) w) tailH
    rw [tailLogModel_apply (p, w) (tailDenominatorModel_unit hp hw)]
    simp [tailArcLog, s]
  · rfl
  · rfl

end

end ConstantViscosity
