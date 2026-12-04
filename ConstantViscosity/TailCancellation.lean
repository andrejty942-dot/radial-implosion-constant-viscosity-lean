import ConstantViscosity.RealTaylorSeries
import ConstantViscosity.TailStartBounds

open Finset RadialImplosion Set
open scoped ContDiff

namespace ConstantViscosity

noncomputable section

open RealTaylorSeries

private def timeSeries (n : ℕ) : List ℝ :=
  let s := [0, 1] ++ List.replicate (n - 1) 0
  s.take (n + 1)

private theorem timeSeries_eq (n : ℕ) :
    timeSeries n = (([0, 1] : List ℝ) ++ List.replicate (n - 1) 0).take (n + 1) := by
  simp [timeSeries]

private theorem timeSeries_length (n : ℕ) : (timeSeries n).length = n + 1 := by
  rw [timeSeries_eq]
  simp only [List.length_take, List.length_append, List.length_cons, List.length_nil,
    Nat.zero_add, List.length_replicate]
  omega

private theorem timeSeries_represents (n : ℕ) : Represents id (timeSeries n) := by
  intro j hj
  have hj' : j < n + 1 := by rwa [timeSeries_length] at hj
  rw [timeSeries_eq, coefficient_id]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj']
  rcases j with _ | _ | j
  · simp
  · simp
  · simp [show j < n - 1 by omega]

private theorem oneSeries_represents (n : ℕ) :
    Represents (fun _ => 1) (1 :: List.replicate n 0) := by
  intro j hj
  cases j with
  | zero => simp
  | succ j =>
    have hj' : j < n := by simp at hj; omega
    change (1 :: List.replicate n 0 : List ℝ).getD (j + 1) 0 =
      timeCoefficient univ 0 (fun _ => 1) (j + 1)
    rw [timeCoefficient_const_succ, List.getD_cons_succ]
    simp [List.getD_eq_getElem?_getD, hj']

private theorem add_length (a b : List ℝ) : (rpsAdd a b).length = min a.length b.length := by
  simp [rpsAdd]

private theorem sub_length (a b : List ℝ) : (rpsSub a b).length = min a.length b.length := by
  simp [rpsSub, rpsAdd, rpsNeg]

private theorem scale_length (a : ℝ) (b : List ℝ) : (rpsScale a b).length = b.length := by
  simp [rpsScale]

private theorem mul_length (a b : List ℝ) : (rpsMul a b).length = a.length := by simp [rpsMul]

attribute [local simp] add_length sub_length scale_length mul_length inv_length exp_length

set_option maxHeartbeats 600000 in
/-- The nth coefficient of each right-hand side only needs the stored
coefficients of ℓ and ψ through order n and of w below order n. -/
private theorem tailRhsStep_coeff [ProfileNormalization] (logA : ℝ) {ℓ ψ w : ℝ → ℝ}
    (hℓ : ContDiff ℝ ∞ ℓ) (hψ : ContDiff ℝ ∞ ψ) (hw : ContDiff ℝ ∞ w) (hℓ₀ : ℓ 0 = 0)
    {n : ℕ} {a b c : List ℝ} (ha : a.length = n + 1) (hb : b.length = n + 1) (hc : c.length = n)
    (hA : Represents ℓ a) (hB : Represents ψ b) (hC : Represents w c) :
    let rhs := tailRhsStep epsilon logA (timeSeries n) a b (c ++ [0])
    rhs.1.getD n 0 = coefficient (fun s => tailF 0 s (ψ s) (w s)) n ∧
      rhs.2.getD n 0 = coefficient (fun s => tailRelativeForce 0 logA s (ℓ s) (ψ s) (w s)) n := by
  let S := timeSeries n
  let one : List ℝ := 1 :: List.replicate (S.length - 1) 0
  let b₀ : ℝ := 4 / 5
  let β : ℝ := 3 / 4
  let σ : ℝ := 1 / 4
  let γ : ℝ := 5 / 3
  let ν := 2 * epsilon * Real.exp (-logA)
  let power := Real.exp ((γ - 1) * logA)
  let sp := rpsMul S b
  let sw := rpsMul S (c ++ [0])
  let D := rpsAdd one (rpsScale (1 / b₀) sp)
  let N := rpsSub (rpsScale (2 - σ - β) b) (rpsScale (1 / b₀) sw)
  let F := rpsMul N (rpsInv D)
  let L := rpsSub (rpsScale (-σ) b) (rpsScale (1 / b₀) sw)
  let U := rpsAdd (rpsScale β one) (rpsScale (1 / b₀) (rpsMul S F))
  let J := rpsAdd (rpsSub (rpsScale (1 - σ) L) (rpsScale 2 b))
    (rpsScale ((σ + 1 / b₀) / b₀) sw)
  let m := rpsExp a
  let mg := rpsExp (rpsScale γ a)
  let factor := rpsSub one (rpsMul m D)
  let H := rpsSub (rpsSub (rpsSub (rpsMul factor (c ++ [0]))
    (rpsScale σ (rpsMul m (rpsMul b b)))) (rpsScale power (rpsMul mg U))) (rpsScale ν J)
  let d : ℝ → ℝ := (fun _ => 1) + fun s => (1 / b₀) * (s * ψ s)
  let f : ℝ → ℝ := ((fun s => (2 - σ - β) * ψ s) -
    fun s => (1 / b₀) * (s * w s)) * d⁻¹
  let l : ℝ → ℝ := (fun s => -σ * ψ s) - fun s => (1 / b₀) * (s * w s)
  let u : ℝ → ℝ := (fun _ => β * 1) + fun s => (1 / b₀) * (s * f s)
  let j : ℝ → ℝ := ((fun s => (1 - σ) * l s) - fun s => 2 * ψ s) +
    fun s => ((σ + 1 / b₀) / b₀) * (s * w s)
  let e (s : ℝ) := Real.exp (ℓ s)
  let eg (s : ℝ) := Real.exp (γ * ℓ s)
  let g : ℝ → ℝ := (fun _ => 1) - e * d
  let H₁ : ℝ → ℝ := (g * w - (fun s => σ * (e * (ψ * ψ)) s) -
    (fun s => power * (eg * u) s)) - fun s => ν * j s
  have hS : S.length = n + 1 := timeSeries_length n
  have hSrep : Represents id S := timeSeries_represents n
  have ho : one.length = n + 1 := by simp [one, hS]
  have hoRep : Represents (fun _ => 1) one := oneSeries_represents _
  have hd0 : d 0 = 1 := by simp [d, Pi.add_apply]
  have hℓC := hℓ.contDiffAt (x := 0)
  have hψC := hψ.contDiffAt (x := 0)
  have hwC := hw.contDiffAt (x := 0)
  have hspC : ContDiffAt ℝ ∞ (id * ψ) 0 := contDiffAt_id.mul hψC
  have hswC : ContDiffAt ℝ ∞ (id * w) 0 := contDiffAt_id.mul hwC
  have hdC : ContDiffAt ℝ ∞ d 0 := contDiffAt_const.add (contDiffAt_const.mul hspC)
  have hNC : ContDiffAt ℝ ∞
      ((fun s => (2 - σ - β) * ψ s) - fun s => (1 / b₀) * (s * w s)) 0 :=
    (contDiffAt_const.mul hψC).sub (contDiffAt_const.mul hswC)
  have hIC : ContDiffAt ℝ ∞ d⁻¹ 0 := hdC.inv (by rw [hd0]; exact one_ne_zero)
  have hfC : ContDiffAt ℝ ∞ f 0 := hNC.mul hIC
  have hlC : ContDiffAt ℝ ∞ l 0 := (contDiffAt_const.mul hψC).sub (contDiffAt_const.mul hswC)
  have heC : ContDiffAt ℝ ∞ e 0 := hℓC.exp
  have hegC : ContDiffAt ℝ ∞ eg 0 := (contDiffAt_const.mul hℓC).exp
  have huC : ContDiffAt ℝ ∞ u 0 := contDiffAt_const.add
    (contDiffAt_const.mul (contDiffAt_id.mul hfC))
  have hjC : ContDiffAt ℝ ∞ j 0 :=
    ((contDiffAt_const.mul hlC).sub (contDiffAt_const.mul hψC)).add
      (contDiffAt_const.mul hswC)
  have hgC : ContDiffAt ℝ ∞ g 0 := contDiffAt_const.sub (heC.mul hdC)
  have hg0 : g 0 = 0 := by simp [g, e, Pi.sub_apply, Pi.mul_apply, hℓ₀, hd0]
  have hsp : Represents (id * ψ) sp :=
    hSrep.mul (by simp [hS, hb]) contDiffAt_id hψC hB
  have hsw : Represents (id * w) sw :=
    hSrep.mul_truncated (by simp [hS, hc]) contDiffAt_id hwC hC rfl
  have hd : Represents d D :=
    hoRep.add contDiffAt_const (contDiffAt_const.mul hspC) (hsp.scale (1 / b₀))
  have hN : Represents ((fun s => (2 - σ - β) * ψ s) -
        fun s => (1 / b₀) * (s * w s)) N :=
    (hB.scale (2 - σ - β)).sub (contDiffAt_const.mul hψC)
      (contDiffAt_const.mul hswC) (hsw.scale (1 / b₀))
  have hF : Represents f F := hN.mul (by simp [N, D, sp, sw, hS, hb, ho]) hNC hIC
    (hd.inv hdC (by rw [hd0]; exact one_ne_zero))
  have hL : Represents l L := (hB.scale (-σ)).sub (contDiffAt_const.mul hψC)
    (contDiffAt_const.mul hswC) (hsw.scale (1 / b₀))
  have hsf : Represents (id * f) (rpsMul S F) :=
    hSrep.mul (by simp [F, N, sw, hS, hb]) contDiffAt_id hfC hF
  have hU : Represents u U := (hoRep.scale β).add contDiffAt_const
    (contDiffAt_const.mul (contDiffAt_id.mul hfC)) (hsf.scale (1 / b₀))
  have hJ : Represents j J :=
    ((hL.scale (1 - σ)).sub (contDiffAt_const.mul hlC) (contDiffAt_const.mul hψC) (hB.scale 2)).add
      ((contDiffAt_const.mul hlC).sub (contDiffAt_const.mul hψC)) (contDiffAt_const.mul hswC)
      (hsw.scale ((σ + 1 / b₀) / b₀))
  have hm : Represents e m := hA.exp hℓ
  have hmg : Represents eg mg := (hA.scale γ).exp (contDiff_const.mul hℓ)
  have hg : Represents g factor := hoRep.sub contDiffAt_const (heC.mul hdC)
    (hm.mul (by simp [m, D, sp, ho, ha, hS]) heC hdC hd)
  have hgw : Represents (g * w) (rpsMul factor (c ++ [0])) :=
    hg.mul_truncated (by simp [factor, m, D, sp, ho, ha, hc]) hgC hwC hC hg0
  have hψψ := hB.mul le_rfl hψC hψC hB
  have hmψψ : Represents (e * (ψ * ψ)) (rpsMul m (rpsMul b b)) :=
    hm.mul (by simp [m, ha, hb]) heC (hψC.mul hψC) hψψ
  have hmgU : Represents (eg * u) (rpsMul mg U) :=
    hmg.mul (by simp [mg, U, ha, hS, ho]) hegC huC hU
  have hsub₁ : ContDiffAt ℝ ∞ ((g * w) - fun s => σ * (e * (ψ * ψ)) s) 0 :=
    (hgC.mul hwC).sub (contDiffAt_const.mul (heC.mul (hψC.mul hψC)))
  have hsub₂ : ContDiffAt ℝ ∞ ((g * w) - (fun s => σ * (e * (ψ * ψ)) s) -
      fun s => power * (eg * u) s) 0 := hsub₁.sub (contDiffAt_const.mul (hegC.mul huC))
  have hfirst := hgw.sub (hgC.mul hwC) (contDiffAt_const.mul (heC.mul (hψC.mul hψC))) (hmψψ.scale σ)
  have hsecond := hfirst.sub hsub₁ (contDiffAt_const.mul (hegC.mul huC)) (hmgU.scale power)
  have hH : Represents H₁ H := hsecond.sub hsub₂ (contDiffAt_const.mul hjC) (hJ.scale ν)
  have hFeq : f = (fun s => tailF 0 s (ψ s) (w s)) := by
    funext s
    norm_num [f, d, b₀, β, σ, tailF, b_zero, beta_zero, sigma_zero, Pi.mul_apply, Pi.sub_apply,
      Pi.add_apply, Pi.inv_apply, div_eq_mul_inv]
    ring
  have hHeq : H₁ = (fun s => tailRelativeForce 0 logA s (ℓ s) (ψ s) (w s)) := by
    funext s
    norm_num [H₁, g, j, l, u, e, eg, d, ν, power, b₀, β, σ, γ, tailRelativeForce,
      tailViscousScale, b_zero, beta_zero, sigma_zero, gamma, Pi.mul_apply, Pi.sub_apply, Pi.add_apply,
      div_eq_mul_inv, congrFun hFeq s, pow_two]
    ring
  have hFlen : F.length = n + 1 := by simp [F, N, sw, hS, hb]
  have hHlen : H.length = n + 1 := by simp [H, factor, m, mg, D, U, J, L, sp, sw, ho, hS, ha, hb]
  change F.getD n 0 = _ ∧ H.getD n 0 = _
  rw [← hFeq, ← hHeq]
  exact ⟨hF n (by omega), hH n (by omega)⟩

private abbrev TailCoefficients := List ℝ × List ℝ × List ℝ

def polynomialStiffness (p : Parameter) : ℝ :=
  let b₀ : ℝ := 4 / 5
  b₀ * b₀ / (2 * p 0 * Real.exp (-p 1))

private def appendTailOrder (p : Parameter) (v : TailCoefficients) : TailCoefficients :=
  let (ℓ, ψ, w) := v
  let n := w.length
  let (F, H) := tailRhsStep (p 0) (p 1) (timeSeries n) ℓ ψ (w ++ [0])
  let next := if n = 0 then H.getD 0 0 else
    H.getD n 0 - ((n - 1 : ℕ) : ℝ) * w.getD (n - 1) 0 / polynomialStiffness p
  (ℓ ++ [F.getD n 0 / ((n + 1 : ℕ) : ℝ)], ψ ++ [next / ((n + 1 : ℕ) : ℝ)], w ++ [next])

private def runTailOrders (p : Parameter) (n : ℕ) (v : TailCoefficients) : TailCoefficients :=
  tailPoly.loop (p 0) (p 1) (polynomialStiffness p) n v.1 v.2.1 v.2.2

private theorem runTailOrders_succ (p : Parameter) (n : ℕ) (v : TailCoefficients) :
    runTailOrders p (n + 1) v = runTailOrders p n (appendTailOrder p v) := by
  rcases v with ⟨a, b, c⟩
  rfl

private theorem runTailOrders_last (p : Parameter) (n : ℕ) (v : TailCoefficients) :
    runTailOrders p (n + 1) v = appendTailOrder p (runTailOrders p n v) := by
  induction n generalizing v with
  | zero =>
    rcases v with ⟨a, b, c⟩
    rfl
  | succ n ih =>
    rw [runTailOrders_succ, ih, ← runTailOrders_succ]

def tailStage (p : Parameter) (n : ℕ) : List ℝ × List ℝ × List ℝ :=
  runTailOrders p n ([0], [p 2], [])

theorem tailPoly_eq_stage (p : Parameter) (n : ℕ) :
    tailPoly p n = tailStage p (n + 1) := rfl

private theorem tailStage_succ (p : Parameter) (n : ℕ) :
    tailStage p (n + 1) = appendTailOrder p (tailStage p n) :=
  runTailOrders_last _ _ _

theorem tailStage_length (p : Parameter) (n : ℕ) :
    (tailStage p n).1.length = n + 1 ∧
      (tailStage p n).2.1.length = n + 1 ∧ (tailStage p n).2.2.length = n := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih => simp [tailStage_succ, appendTailOrder, ih]

theorem tailStage_prefix (p : Parameter) {k n : ℕ} (h : k ≤ n) :
    (tailStage p k).1 <+: (tailStage p n).1 ∧
    (tailStage p k).2.1 <+: (tailStage p n).2.1 ∧
    (tailStage p k).2.2 <+: (tailStage p n).2.2 := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl⟩
  | succ n ih =>
    rcases eq_or_lt_of_le h with hn | hn
    · subst k
      exact ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl⟩
    · obtain ⟨h₁, h₂, h₃⟩ := ih (by omega)
      rw [tailStage_succ]
      exact ⟨h₁.trans ⟨_, rfl⟩, h₂.trans ⟨_, rfl⟩, h₃.trans ⟨_, rfl⟩⟩

private theorem prefix_getD {a b : List ℝ} (hab : a <+: b) {k : ℕ} (hk : k < a.length) :
    b.getD k 0 = a.getD k 0 := by
  obtain ⟨v, rfl⟩ := hab
  exact getD_append_left hk

private theorem prefix_represents_eval {a b : List ℝ} (hab : a <+: b) :
    Represents (rpsEval b) a := by
  intro k hk
  rw [coefficient_eval, prefix_getD hab hk]

theorem tailStage_ell_zero (p : Parameter) (n : ℕ) :
    (tailStage p n).1.getD 0 0 = 0 :=
  (prefix_getD (tailStage_prefix p (Nat.zero_le n)).1 (by simp [(tailStage_length p 0).1])).trans rfl

private theorem tailStage_psi_zero (p : Parameter) (n : ℕ) :
    (tailStage p n).2.1.getD 0 0 = p 2 :=
  (prefix_getD (tailStage_prefix p (Nat.zero_le n)).2.1 (by simp [(tailStage_length p 0).2.1])).trans rfl

attribute [local irreducible] tailStage

private theorem rpsEval_zero (c : List ℝ) : rpsEval c 0 = c.getD 0 0 := by
  simpa only [timeCoefficient_zero] using coefficient_eval c 0

theorem tailPolynomial_traces (p : Parameter) :
    rpsEval (tailPoly p 28).1 0 = 0 ∧ rpsEval (tailPoly p 28).2.1 0 = p 2 := by
  rw [tailPoly_eq_stage, rpsEval_zero, rpsEval_zero]
  exact ⟨tailStage_ell_zero p 29, tailStage_psi_zero p 29⟩

private theorem coefficient_deriv (f : ℝ → ℝ) (n : ℕ) :
    coefficient (deriv f) n = ((n : ℝ) + 1) * coefficient f (n + 1) := by
  simpa only [derivWithin_univ] using (timeCoefficient_deriv (S := univ) (x := 0) (f := f) n)

private theorem coefficient_squared_deriv {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (κ : ℝ) (n : ℕ) :
    coefficient (fun s => s ^ 2 * deriv w s / κ) n =
      if n = 0 then 0 else ((n - 1 : ℕ) : ℝ) * coefficient w (n - 1) / κ := by
  have hw' : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.mp hw).2
  let g : ℝ → ℝ := id * (id * deriv w)
  have heq : (fun s => s ^ 2 * deriv w s / κ) =
      fun s => κ⁻¹ * g s := by
    funext s
    simp only [g, Pi.mul_apply, id_eq, div_eq_mul_inv]
    ring
  rw [heq]
  change timeCoefficient univ 0 (fun s => κ⁻¹ * g s) n = _
  rw [timeCoefficient_const_mul]
  change κ⁻¹ * coefficient (id * (id * deriv w)) n = _
  have hg : ContDiffAt ℝ ∞ (id * deriv w) 0 :=
    contDiffAt_id.mul hw'.contDiffAt
  rw [coefficient_id_mul hg]
  rcases n with _ | _ | n
  · simp
  · simp [coefficient_id_mul hw'.contDiffAt 0]
  · simp only [show n + 2 ≠ 0 by omega, ↓reduceIte]
    rw [show n + 2 - 1 = n + 1 by omega,
      coefficient_id_mul hw'.contDiffAt]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [coefficient_deriv, Nat.cast_succ, div_eq_mul_inv]
    ring

private theorem getD_append_at {c : List ℝ} {n : ℕ} (a : ℝ) (h : c.length = n) :
    (c ++ [a]).getD n 0 = a := by
  subst n
  exact getD_append_last c a

def tailStageRhs (p : Parameter) (n : ℕ) : List ℝ × List ℝ :=
  let c := tailStage p n
  tailRhsStep (p 0) (p 1) (timeSeries n) c.1 c.2.1 (c.2.2 ++ [0])

theorem tailStage_update (p : Parameter) (n : ℕ) :
    let c := tailStage p n
    let rhs := tailStageRhs p n
    let correction := if n = 0 then 0 else
      ((n - 1 : ℕ) : ℝ) * c.2.2.getD (n - 1) 0 / polynomialStiffness p
    (tailStage p (n + 1)).1.getD (n + 1) 0 = rhs.1.getD n 0 / ((n : ℝ) + 1) ∧
      (tailStage p (n + 1)).2.1.getD (n + 1) 0 =
        (rhs.2.getD n 0 - correction) / ((n : ℝ) + 1) ∧
      (tailStage p (n + 1)).2.2.getD n 0 = rhs.2.getD n 0 - correction := by
  obtain ⟨h₁, h₂, h₃⟩ := tailStage_length p n
  simp only [tailStage_succ, appendTailOrder, h₃, Nat.cast_succ, tailStageRhs]
  rw [getD_append_at _ h₁, getD_append_at _ h₂, getD_append_at _ h₃]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]

/-- The current real coefficient lists determine the coefficients used
by the next recursion step. -/
theorem tailStage_rhs_coefficients (p : Parameter) (hp : p ∈ tailBox) (n : ℕ) :
    let c := tailStage p n
    let ℓ := rpsEval c.1
    let ψ := rpsEval c.2.1
    let w := rpsEval (c.2.2 ++ [0])
    let rhs := tailStageRhs p n
    letI : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
    rhs.1.getD n 0 = coefficient (fun s => tailF 0 s (ψ s) (w s)) n ∧
      rhs.2.getD n 0 = coefficient (fun s => tailRelativeForce 0 (p 1) s (ℓ s) (ψ s) (w s)) n := by
  let c := tailStage p n
  let _ : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
  have hzero : rpsEval c.1 0 = 0 := (rpsEval_zero _).trans (tailStage_ell_zero p n)
  obtain ⟨hℓ, hψ, hw⟩ := tailStage_length p n
  exact tailRhsStep_coeff (p 1) (eval_smooth _) (eval_smooth _) (eval_smooth _) hzero hℓ hψ hw
    (prefix_represents_eval List.prefix_rfl) (prefix_represents_eval List.prefix_rfl)
    (prefix_represents_eval ⟨[0], rfl⟩)

theorem tailPolynomial_speed_hasDerivAt (p : Parameter) (s : ℝ) :
    HasDerivAt (rpsEval (tailPoly p 28).2.1) (rpsEval (tailPoly p 28).2.2 s) s := by
  rw [tailPoly_eq_stage]
  apply (rpsEval_hasDerivAt _ s).congr_deriv
  change rpsEval (rpsDeriv (tailStage p 29).2.1) s = rpsEval (tailStage p 29).2.2 s
  have hlen : (rpsDeriv (tailStage p 29).2.1).length = (tailStage p 29).2.2.length := by
    simp [rpsDeriv, (tailStage_length p 29).2.1, (tailStage_length p 29).2.2]
  simp only [rpsEval, hlen]
  apply sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have hk' : k < 29 := by simpa only [(tailStage_length p 29).2.2] using hk
  have h₂ := (tailStage_length p (k + 1)).2.1
  have h₃ := (tailStage_length p (k + 1)).2.2
  have hψ := prefix_getD (tailStage_prefix p (by omega : k + 1 ≤ 29)).2.1
    (show k + 1 < (tailStage p (k + 1)).2.1.length by omega)
  have hw := prefix_getD (tailStage_prefix p (by omega : k + 1 ≤ 29)).2.2
    (show k < (tailStage p (k + 1)).2.2.length by omega)
  obtain ⟨_, hupψ, hupw⟩ := tailStage_update p k
  have hn : (k : ℝ) + 1 ≠ 0 := by positivity
  have hkD : k < (tailStage p 29).2.1.length - 1 := by rw [(tailStage_length p 29).2.1]; omega
  have hD : (rpsDeriv (tailStage p 29).2.1).getD k 0 =
      ((k : ℝ) + 1) * (tailStage p 29).2.1.getD (k + 1) 0 := by
    simp only [rpsDeriv, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hkD,
      Option.map_some, Option.getD_some, Nat.cast_succ]
  rw [hD, hψ, hw, hupψ, hupw]
  field_simp [hn]

open TailStartVerification in
/-- The recursion cancels both polynomial defects through order 28
for every parameter in the constant-viscosity cube. -/
theorem tailPolynomialResidual_iteratedDeriv_zero {p : Parameter} (hp : p ∈ tailBox)
    (i : Fin 2) (n : ℕ) (hn : n ≤ 28) : iteratedDeriv n (tailPolynomialResidual p i) 0 = 0 := by
  let _ : ProfileNormalization := ⟨p 0, tailBox_eps_pos hp⟩
  let ℓ := rpsEval (tailStage p 29).1
  let ψ := rpsEval (tailStage p 29).2.1
  let w := rpsEval (tailStage p 29).2.2
  let κ := polynomialStiffness p
  let F (s : ℝ) := tailF 0 s (ψ s) (w s)
  let H (s : ℝ) := tailRelativeForce 0 (p 1) s (ℓ s) (ψ s) (w s)
  let P (s : ℝ) := s ^ 2 * deriv w s / κ + w s
  have hκ : tailStiffness 0 (p 1) = κ := by
    simp [κ, polynomialStiffness, tailStiffness, tailViscousScale, b_zero, pow_two,
      show epsilon = p 0 from rfl]
  have hℓ₀ : ℓ 0 = 0 := by
    change rpsEval (tailStage p 29).1 0 = 0
    rw [rpsEval_zero, tailStage_ell_zero]
  have hℓ : ContDiff ℝ ∞ ℓ := eval_smooth _
  have hψ : ContDiff ℝ ∞ ψ := eval_smooth _
  have hw : ContDiff ℝ ∞ w := eval_smooth _
  obtain ⟨h₁, h₂, h₃⟩ := tailStage_length p n
  obtain ⟨h₄, _, h₆⟩ := tailStage_length p (n + 1)
  obtain ⟨hL, hS, hW⟩ := tailStage_prefix p (by omega : n ≤ 29)
  obtain ⟨hL', _, hW'⟩ := tailStage_prefix p (by omega : n + 1 ≤ 29)
  obtain ⟨hF, hH⟩ := tailRhsStep_coeff (p 1) hℓ hψ hw hℓ₀ h₁ h₂ h₃
    (prefix_represents_eval hL) (prefix_represents_eval hS) (prefix_represents_eval hW)
  rw [show epsilon = p 0 from rfl] at hF hH
  obtain ⟨hℓnew, _, hwnew⟩ := tailStage_update p n
  dsimp only [tailStageRhs] at hℓnew hwnew
  have hmass (s : ℝ) : tailPolynomialResidual p 0 s = deriv ℓ s - F s := by
    simpa only [tailPoly_eq_stage, ℓ, ψ, w, F] using tailPolynomialResidual_mass p s
  have hmom (s : ℝ) : tailPolynomialResidual p 1 s = P s - H s := by
    simpa only [tailPoly_eq_stage, ℓ, ψ, w, P, H, ← hκ] using
      tailPolynomialResidual_momentum p rfl s
  have hz0 : (0 : ℝ) ∈ Icc 0 tailH := ⟨le_rfl, tailH_pos.le⟩
  have hℓ' := ((contDiff_infty_iff_deriv.mp hℓ).2).contDiffAt (x := 0)
  have hw' := ((contDiff_infty_iff_deriv.mp hw).2).contDiffAt (x := 0)
  have hP' : ContDiffAt ℝ ∞ (fun s : ℝ => s ^ 2 * deriv w s / κ) 0 :=
    ((contDiffAt_id.pow 2).mul hw').div_const _
  have hP : ContDiffAt ℝ ∞ P 0 := hP'.add hw.contDiffAt
  have hFC : ContDiffAt ℝ ∞ F 0 := by
    rw [show F = deriv ℓ - tailPolynomialResidual p 0 from funext fun s => by
      change F s = deriv ℓ s - tailPolynomialResidual p 0 s
      rw [hmass s]; ring]
    exact hℓ'.sub (tailPolynomialResidual_deriv_bound hp 0 hz0).1
  have hHC : ContDiffAt ℝ ∞ H 0 := by
    rw [show H = P - tailPolynomialResidual p 1 from funext fun s => by
      change H s = P s - tailPolynomialResidual p 1 s
      rw [hmom s]; ring]
    exact hP.sub (tailPolynomialResidual_deriv_bound hp 1 hz0).1
  suffices hh : coefficient (tailPolynomialResidual p i) n = 0 by
    simpa [timeCoefficient, iteratedDerivWithin_univ,
      div_eq_zero_iff, (show (n.factorial : ℝ) ≠ 0 by exact_mod_cast n.factorial_ne_zero)] using hh
  have hn₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  fin_cases i
  · change coefficient (tailPolynomialResidual p 0) n = 0
    rw [show tailPolynomialResidual p 0 = deriv ℓ - F from funext hmass,
      coefficient_sub hℓ' hFC, coefficient_deriv]
    change ((n : ℝ) + 1) * coefficient (rpsEval (tailStage p 29).1) (n + 1) - _ = 0
    rw [coefficient_eval, prefix_getD hL' (by omega), hℓnew, hF]
    field_simp [hn₁]
    exact sub_self _
  · change coefficient (tailPolynomialResidual p 1) n = 0
    rw [show tailPolynomialResidual p 1 = P - H from funext hmom, coefficient_sub hP hHC]
    change coefficient ((fun s : ℝ => s ^ 2 * deriv w s / κ) + w) n - coefficient H n = 0
    rw [coefficient_add hP' hw.contDiffAt, coefficient_squared_deriv hw]
    change _ + coefficient (rpsEval (tailStage p 29).2.2) n - _ = 0
    rw [coefficient_eval (tailStage p 29).2.2 n, prefix_getD hW' (by omega), hwnew, hH]
    by_cases hz : n = 0
    · simp [hz, H]
    · simp only [hz, ↓reduceIte, κ]
      rw [coefficient_eval, prefix_getD hW (by omega)]
      ring

open TailStartVerification in
theorem tailPolynomialResidual_le {p : Parameter} (hp : p ∈ tailBox)
    (i : Fin 2) {s : ℝ} (hs : s ∈ Icc 0 tailH) :
    |tailPolynomialResidual p i s| ≤ (tailDefectBudget i : ℝ) :=
  tailPolynomialResidual_le_of_zero_jet hp i (tailPolynomialResidual_iteratedDeriv_zero hp i) hs

open TailStartVerification in
theorem tailPolynomialResidual_lt {p : Parameter} (hp : p ∈ tailBox)
    (i : Fin 2) {s : ℝ} (hs : s ∈ Icc 0 tailH) :
    |tailPolynomialResidual p i s| < (tailDefectBudget i : ℝ) :=
  tailPolynomialResidual_lt_of_zero_jet hp i (tailPolynomialResidual_iteratedDeriv_zero hp i) hs

end

end ConstantViscosity
