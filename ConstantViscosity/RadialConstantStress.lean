import ConstantViscosity.PhysicalRescaling

open Finset Set RadialImplosion
open scoped ContDiff

namespace ConstantViscosity

noncomputable section

def spatialDivergence (u : VectorField) : ScalarField :=
  fun z => ∑ j, spaceDeriv j (fun y => u y j) z

def spatialLaplacian (u : VectorField) : VectorField :=
  fun z i => ∑ j, spaceDeriv j (spaceDeriv j (fun y => u y i)) z

def lameStress (μ lam : ℝ) (u : VectorField) (i j : Fin 3) : ScalarField :=
  fun z => μ * constantStress u i j z + if i = j then lam * spatialDivergence u z else 0

def solvesPhysicalMomentum (T K μ lam : ℝ) (ρ : ScalarField) (u f : VectorField) : Prop :=
  ∀ z ∈ timeStrip T, ∀ i,
    ρ z * (timeDeriv (fun w => u w i) z + ∑ j, u z j * spaceDeriv j (fun w => u w i) z) +
      spaceDeriv i (fun w => K * ρ w ^ gamma) z =
      (∑ j, spaceDeriv j (lameStress μ lam u i j) z) + ρ z * f z i

private def spatialPartial (i : Fin 3) (f : Point → ℝ) (x : Point) : ℝ :=
  deriv (fun s : ℝ => f (x + s • axis i)) 0

private theorem spatialPartial_eq (i : Fin 3) {f : Point → ℝ} {x : Point}
    (hf : DifferentiableAt ℝ f x) : spatialPartial i f x = fderiv ℝ f x (axis i) := by
  have hline : HasDerivAt (fun s : ℝ => x + s • axis i) (axis i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (axis i)).const_add x
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).deriv

private theorem spatialPartial_smooth (i : Fin 3) {f : Point → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (spatialPartial i f) := by
  have h : spatialPartial i f = fun x => fderiv ℝ f x (axis i) :=
    funext fun _ => spatialPartial_eq i (hf.differentiable (by simp) _)
  rw [h]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem spatialPartial_comm {f : Point → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : Point) (i j : Fin 3) :
    spatialPartial i (spatialPartial j f) x = spatialPartial j (spatialPartial i f) x := by
  have hd (i j : Fin 3) :
      spatialPartial i (spatialPartial j f) x = fderiv ℝ (fderiv ℝ f) x (axis i) (axis j) := by
    rw [spatialPartial_eq i ((spatialPartial_smooth j hf).differentiable (by simp) x)]
    rw [show spatialPartial j f = (ContinuousLinearMap.apply ℝ ℝ (axis j)) ∘ fderiv ℝ f from
      funext fun y => spatialPartial_eq j (hf.differentiable (by simp) y)]
    have hc : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    have h := hc.differentiable (by simp) x
    exact congrArg (fun L : Point →L[ℝ] ℝ => L (axis i))
      (((ContinuousLinearMap.apply ℝ ℝ (axis j)).hasFDerivAt.comp x h.hasFDerivAt).fderiv)
  rw [hd, hd]
  exact (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) _ _

private theorem smooth_slice {T : ℝ} {u : VectorField} (hu : ContDiffOn ℝ ∞ u (timeStrip T))
    {t : ℝ} (ht : t ∈ Ico 0 T) (i : Fin 3) : ContDiff ℝ ∞ (fun x : Point => u (t, x) i) := by
  rw [← contDiffOn_univ]
  exact (contDiffOn_pi.mp hu i).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun x _ => ⟨ht, mem_univ x⟩)

private theorem radial_partials_symmetric {T : ℝ} {u : VectorField}
    (hu : ContDiffOn ℝ ∞ u (timeStrip T)) (hrad : vectorRadial T u)
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : Point) (i j : Fin 3) :
    spatialPartial j (fun y => u (t, y) i) x = spatialPartial i (fun y => u (t, y) j) x := by
  obtain ⟨g, hg⟩ := hrad
  let k (r : ℝ) := u (t, r • axis 0) 0 / r
  have hk (r : ℝ) (hr : 0 < r) : k r = g t r := by
    have h := congrFun (hg (t, r • axis 0) ⟨ht, mem_univ _⟩) 0
    rw [radius_smul, radius_axis_zero, abs_of_pos hr, mul_one] at h
    have he : u (t, r • axis 0) 0 = g t r * r := by
      simpa [Pi.smul_apply, smul_eq_mul, axis, mul_comm] using h
    dsimp [k]
    rw [he, mul_div_cancel_right₀ _ hr.ne']
  have he (y : Point) (i : Fin 3) : u (t, y) i = k (radius y) * y i := by
    have hu := congrFun (hg (t, y) ⟨ht, mem_univ y⟩) i
    change u (t, y) i = g t (radius y) * y i at hu
    by_cases hr : 0 < radius y
    · rw [hk _ hr, hu]
    · have hzero : y = 0 := norm_eq_zero.mp
        (le_antisymm ((norm_le_radius y).trans (le_of_not_gt hr)) (norm_nonneg _))
      rw [hu, hzero]
      simp
  rw [funext fun y => he y i, funext fun y => he y j]
  by_cases hx : 0 < radius x
  · have hd : DifferentiableAt ℝ k (radius x) := by
      unfold k
      exact (((smooth_slice hu ht 0).differentiable (by simp) _).comp _
        (differentiableAt_id.smul_const (axis 0))).div differentiableAt_id hx.ne'
    change spaceDeriv j (fun z => k (radius z.2) * z.2 i) (t, x) =
      spaceDeriv i (fun z => k (radius z.2) * z.2 j) (t, x)
    rw [spaceDeriv_radial_component hx hd i j t, spaceDeriv_radial_component hx hd j i t]
    by_cases hij : i = j <;> simp [hij, eq_comm] <;> ring
  · have hzero : x = 0 := norm_eq_zero.mp
      (le_antisymm ((norm_le_radius x).trans (le_of_not_gt hx)) (norm_nonneg _))
    subst x
    by_cases hij : i = j
    · subst j
      rfl
    · have hOff (a b : Fin 3) (hne : a ≠ b) :
          spatialPartial b (fun y => k (radius y) * y a) 0 = 0 := by
        unfold spatialPartial
        simp [Pi.smul_apply, axis, hne]
      rw [hOff i j hij, hOff j i (Ne.symm hij)]

/-- A smooth radial velocity has curl zero, so both divergences reduce to
the componentwise spatial Laplacian, including at the origin. -/
theorem radial_constant_stress {T : ℝ} {u : VectorField} (hu : ContDiffOn ℝ ∞ u (timeStrip T))
    (hrad : vectorRadial T u) {z : SpaceTime} (hz : z ∈ timeStrip T) (i : Fin 3) :
    spaceDeriv i (spatialDivergence u) z = spatialLaplacian u z i ∧
      (∑ j, spaceDeriv j (constantStress u i j) z) = 2 * spatialLaplacian u z i := by
  let F (i : Fin 3) (x : Point) := u (z.1, x) i
  have hF (i : Fin 3) : ContDiff ℝ ∞ (F i) := smooth_slice hu hz.1 i
  have hSymm (j : Fin 3) :
      spatialPartial i (F j) = spatialPartial j (F i) :=
    funext fun x => radial_partials_symmetric hu hrad hz.1 x j i
  have hLap (j : Fin 3) :
      spatialPartial i (spatialPartial j (F j)) z.2 =
        spatialPartial j (spatialPartial j (F i)) z.2 := by
    rw [spatialPartial_comm (hF j), hSymm j]
  constructor
  · change spatialPartial i (fun x => ∑ j, spatialPartial j (F j) x) z.2 =
      ∑ j, spatialPartial j (spatialPartial j (F i)) z.2
    change deriv (fun s : ℝ => ∑ j, spatialPartial j (F j) (z.2 + s • axis i)) 0 = _
    have hd (j : Fin 3) : DifferentiableAt ℝ
        (fun s : ℝ => spatialPartial j (F j) (z.2 + s • axis i)) 0 :=
      ((spatialPartial_smooth j (hF j)).differentiable (by simp) _).comp _ (by fun_prop)
    rw [deriv_fun_sum (fun j _ => hd j)]
    exact Finset.sum_congr rfl fun j _ => hLap j
  · change (∑ j, spatialPartial j (fun x => spatialPartial j (F i) x +
      spatialPartial i (F j) x) z.2) = 2 * ∑ j, spatialPartial j (spatialPartial j (F i)) z.2
    simp only [hSymm, ← two_mul]
    unfold spatialPartial
    simp only [deriv_const_mul_field, mul_sum]

theorem lameStress_divergence {T μ lam : ℝ} {u : VectorField}
    (hu : ContDiffOn ℝ ∞ u (timeStrip T)) (hrad : vectorRadial T u)
    {z : SpaceTime} (hz : z ∈ timeStrip T) (i : Fin 3) :
    (∑ j, spaceDeriv j (lameStress μ lam u i j) z) =
      (2 * μ + lam) * spatialLaplacian u z i := by
  obtain ⟨hgrad, hstress⟩ := radial_constant_stress hu hrad hz i
  let F (j : Fin 3) (x : Point) := u (z.1, x) j
  have hF (j : Fin 3) : ContDiff ℝ ∞ (F j) := smooth_slice hu hz.1 j
  have hline (j : Fin 3) : Differentiable ℝ (fun s : ℝ => z.2 + s • axis j) := by fun_prop
  have hD (j : Fin 3) :
      spaceDeriv j (lameStress μ lam u i j) z =
        μ * spaceDeriv j (constantStress u i j) z +
          if i = j then lam * spaceDeriv i (spatialDivergence u) z else 0 := by
    by_cases h : i = j
    · subst j
      have hsm (k : Fin 3) : Differentiable ℝ
          (fun s : ℝ => spatialPartial k (F k) (z.2 + s • axis i)) :=
        ((spatialPartial_smooth k (hF k)).differentiable (by simp)).comp (hline i)
      let a (s : ℝ) := constantStress u i i (z.1, z.2 + s • axis i)
      let g (s : ℝ) := spatialDivergence u (z.1, z.2 + s • axis i)
      have ha : Differentiable ℝ a := (hsm i).add (hsm i)
      have hg : Differentiable ℝ g := Differentiable.fun_sum fun k _ => hsm k
      simp only [lameStress, spaceDeriv, ite_true]
      change deriv ((fun s => μ * a s) + (fun s => lam * g s)) 0 =
        μ * deriv a 0 + lam * deriv g 0
      rw [deriv_add (ha.const_mul μ).differentiableAt (hg.const_mul lam).differentiableAt]
      simp only [deriv_const_mul_field]
    · simp only [lameStress, spaceDeriv, ite_eq_right h, add_zero,
        deriv_const_mul_field]
  rw [show (∑ j, spaceDeriv j (lameStress μ lam u i j) z) =
      ∑ j, (μ * spaceDeriv j (constantStress u i j) z +
        if i = j then lam * spaceDeriv i (spatialDivergence u) z else 0) from
    Finset.sum_congr rfl fun j _ => hD j]
  rw [sum_add_distrib, ← mul_sum, hstress]
  simp [hgrad] <;> ring

theorem solvesPhysicalMomentum_iff_radial {T K μ lam : ℝ} {ρ : ScalarField} {u f : VectorField}
    (hu : ContDiffOn ℝ ∞ u (timeStrip T)) (hrad : vectorRadial T u) :
    solvesPhysicalMomentum T K μ lam ρ u f ↔ solvesRadialMomentum T K (2 * μ + lam) ρ u f := by
  unfold solvesPhysicalMomentum solvesRadialMomentum
  have he (z : SpaceTime) (hz : z ∈ timeStrip T) (i : Fin 3) :
      (∑ j, spaceDeriv j (lameStress μ lam u i j) z) =
        ((2 * μ + lam) / 2) * ∑ j, spaceDeriv j (constantStress u i j) z := by
    rw [lameStress_divergence hu hrad hz, (radial_constant_stress hu hrad hz i).2]
    ring
  exact ⟨fun h z hz i => by simpa only [he z hz i] using h z hz i,
    fun h z hz i => by simpa only [he z hz i] using h z hz i⟩

end

end ConstantViscosity
