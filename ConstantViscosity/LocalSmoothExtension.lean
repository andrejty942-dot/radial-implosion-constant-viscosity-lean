import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Filter Metric Set
open scoped BigOperators ContDiff Topology

namespace ConstantViscosity

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The given map agrees with a smooth local extension on the indicated domain. -/
def SmoothExtensionAt (f : X → Y) (S : Set X) (x : X) : Prop :=
  ∃ g, ContDiffAt ℝ ∞ g x ∧ f =ᶠ[𝓝[S] x] g

theorem SmoothExtensionAt.of_smooth {f : X → Y} {S : Set X} {x : X}
    (h : ContDiffAt ℝ ∞ f x) : SmoothExtensionAt f S x := ⟨f, h, EventuallyEq.rfl⟩

theorem SmoothExtensionAt.contDiffWithinAt {f : X → Y} {S : Set X} {x : X}
    (h : SmoothExtensionAt f S x) (hx : x ∈ S) : ContDiffWithinAt ℝ ∞ f S x := by
  obtain ⟨g, hg, he⟩ := h
  exact hg.contDiffWithinAt.congr_of_eventuallyEq he (he.eq_of_nhdsWithin hx)

theorem SmoothExtensionAt.comp {f : X → Y} {g : Y → Z} {S : Set X} {D : Set Y} {x : X}
    (hg : SmoothExtensionAt g D (f x)) (hf : SmoothExtensionAt f S x)
    (hx : x ∈ S) (hm : MapsTo f S D) : SmoothExtensionAt (g ∘ f) S x := by
  have ht := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f
    (hf.contDiffWithinAt hx).continuousWithinAt
    (eventually_nhdsWithin_of_forall hm)
  obtain ⟨F, hF, heF⟩ := hf
  obtain ⟨G, hG, heG⟩ := hg
  refine ⟨G ∘ F, (show ContDiffAt ℝ ∞ G (F x) by rwa [← heF.eq_of_nhdsWithin hx]).comp x hF, ?_⟩
  filter_upwards [heF, ht.eventually heG] with y hy hy'
  exact hy'.trans (congrArg G hy)

theorem SmoothExtensionAt.map {f : X → Y} {g : Y → Z} {S : Set X} {x : X}
    (hf : SmoothExtensionAt f S x) (hg : ContDiffAt ℝ ∞ g (f x)) (hx : x ∈ S) :
    SmoothExtensionAt (fun y => g (f y)) S x :=
  (SmoothExtensionAt.of_smooth hg).comp hf hx (mapsTo_univ _ _)

theorem SmoothExtensionAt.prodMk {f : X → Y} {g : X → Z} {S : Set X} {x : X}
    (hf : SmoothExtensionAt f S x) (hg : SmoothExtensionAt g S x) :
    SmoothExtensionAt (fun y => (f y, g y)) S x := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  exact ⟨_, hF.prodMk hG, (eF.and eG).mono fun _ h => Prod.ext h.1 h.2⟩

theorem SmoothExtensionAt.sub {f g : X → Y} {S : Set X} {x : X}
    (hf : SmoothExtensionAt f S x) (hg : SmoothExtensionAt g S x) :
    SmoothExtensionAt (fun y => f y - g y) S x := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  exact ⟨_, hF.sub hG, (eF.and eG).mono fun _ h => congrArg₂ (· - ·) h.1 h.2⟩

theorem smoothExtensionAt_pi {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    {f : X → (j : ι) → E j} {S : Set X} {x : X}
    (h : ∀ j, SmoothExtensionAt (fun y => f y j) S x) : SmoothExtensionAt f S x := by
  classical
  choose g hs he using h
  refine ⟨fun y j => g j y, contDiffAt_pi.mpr hs, ?_⟩
  have he' := (Set.toFinite (univ : Set ι)).eventually_all.mpr (fun j _ => he j)
  exact he'.mono (fun y hy => funext (fun j => hy j (mem_univ j)))

private theorem C1_near {f : X → Y} {x : X} (hx : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 f y := by
  have h := (hx.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  simpa using h

/-- The local extensions on a compact set give one C¹ extension on a
neighborhood, by a finite smooth partition with positive sum there. -/
theorem exists_C1_extension_of_compact [FiniteDimensional ℝ X]
    {S : Set X} (hS : IsCompact S) {f : X → Y}
    (h : ∀ x ∈ S, SmoothExtensionAt f S x) :
    ∃ V, IsOpen V ∧ S ⊆ V ∧ ∃ g, ContDiffOn ℝ 1 g V ∧ EqOn g f S := by
  classical
  have hdata (x : S) : ∃ g r, 0 < r ∧
      (∀ y ∈ ball (x : X) (2 * r), ContDiffAt ℝ 1 g y) ∧ EqOn f g (S ∩ ball (x : X) (2 * r)) := by
    obtain ⟨g, hg, he⟩ := h x x.2
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((C1_near hg).and (eventuallyEq_nhdsWithin_iff.mp he))
    refine ⟨g, r / 2, half_pos hr, ?_, ?_⟩
    · intro y hy
      have hEq : 2 * (r / 2) = r := by ring
      exact (hball (hEq ▸ hy)).1
    · intro y hy
      have hEq : 2 * (r / 2) = r := by ring
      exact (hball (hEq ▸ hy.2)).2 hy.1
  choose g r hr hs he using hdata
  let b (x : S) : ContDiffBump (x : X) := ⟨r x / 2, r x, half_pos (hr x), by linarith [hr x]⟩
  obtain ⟨I, hI⟩ := hS.elim_finite_subcover (fun x : S => ball (x : X) (r x / 2))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hr _))⟩)
  let F (y : X) := ∑ x ∈ I, b x y • g x y
  let d (y : X) := ∑ x ∈ I, b x y
  let V := {y | d y ≠ 0}
  have hF : ContDiff ℝ 1 F := by
    rw [contDiff_iff_contDiffAt]
    intro y
    apply ContDiffAt.sum
    intro x _
    by_cases hy : y ∈ ball (x : X) (2 * r x)
    · exact (b x).contDiffAt.smul (hs x y hy)
    · have hnot : y ∉ tsupport (b x) := by
        rw [(b x).tsupport_eq]
        intro hh
        apply hy
        exact (mem_closedBall.mp hh).trans_lt (by linarith [hr x])
      have hzero : (fun z => b x z • g x z) =ᶠ[𝓝 y] (fun _ => (0 : Y)) := by
        filter_upwards [isOpen_compl_iff.mpr isClosed_closure |>.mem_nhds hnot] with z hz
        have hz' : z ∉ Function.support (b x) := fun hz' => hz (subset_closure hz')
        rw [Function.notMem_support.mp hz', zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hd : ContDiff ℝ 1 d := ContDiff.sum (fun x _ => (b x).contDiff)
  have hsub : S ⊆ V := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (hI hy)
    have hb : b x y = 1 := (b x).one_of_mem_closedBall (ball_subset_closedBall hxy)
    exact (lt_of_lt_of_le (by rw [hb]; norm_num : 0 < b x y)
      (Finset.single_le_sum (fun z _ => (b z).nonneg) hx)).ne'
  refine ⟨V, isOpen_ne_fun hd.continuous continuous_const, hsub, fun y => (d y)⁻¹ • F y, ?_, ?_⟩
  · intro y hy
    exact ((hd.contDiffAt.inv hy).smul hF.contDiffAt).contDiffWithinAt
  · intro y hy
    have heq : F y = d y • f y := by
      unfold F d
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hz : b x y = 0
      · simp [hz]
      · have hb : y ∈ ball (x : X) (r x) := by
          have hm : y ∈ Function.support (b x) := hz
          simpa only [(b x).support_eq] using hm
        rw [← he x ⟨hy, ball_subset_ball (by linarith [hr x]) hb⟩]
    change (d y)⁻¹ • F y = f y
    rw [heq, ← mul_smul, inv_mul_cancel₀ (hsub hy), one_smul]

end ConstantViscosity
