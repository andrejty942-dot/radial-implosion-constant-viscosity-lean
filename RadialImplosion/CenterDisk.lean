module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.UniformEmbedding

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace RadialImplosion.Center

noncomputable section

abbrev Disk := closedBall (0 : ℂ) (1 / 2 : ℝ)
abbrev DiskContinuous := C(Disk, ℂ)

def diskExtension (f : DiskContinuous) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ Disk then f ⟨z, hz⟩ else 0

theorem diskExtension_apply (f : DiskContinuous) {z : ℂ} (hz : z ∈ Disk) :
    diskExtension f z = f ⟨z, hz⟩ := by
  simp [diskExtension, hz]

theorem continuousOn_diskExtension (f : DiskContinuous) :
    ContinuousOn (diskExtension f) Disk := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : Disk.domRestrict (diskExtension f) = f := by
    funext z
    exact diskExtension_apply f z.2
  rw [heq]
  exact f.continuous

def diskAnalyticSet : Set DiskContinuous :=
  {f | DifferentiableOn ℂ (diskExtension f) (ball (0 : ℂ) (1 / 2 : ℝ))}

/-- Continuous functions on the closed half disk that are holomorphic inside. -/
abbrev AnalyticDisk := diskAnalyticSet

private theorem diskAnalyticSet_isClosed : IsClosed diskAnalyticSet := by
  apply IsSeqClosed.isClosed
  intro u f hu huf
  have hloc : TendstoLocallyUniformlyOn (fun n z => diskExtension (u n) z)
      (diskExtension f) atTop (ball (0 : ℂ) (1 / 2 : ℝ)) := by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    rw [tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [huf.eventually (Metric.ball_mem_nhds f hε)] with n hn z hz
    have hzD : z ∈ Disk := ball_subset_closedBall hz
    have hnorm : ‖(u n - f) ⟨z, hzD⟩‖ ≤ ‖u n - f‖ :=
      (u n - f).norm_coe_le_norm ⟨z, hzD⟩
    have hdist : dist (diskExtension f z) (diskExtension (u n) z) ≤ ‖u n - f‖ := by
      rw [diskExtension_apply f hzD, diskExtension_apply (u n) hzD]
      rw [dist_eq_norm, norm_sub_rev]
      exact hnorm
    have hball : dist (u n) f < ε := Metric.mem_ball.mp hn
    exact lt_of_le_of_lt hdist (by simpa [dist_eq_norm] using hball)
  have hanalytic : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (diskExtension (u n)) (ball (0 : ℂ) (1 / 2 : ℝ)) :=
    Filter.Eventually.of_forall (fun n => hu n)
  have hlim := hloc.differentiableOn hanalytic isOpen_ball
  change DifferentiableOn ℂ (diskExtension f) (ball (0 : ℂ) (1 / 2 : ℝ))
  exact hlim

instance analyticDiskCompleteSpace : CompleteSpace AnalyticDisk :=
  diskAnalyticSet_isClosed.completeSpace_coe

def ofComplexFunction (f : ℂ → ℂ) (hC : ContinuousOn f Disk)
    (hD : DifferentiableOn ℂ f (ball (0 : ℂ) (1 / 2 : ℝ))) : AnalyticDisk := by
  let g : DiskContinuous := ⟨Disk.domRestrict f,
    (continuousOn_iff_continuous_domRestrict).mp hC⟩
  refine ⟨g, ?_⟩
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply ((hD z hz).differentiableAt (isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  have hwd : w ∈ Disk := ball_subset_closedBall hw
  rw [diskExtension_apply g hwd]
  change f w = f w
  rfl

theorem diskEval_norm_le (f : AnalyticDisk) (z : Disk) : ‖f.1 z‖ ≤ ‖f.1‖ :=
  f.1.norm_coe_le_norm z

def zeroAnalyticDisk : AnalyticDisk :=
  ⟨0, by
    intro z hz
    have hconst : diskExtension (0 : DiskContinuous) = fun _ : ℂ => 0 := by
      funext w
      by_cases hw : w ∈ Disk <;> simp [diskExtension, hw]
    rw [hconst]
    exact differentiableWithinAt_const (0 : ℂ)
  ⟩

abbrev CenterDiskBall := {f : AnalyticDisk // f ∈ closedBall zeroAnalyticDisk (0.08 : ℝ)}

instance centerDiskBallCompleteSpace : CompleteSpace CenterDiskBall :=
  (isClosed_closedBall : IsClosed (closedBall zeroAnalyticDisk (0.08 : ℝ))).completeSpace_coe

def realOnDiskSet : Set DiskContinuous :=
  {f | ∀ x : ℝ, ∀ hx : |x| ≤ 1 / 2,
    (f ⟨(x : ℂ), by rw [mem_closedBall, dist_zero_right, Complex.norm_real]; exact hx⟩).im = 0}

theorem realOnDiskSet_isClosed : IsClosed realOnDiskSet := by
  apply IsSeqClosed.isClosed
  intro u f hu huf
  intro x hx
  let z : Disk := ⟨(x : ℂ), by
    rw [mem_closedBall, dist_zero_right, Complex.norm_real]
    exact hx⟩
  have heval : Tendsto (fun n => ((u n) z).im) atTop (𝓝 ((f z).im)) := by
    have hev := (continuous_eval_const z).continuousAt.tendsto.comp huf
    exact Complex.continuous_im.continuousAt.tendsto.comp hev
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have heq : (fun n => ((u n) z).im) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [] with n
    exact hu n x hx
  have hevalZero : Tendsto (fun n => ((u n) z).im) atTop (𝓝 0) :=
    (tendsto_congr' heq).2 hzero
  exact (tendsto_nhds_unique hevalZero heval).symm

end

end RadialImplosion.Center
