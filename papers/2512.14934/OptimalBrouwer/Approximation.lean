module

public import OptimalBrouwer.Basic
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.EMetricSpace.Paracompact

@[expose] public section

/-!
# Continuous local convex approximations

Compactness turns the pointwise neighborhood condition for ε-continuity into
a uniform radius. A partition of unity then gives a continuous map whose
value at each point lies in the convex hull of nearby image values. This is
the averaging map used in the paper, without introducing a simplicial
complex or its geometric realization.
-/

noncomputable section

open Set Metric
open scoped Topology

namespace OptimalBrouwer

/-- On a compact metric domain, ε-continuity controls the image of every
ball of one uniform positive radius. No enlargement of ε is necessary. -/
theorem IsEpsContinuous.exists_uniform_ball_image_ediam_le
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [PseudoEMetricSpace Y]
    {ε : ℝ} {f : X → Y} (hf : IsEpsContinuous ε f) :
    ∃ δ > 0, ∀ x, Metric.ediam (f '' Metric.ball x δ) ≤ ENNReal.ofReal ε := by
  choose U hU hdiam using hf
  obtain ⟨δ, hδ, hsmall⟩ := lebesgue_number_lemma_of_metric
    (s := (univ : Set X)) isCompact_univ
    (c := fun x => interior (U x)) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hU x)⟩)
  refine ⟨δ, hδ, fun x => ?_⟩
  obtain ⟨z, hz⟩ := hsmall x (mem_univ x)
  exact (Metric.ediam_mono (image_mono (hz.trans interior_subset))).trans (hdiam z)

/-- A continuous convex approximation exists at every positive spatial scale.
The constant value `f x` is a valid local selection near `x`; the standard
partition-of-unity theorem combines these local selections. -/
theorem exists_continuous_mem_convexHull_ball_image
    {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X → E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : C(X, E), ∀ x, F x ∈ convexHull ℝ (f '' Metric.ball x δ) := by
  apply exists_continuous_forall_mem_convex_of_local_const
  · intro x
    exact convex_convexHull ℝ _
  · intro x
    refine ⟨f x, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
    apply subset_convexHull ℝ _
    exact ⟨x, by simpa only [Metric.mem_ball, dist_comm] using hy, rfl⟩

/-- The continuous local convex approximation takes values in the closed
unit ball whenever the original function does. -/
theorem exists_continuous_ball_approximation {n : ℕ} (f : Ball n → Ball n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Ball n → Ball n, Continuous F ∧
      ∀ x, (F x : EuclideanSpace ℝ (Fin n)) ∈
        convexHull ℝ ((fun z => (f z : EuclideanSpace ℝ (Fin n))) '' Metric.ball x δ) := by
  obtain ⟨F, hF⟩ := exists_continuous_mem_convexHull_ball_image
    (fun z => (f z : EuclideanSpace ℝ (Fin n))) hδ
  have hball (x : Ball n) : F x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    apply convexHull_min ?_ (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (hF x)
    rintro z ⟨y, _, rfl⟩
    exact (f y).property
  exact ⟨fun x => ⟨F x, hball x⟩, F.continuous.subtype_mk hball, hF⟩

end OptimalBrouwer
