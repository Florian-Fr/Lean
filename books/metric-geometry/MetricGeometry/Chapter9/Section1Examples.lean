module

public import TopComb.ModelSpaces.Overview

/-!
# Chapter 9, Section 1: open subsets and products

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, p. 310: 9.1.4 and 9.1.5.

Spaces of curvature at most `k` are given by `CurvatureLE k X`. This contains the condition of
Definition 9.1.1 that near every point any two points are joined by a shortest path. The induced
length metric of a subset is `TopComb.LengthStructures.intrinsicEDist`. The direct product is
`WithLp 2 (X × Y)`.
-/

@[expose] public section

open Set TauCeti TopComb.LengthSpaces TopComb.LengthStructures TopComb.MetricCones
  TopComb.ModelSpaces

namespace MetricGeometry

/-- **Example 9.1.4** (p. 310): an open subset of a length space of curvature at most `k` with its
induced length metric has curvature at most `k`. -/
theorem example_9_1_4 {X Y : Type*} [MetricSpace X] [IsLengthSpace X] [MetricSpace Y] {A : Set X}
    (hA : IsOpen A) (e : Y ≃ A) (he : ∀ y y', edist y y' = intrinsicEDist (e y) (e y')) (k : ℝ)
    [CurvatureLE k X] : CurvatureLE k Y :=
  curvatureLE_of_isOpen hA he

/-- **Example 9.1.4** (p. 310), Euclidean spaces: an open subset of `ℝⁿ` with its induced length
metric is nonpositively curved. -/
theorem example_9_1_4_euclidean {n : ℕ} {Y : Type*} [MetricSpace Y]
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsOpen A) (e : Y ≃ A)
    (he : ∀ y y', edist y y' = intrinsicEDist (e y) (e y')) : CurvatureLE 0 Y :=
  curvatureLE_of_isOpen hA he

/-- The plane without the closed discs with the centres `(1 / k, 0)` and the radii `1 / (k + 1)²`,
`k = 1, 2, …`. -/
def planeWithoutDiscs : Set ℂ :=
  {z | ∀ k : ℕ, 1 ≤ k → 1 / ((k : ℝ) + 1) ^ 2 < ‖z - ((1 / (k : ℝ) : ℝ) : ℂ)‖}

theorem planeWithoutDiscs_eq : planeWithoutDiscs = removedDiscs := by
  ext z
  rw [mem_removedDiscs]
  have e (j : ℕ) : ((j + 1 : ℕ) : ℝ) + 1 = j + 2 := by push_cast; ring
  refine ⟨fun h k => ?_, fun h k hk => ?_⟩
  · have := h (k + 1) (by omega)
    rwa [e, Nat.cast_succ] at this
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have := h j
    rwa [e, Nat.cast_succ]

/-- **Example 9.1.4** (p. 310), the word "open" is essential: the plane without the closed discs
with the centres `(1 / k, 0)` and the radii `1 / (k + 1)²` has finite distances for its induced
length metric, and it is not nonpositively curved. It does not have curvature at most `κ` for any
`κ`, because there are points near the origin that are not joined to the origin by a shortest
path. -/
theorem example_9_1_4_discs :
    (∃ (Y : Type) (_ : MetricSpace Y) (e : Y ≃ planeWithoutDiscs),
      ∀ y y', edist y y' = intrinsicEDist (e y) (e y')) ∧
    ∀ (Y : Type) [MetricSpace Y] (e : Y ≃ planeWithoutDiscs),
      (∀ y y', edist y y' = intrinsicEDist (e y) (e y')) → ∀ κ : ℝ, ¬CurvatureLE κ Y := by
  rw [planeWithoutDiscs_eq]
  exact ⟨exists_metricSpace_removedDiscs, fun Y _ e he κ => not_curvatureLE_removedDiscs e he κ⟩

/-- **Example 9.1.5** (p. 310): the direct product of spaces of curvature at most `k` has curvature
at most `max k 0`. -/
theorem example_9_1_5 (X Y : Type*) [MetricSpace X] [MetricSpace Y] (k : ℝ) [CurvatureLE k X]
    [CurvatureLE k Y] : CurvatureLE (max k 0) (WithLp 2 (X × Y)) := by
  have := curvatureLE_prod_max X Y k k
  rwa [max_self] at this

/-- **After Example 9.1.5** (p. 310): if the direct product of two length spaces has curvature at
most `k < 0`, then one of the factors has at most one point. -/
theorem example_9_1_5_negative {X Y : Type*} [MetricSpace X] [MetricSpace Y] [IsLengthSpace X]
    [IsLengthSpace Y] {k : ℝ} (hk : k < 0) [CurvatureLE k (WithLp 2 (X × Y))] :
    Subsingleton X ∨ Subsingleton Y :=
  have := preconnectedSpace_of_isLengthSpace X
  have := preconnectedSpace_of_isLengthSpace Y
  subsingleton_of_curvatureLE_prod hk

end MetricGeometry
