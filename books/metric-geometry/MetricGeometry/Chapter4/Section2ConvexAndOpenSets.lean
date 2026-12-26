module

public import TopComb.ModelSpaces.Overview

/-!
# Chapter 4, Section 2: Euclidean spaces, convex sets, open sets

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, p. 109: 4.2.1–4.2.3.

The curvature bound is an arbitrary real number `κ`; the book has `κ = 0`. The **induced length
metric** of a subset `A` is `TopComb.LengthStructures.intrinsicEDist` on the type `A`. A space
`A` with this metric is given by a metric space `Y` and a bijection `e : Y ≃ A` with
`edist y y' = intrinsicEDist (e y) (e y')`.
-/

@[expose] public section

open Set TauCeti TopComb.LengthSpaces TopComb.LengthStructures TopComb.MetricCones
  TopComb.ModelSpaces
open scoped Topology

namespace MetricGeometry

universe u

/-- **Example 4.2.1** (p. 109): Euclidean spaces are nonpositively and nonnegatively curved. This
holds in the large and for all real inner product spaces. -/
theorem example_4_2_1 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (CurvatureLE 0 E ∧ CurvatureGE 0 E) ∧ IsCATSpace 0 E ∧ IsCBBSpace 0 E :=
  ⟨⟨inferInstance, inferInstance⟩, inferInstance, inferInstance⟩

/-- **Example 4.2.2** (p. 109): a convex set in a space of curvature at most `κ` (at least `κ`) is a
space of the same kind. The set is convex if its points are joined by shortest paths in the set. -/
theorem example_4_2_2 {X : Type*} [MetricSpace X] {A : Set X}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ∃ γ : ℝ → X, IsGeodesicSegment γ x y ∧ MapsTo γ (Icc 0 1) A) (κ : ℝ) :
    (CurvatureLE κ X → CurvatureLE κ A) ∧ (CurvatureGE κ X → CurvatureGE κ A) :=
  have h := isMetricallyConvex_iff_isGeodesicSegment.2 hA
  ⟨fun _ => curvatureLE_of_isMetricallyConvex h, fun _ => curvatureGE_of_isMetricallyConvex h⟩

/-- **Example 4.2.3** (p. 109): an open set `A` in a length space of curvature at most `κ` (at least
`κ`) with its induced length metric is a space of the same kind. -/
theorem example_4_2_3 {X Y : Type*} [MetricSpace X] [IsLengthSpace X] [MetricSpace Y] {A : Set X}
    (hA : IsOpen A) (e : Y ≃ A) (he : ∀ y y', edist y y' = intrinsicEDist (e y) (e y')) (κ : ℝ) :
    (CurvatureLE κ X → CurvatureLE κ Y) ∧ (CurvatureGE κ X → CurvatureGE κ Y) :=
  ⟨fun _ => curvatureLE_of_isOpen hA he, fun _ => curvatureGE_of_isOpen hA he⟩

/-- **Example 4.2.3** (p. 109), the length metric: on a connected open subset of a length space the
induced length metric is finite and gives a length space, and it agrees with the given metric near
every point. -/
theorem example_4_2_3_metric {X : Type u} [MetricSpace X] [IsLengthSpace X] {A : Set X}
    (hA : IsOpen A) (hc : IsPreconnected A) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (e : Y ≃ A), IsLengthSpace Y ∧
      (∀ y y', edist y y' = intrinsicEDist (e y) (e y')) ∧
      ∀ y, ∃ U ∈ 𝓝 y, ∀ y₁ ∈ U, ∀ y₂ ∈ U, dist y₁ y₂ = dist (e y₁ : X) (e y₂) := by
  obtain ⟨Y, i, e, hY, he⟩ := exists_metricSpace_of_isOpen hA hc
  refine ⟨Y, i, e, hY, he, fun y => ?_⟩
  obtain ⟨U, hU, -, h⟩ := isLocalIsometryAt_coe he (hA.mem_nhds (e y).2)
  refine ⟨U, hU, fun y₁ h₁ y₂ h₂ => ?_⟩
  rw [dist_edist, dist_edist, h y₁ h₁ y₂ h₂]

end MetricGeometry
