module

public import TopComb.MetricVolume.AffineCube
public import TopComb.MetricVolume.CubeLargeVolume
public import TopComb.MetricVolume.DegreeModTwo
public import TopComb.MetricVolume.SmoothMaps
public import TopComb.MetricVolume.VolumeFunctional

/-!
# Riemannian volume and the Besikovitch inequality: overview

This module imports the theory of the `n`-dimensional volume of metric spaces and Riemannian
manifolds, with the Besikovitch inequality for cubes as main application. The source is D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Sections 5.5 and 5.6.

The `n`-dimensional volume of a metric space is Mathlib's Euclidean Hausdorff measure `μHE[n]`,
normalized so that it is Lebesgue measure on `ℝⁿ`. The volume of a Riemannian manifold is
`TauCeti.riemannianVolume I M`, with density `√det g` in a chart. Riemannian metrics are only
assumed to be continuous, and manifolds may have boundary and corners, unless stated otherwise.

## Riemannian volume

* `riemannianVolume_eq_euclideanHausdorffMeasure`: the Riemannian volume of an `n`-dimensional
  manifold is the measure `μHE[n]` of the Riemannian distance.
* `IsVolumeFunctional.eq_volume`: the volume is the only local volume functional on smooth
  Riemannian manifolds that is monotone in the metric and is Lebesgue measure on `ℝⁿ`.
* `exists_edist_adaptedChart_le`, `exists_riemannianEDist_le_edist_adaptedChart`: charts with
  Lipschitz constants close to one.
* `exists_affineCube`: approximation of the unit ball of a norm by an affine cube.

## Jacobians and the area formula

* `jacobian I J f x`: the factor by which the derivative of `f` at `x` multiplies volumes.
* `ae_mdifferentiableAt_of_locallyLipschitz`: Rademacher's theorem for maps between manifolds.
* `lintegral_jacobian_eq_lintegral_encard`: the area formula for locally Lipschitz maps.
* `riemannianVolume_image_eq_lintegral_jacobian`: the change of variables formula for injective
  continuously differentiable maps.
* `jacobian_le_prod`, `volume_image_le_prod_mul`: maps to `ℝⁿ` with Lipschitz coordinate functions.

## The Besikovitch inequality

* `exists_eq_of_le_on_faces`: the theorem of Poincaré and Miranda.
* `prod_iInf_riemannianEDist_faces_le_riemannianVolume`: the volume of a Riemannian metric on the
  cube `[0, 1]ⁿ` is at least the product of the distances of the opposite faces.
* `prod_le_riemannianVolume_range`, `prod_le_hausdorffMeasure_range`: the inequality for continuous
  images of the cube in Riemannian manifolds and in metric spaces.
* `exists_cubeMetric_lt_riemannianVolume`: there is no upper bound of the volume in terms of these
  distances.

## The degree modulo 2

* `degreeModTwo I J f`: the number of points modulo 2 of the fibre over a regular value, for a
  smooth map between compact manifolds of the same dimension, possibly with boundary and corners.
* `degreeModTwo_eq_of_isRegularValue`: it does not depend on the regular value.
* `degreeModTwo_eq_of_homotopy`: homotopy invariance.
* `surjective_of_degreeModTwo_ne_zero`: maps of nonzero degree are surjective.

## Example

A Riemannian metric on the cube for which opposite faces have distance at least one has volume at
least one. The identity of a compact connected manifold has degree one modulo 2; so a continuous
self-map that is joined to the identity by a homotopy that keeps the boundary in the boundary is
surjective.
-/

public section

open Bundle Function Manifold MeasureTheory Set TauCeti
open scoped ENNReal Manifold ContDiff

namespace TopComb.MetricVolume

open scoped unitInterval in
/-- A Riemannian metric on the cube for which the points of opposite faces have distance at least
one has volume at least one. -/
theorem one_le_riemannianVolume_cube {n : ℕ}
    [RiemannianBundle (fun x : Fin n → I ↦ TangentSpace (cubeModel n) x)]
    [IsContinuousRiemannianBundle (Fin n → EuclideanSpace ℝ (Fin 1))
      (fun x : Fin n → I ↦ TangentSpace (cubeModel n) x)]
    (h : ∀ i (x y : Fin n → I), x i = 0 → y i = 1 → 1 ≤ riemannianEDist (cubeModel n) x y) :
    1 ≤ riemannianVolume (cubeModel n) (Fin n → I) univ := by
  simpa using prod_le_riemannianVolume_cube (r := fun _ ↦ 1) h

section Identity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [CompactSpace M]
  [T2Space M] [ConnectedSpace M]

/-- The identity of a compact connected manifold has degree one modulo 2. -/
theorem degreeModTwo_id : degreeModTwo J J (id : M → M) = 1 := by
  obtain ⟨y, hy, hyr, -⟩ := (DegreeModTwo.dense_isRegularValue_inter (I := J) (J := J) rfl
    (contMDiff_id (M := M)) contMDiff_id).nonempty
  rw [degreeModTwo_eq_of_isRegularValue rfl contMDiff_id (fun _ h ↦ h) hy hyr]
  simp

/-- A continuous self-map of a compact connected manifold is surjective if it is joined to the
identity by a homotopy that keeps the boundary in the boundary. -/
theorem surjective_of_homotopy_id {f : C(M, M)} (h : f.Homotopy (.id M))
    (hb : ∀ t, ∀ x ∈ J.boundary M, h (t, x) ∈ J.boundary M) : Surjective f :=
  surjective_of_degreeModTwo_ne_zero rfl contMDiff_id h hb
    (degreeModTwo_id (J := J) (M := M) ▸ one_ne_zero)

end Identity

end TopComb.MetricVolume
