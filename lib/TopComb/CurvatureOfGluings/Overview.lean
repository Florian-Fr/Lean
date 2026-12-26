module

public import TopComb.CurvatureOfGluings.AngleSums
public import TopComb.CurvatureOfGluings.BranchedExamples
public import TopComb.CurvatureOfGluings.LocalGluing
public import TopComb.CurvatureOfGluings.TreesAndGraphs

/-!
# Curvature bounds for glued spaces

Curvature bounds in the sense of Alexandrov for bouquets, for families of spaces glued along a
common subset, for graphs, and for polyhedral spaces, in particular of dimension two.

## Families of spaces glued along a common subset

* `isCATSpace_metricQuotient_commonRel`: any number of CAT(κ) spaces, glued along isometric copies
  of a complete space that are convex below `π / √κ`, form a CAT(κ) space.
* `curvatureLE_glueSpace`, `curvatureLE_glueSpace_of_isMetricallyConvex`: **Reshetnyak's gluing
  theorem with local bounds**. Two length spaces of curvature at most `κ`, glued along a complete
  locally convex set, or two complete spaces glued along convex sets, form a space of curvature at
  most `κ`. `curvatureLE_metricQuotient_commonRel` is the statement for families.
* `MetricBouquet a`: the spaces `X i` glued at the points `a i`. `isCATSpace_metricBouquet`: a
  bouquet of CAT(κ) spaces is a CAT(κ) space. `curvatureLE_metricBouquet`: for spaces of curvature
  at most `κ` a common radius of the comparison balls suffices; it cannot be omitted, by
  `not_curvatureLE_metricBouquet_addCircle`.
* `not_curvatureGE_metricBouquet`: branching bouquets do not have curvature bounded below.
* `exists_equiv_iUnion`: a finite union of closed sets with one common point, with its induced
  length metric, is a bouquet.

## Trees, graphs and the double cone

* `isCATSpace_of_isRealTree`, `curvatureLE_metricGraph`: trees are CAT(κ) spaces for every `κ`, and
  connected metric graphs have curvature at most `κ` for every `κ`.
* `not_curvatureLE_doubleCone`, `not_curvatureGE_doubleCone`: the cone `x² + y² = z²`.

## Polyhedral spaces

* `HasConeLinks`: every point has a ball that is a ball in the cone over its link.
  `HasConeLinks.curvatureLE_iff`, `HasConeLinks.curvatureGE_iff`: the space has curvature at most
  (at least) `κ` if and only if all cones over links have this property in the large.
* `curvatureLE_zero_iff_isVertex`, `curvatureGE_zero_iff_isVertex`: for Euclidean polyhedra of any
  dimension the condition at the vertices suffices.
* `isCATSpace_iff_forall_not_isometry_addCircle`: a compact space of curvature at most `κ`, in which
  points at distance less than `π / √κ` are joined by shortest paths, is a CAT(κ) space if and only
  if it contains no isometric copy of a circle of length less than `2π / √κ`.
* `curvatureLE_iff_forall_not_isometry_addCircle`: the link condition in dimension two, for
  polyhedral spaces of any curvature `κ`.

## Polyhedral surfaces

* `curvatureLE_zero_iff_isVertex_addCircle`: nonpositive curvature, by circles in links.
* `curvatureGE_zero_iff_circle_or_segment`: nonnegative curvature, if and only if the links are
  circles of length at most `2π` or segments of length at most `π`.
* `isManifoldWithBoundaryOfDim_iff_circle_or_segment`: a two-dimensional polyhedral space is a
  manifold with boundary if and only if the links are circles or segments.
* `angleSum`, `curvatureGE_zero_iff_angleSum`: nonnegative curvature, if and only if the space is a
  manifold with boundary with sums of angles at most `2π`, and at most `π` on the boundary.

The example at the end is a fan of segments.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 4.2.
* M. R. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999.
-/

open Set TopComb.LengthSpaces

namespace TopComb.CurvatureOfGluings

example (κ : ℝ) : IsCATSpace κ (MetricBouquet fun _ : ℕ => (⟨0, by simp⟩ : Icc (0 : ℝ) 1)) := by
  have (_ : ℕ) : IsCATSpace κ (Icc (0 : ℝ) 1) := isCATSpace_Icc κ 0 1
  infer_instance

end TopComb.CurvatureOfGluings
