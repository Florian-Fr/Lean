module

public import TopComb.LengthSpaceLimits.BoundedVertices
public import TopComb.LengthSpaceLimits.ContinuousApproximation
public import TopComb.LengthSpaceLimits.FundamentalGroups
public import TopComb.LengthSpaceLimits.Limits
public import TopComb.LengthSpaceLimits.RiemannianNets
public import TopComb.LengthSpaceLimits.Spheres
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TopComb.MetricGraphs.CayleyExamples

/-!
# Limits of length spaces

The convergence of metric spaces is that of `TopComb.MetricConvergence`: the spaces `X i` converge
to `Y` along a filter `l` if `correspondenceEGHDist (X i) Y` tends to zero along `l`. The spaces
need not be compact for this definition.

## Length spaces

* `isLengthSpace_of_tendsto`: a complete limit of length spaces is a length space.
  `isGeodesicSpace_of_tendsto`: a compact limit is a geodesic space.
* `isClosed_setOf_isLengthSpace`: the length spaces form a closed subset of Mathlib's
  Gromov–Hausdorff space.

## Removed sets

* `tendsto_compl_of_intrinsicEDist_le`: length spaces minus small open sets with their inner metric
  converge, if points of the boundary of the removed sets are joined by short curves outside.
* `tendsto_sphere_ballComplement`, `not_tendsto_circle_ballComplement`: small balls can be removed
  from spheres of dimension at least two, but not from the circle.

## Metric graphs

* `FiniteMetricGraph`: finite connected metric graphs; `exists_tendsto_finiteMetricGraph`: every
  compact length space is a limit of such graphs.
* `exists_isometryEquiv_finiteMetricGraph_of_tendsto`: limits of graphs with at most `N` edges.
* `exists_isometryEquiv_graphSpace_of_tendsto_of_vertices`: limits of graphs with at most `N`
  vertices are graphs with at most `N` vertices and possibly infinitely many edges.

## Continuous approximations and fundamental groups

* `IsEuclideanNeighborhoodRetract.eventually_exists_continuous_isApproxIsometry`: approximations can
  be chosen to be continuous if the limit is a compact Euclidean neighbourhood retract, for example
  a compact manifold.
* `coarseFunctor`: the functor of fundamental groupoids of a map that need not be continuous.
* `eventually_forall_exists_surjective_fundamentalGroup`: the fundamental group of a semilocally
  simply connected compact limit of length spaces is a quotient of those of the spaces.
* `simplyConnectedSpace_of_tendsto`, `not_tendsto_circle_of_simplyConnectedSpace`.

## Nets

* `exists_forall_exists_finset_net`: small nets in compact Riemannian manifolds.

## Example

A sequence of simply connected length spaces does not converge to the circle of length `1`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 7.5 and
  Exercise 7.4.16.
-/

open Filter Metric Topology TauCeti TopComb.MetricConvergence

namespace TopComb.LengthSpaceLimits

/-- The circle of length `1` is a length space, but no limit of simply connected length spaces. -/
example {X : ℕ → Type} [∀ n, MetricSpace (X n)] [∀ n, IsLengthSpace (X n)]
    [∀ n, SimplyConnectedSpace (X n)] : IsLengthSpace (AddCircle (1 : ℝ)) ∧
      ¬Tendsto (fun n ↦ correspondenceEGHDist (X n) (AddCircle (1 : ℝ))) atTop (𝓝 0) :=
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  ⟨MetricGraphs.isLengthSpace_addCircle 1, not_tendsto_circle_of_simplyConnectedSpace
    (AddCircle.homeomorphCircle one_ne_zero) (Frequently.of_forall fun _ ↦ inferInstance)⟩

end TopComb.LengthSpaceLimits
