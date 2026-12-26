module

public import TopComb.GromovHyperbolic.HyperbolicGroups
public import TopComb.GromovHyperbolic.LambdaTrees
public import TopComb.GromovHyperbolic.MorseLemma
public import TopComb.GromovHyperbolic.NegativeCurvature
public import TopComb.GromovHyperbolic.Projections
public import TopComb.GromovHyperbolic.SubconesAtInfinity
public import TopComb.GromovHyperbolic.TreeApproximation

/-!
# Gromov hyperbolic spaces: overview

This module imports the theory of Gromov hyperbolic spaces and hyperbolic groups. The source is
D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Section 8.4.

## Definitions of hyperbolicity

* The Gromov product `(x | y)_p = (dist p x + dist p y - dist x y) / 2` is Mathlib's
  `Metric.gromovProduct p x y`. The condition on four points
  `(x | z)_p ≥ min ((x | y)_p) ((y | z)_p) - δ` is `Metric.IsGromovHyperbolicWith δ X`, and
  `Metric.IsGromovHyperbolic X` says that it holds for some `δ`. The condition for one base point
  with `δ` gives the condition with `2 δ`: `Metric.IsGromovHyperbolicWith.of_basepoint`.
* `HasThinTriangles δ X`: every side of a triangle lies in the closed `δ`-neighbourhood of the union
  of the two others. The sides are segments in the sense of `IsSegment S a b`.
* `HasThinTriangles.isGromovHyperbolicWith`, `Metric.IsGromovHyperbolicWith.hasThinTriangles`: in
  geodesic spaces the conditions are equivalent, with the factor `3` in both directions.

## Main theorems

* `isGromovHyperbolic_iff_of_isLengthSpace`: invariance under quasi-isometries of length spaces;
  `AbsGraph.not_isGromovHyperbolic`: this does not hold for all metric spaces.
* `Metric.IsGromovHyperbolicWith.exists_mem_segment_dist_le`,
  `Metric.IsGromovHyperbolicWith.exists_mem_curve_dist_le`: the Morse lemma for
  `C`-quasi-geodesics (`IsQuasiGeodesicOn C γ s`), with explicit constants.
* `Metric.IsGromovHyperbolicWith.dist_le_of_curve`: curves outside a ball are exponentially long;
  `HasThinTriangles.dist_add_dist_sub_le_of_infDist_eq`: projections to a segment.
* `Metric.IsGromovHyperbolicWith.exists_isTreeDist`: a set of `n` points is close to the set of
  leaves of a tree, with the error `2 k δ` for `n - 2 ≤ 2 ^ k`.
* `isRealTree_iff_preconnectedSpace`, `isRealTree_iff_isTopologicalTree`: the connected
  `0`-hyperbolic spaces are the real trees; `exists_isometry_isRealTree`: every `0`-hyperbolic space
  is a subspace of a real tree; `isTree_lambdaMetric_iff`: comparison with the `Λ`-trees for
  `Λ = ℝ`.
* `IsSubconeAtInfinity.isRealTree`, `isRealTree_of_isAsymptoticCone`: the connected subcones at
  infinity, and the asymptotic cones, of hyperbolic spaces are real trees.

## Examples

* `hasThinTriangles_of_isCATSpace`: CAT(κ) spaces with `κ < 0`;
  `isGromovHyperbolicWith_upperHalfPlane`: the hyperbolic plane, with `δ = log 2`.
* `isGromovHyperbolic_normedSpace_iff`: a normed space is hyperbolic if and only if its dimension is
  at most one.
* `IsTreeDist.isGromovHyperbolicWith_zero`: the vertices of a tree with edge lengths.
* `IsHyperbolicGroup G`: hyperbolic groups. `isHyperbolicGroup_iff_forall`: independence of the
  generating set; `isHyperbolicGroup_of_orbit`: groups that act on hyperbolic spaces;
  `isHyperbolicGroup_freeGroup`, `isHyperbolicGroup_prod_iff`, `isHyperbolicGroup_int_pi_iff`,
  `isHyperbolicGroup_presentedGroup_prod`: examples.
-/
