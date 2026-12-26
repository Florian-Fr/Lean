module

public import TopComb.PointedConvergence.Balls
public import TopComb.PointedConvergence.ConvexSets
public import TopComb.PointedConvergence.Examples
public import TopComb.PointedConvergence.Grid
public import TopComb.PointedConvergence.Growth
public import TopComb.PointedConvergence.Lattices
public import TopComb.PointedConvergence.Precompactness
public import TopComb.PointedConvergence.RiemannianManifolds

/-!
# Pointed convergence, tangent cones and asymptotic cones: overview

This module imports the theory of the Gromov–Hausdorff convergence of pointed metric spaces. The
source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Sections 8.1
and 8.2.

A pointed space is given by a point `p : X`, and a family of pointed spaces by `p : ∀ i, X i`, where
`X : ι → Type*` is a family of (pseudo)metric spaces. Convergence is defined along a filter `l` on
`ι`, for example `atTop` on `ℕ`, or `atTop` and `𝓝[>] 0` on `ℝ`.

## The notion

* `IsPointedApprox r ε p q f`: the map `f` sends `p` to `q`, changes the distances in the closed
  ball of radius `r` about `p` by at most `ε`, and every point of the ball of radius `r - ε` about
  `q` is `ε`-close to the image of a point of the ball.
* `TendstoPointed p l q`: for all `r` and `ε > 0` there is such a map `X i → Y` eventually along
  `l`. Equivalent forms: `tendstoPointed_iff_ball` (maps on open balls), `tendstoPointed_iff_nat`
  (one parameter), `tendstoPointed_iff_exists_symm` (maps `Y → X i`), `tendstoPointed_iff_seq`
  (sequences of parameters), `tendstoPointed_iff_closedBall` (limits that are length spaces).
* `PointedIsometric p q`: there is an isometry of `X` onto `Y` that sends `p` to `q`.

## Main theorems

* `TendstoPointed.tendsto_ball`: if the limit is a length space, the balls converge for the
  Gromov–Hausdorff distance.
* `TendstoPointed.tendsto_correspondenceEGHDist`, `exists_tendstoPointed`: the relation to the
  Gromov–Hausdorff convergence of compact spaces.
* `TendstoPointed.pointedIsometric`: the limit is unique, if one limit is proper and the other
  complete.
* `TendstoPointed.properSpace`, `TendstoPointed.isLengthSpace`: complete limits of proper spaces and
  of length spaces.
* `UniformNets.exists_subseq_tendstoPointed`: Gromov's precompactness theorem.

## Cones

* `IsScaleInvariant o`, `IsTangentCone p o`, `IsAsymptoticCone p o`: the scaled spaces
  `ScaledSpace c X` are isometric to `X` for all `c > 0`, converge for `c → ∞`, or converge for
  `c → 0`.
* `IsTangentCone.of_almost_isometry`, `isTangentCone_subtype_iff`: the tangent cone is local.
* `IsAsymptoticCone.of_sublinear`, `isAsymptoticCone_iff_base`,
  `isAsymptoticCone_iff_of_correspondenceEGHDist_ne_top`: the asymptotic cone does not depend on the
  base point, and is the same for spaces at finite Gromov–Hausdorff distance.

## Examples

* `isTangentCone_convex`, `isAsymptoticCone_convex`: convex sets.
* `isTangentCone_tangentSpace`: Riemannian manifolds.
* `isAsymptoticCone_of_orbit`, `isAsymptoticCone_periodicMetric`, `isAsymptoticCone_wordMetric`:
  lattices and periodic metrics.
* `isAsymptoticCone_gridSpace`: the grid in the plane.
* `IsAsymptoticCone.exists_ballHasNet`, `not_isAsymptoticCone_hyperbolicSpace`: hyperbolic spaces
  have no asymptotic cone.
* `not_tendsto_closedBall_example`, `FivePointSpace`, `tendstoPointed_two_points_apart`: examples of
  finite spaces.
-/
