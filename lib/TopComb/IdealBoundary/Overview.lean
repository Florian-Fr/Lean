module

public import TopComb.IdealBoundary.Action
public import TopComb.IdealBoundary.AsymptoticRays
public import TopComb.IdealBoundary.BusemannFunctions
public import TopComb.IdealBoundary.Compactification
public import TopComb.IdealBoundary.ConeTopology
public import TopComb.IdealBoundary.DiscModel
public import TopComb.IdealBoundary.EuclideanSpaces
public import TopComb.IdealBoundary.FreeGroups
public import TopComb.IdealBoundary.HalfPlaneBoundary
public import TopComb.IdealBoundary.Horofunctions
public import TopComb.IdealBoundary.HyperbolicHorocycles
public import TopComb.IdealBoundary.OrthogonalCurves
public import TopComb.IdealBoundary.StoppedGeodesics
public import TopComb.IdealBoundary.Strip

/-!
# Busemann functions and the ideal boundary

A *ray* in a metric space `X` is an isometric map `γ : ℝ≥0 → X`. Its **Busemann function** is
`busemann γ p = lim (d(p, γ t) - t)`; the sublevel sets are the horoballs and the level sets are the
horospheres of `γ`.

General metric spaces:

* `BusemannFunctions`: existence, estimates, horoballs as unions of balls.
* `Horofunctions`: the **Busemann compactification**, the closure of the functions
  `z ↦ d(x, z) - d(x, y)` in the space of continuous functions with locally uniform convergence.

Spaces with curvature at most `0`:

* `AsymptoticRays`: Busemann functions are convex; the Busemann functions of two rays differ by a
  constant if and only if the rays are asymptotic.
* `StoppedGeodesics`, `ConeTopology`: the space `Bordification X` that consists of a Hadamard space
  `X` and its ideal boundary, and its topology, which does not depend on a base point.
* `Compactification`: for proper `X` this space is compact and homeomorphic to the Busemann
  compactification.
* `Action`: isometries act by homeomorphisms; the Busemann character of a point at infinity.

Examples:

* `EuclideanSpaces`: half-spaces as horoballs, the unit sphere as ideal boundary.
* `HyperbolicHorocycles`, `OrthogonalCurves`, `DiscModel`, `HalfPlaneBoundary`: horocycles in the
  models of the hyperbolic plane, the unit circle and the line with a point at infinity as ideal
  boundary, the closed disc as compactification.
* `FreeGroups`: the infinite reduced words as the Busemann boundary of a free group.
* `Strip`: a space with two classes of rays and an uncountable Busemann boundary.

For a line `γ : ℝ → X` in a space of curvature at least `0` the limit of `d(p, γ t) - t` is computed
in `TopComb.SplittingTheorem.tendsto_dist_line_sub`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Section 5.3.3.
* M. R. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer (1999),
  Chapter II.8.
-/

public section

open TauCeti TauCeti.UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup
open scoped UpperHalfPlane MatrixGroups OnePoint

namespace TopComb.IdealBoundary

/-- The translations `z ↦ z + a` of the half-plane preserve every horocycle at the point `∞`. -/
example (a r : ℝ) (z : ℍ) (hz : z ∈ horosphere (lineRay 1) r) :
    affineMotion a 0 • z ∈ horosphere (lineRay 1) r := by
  rw [mem_horosphere, busemann_affineMotion_smul, mem_horosphere.1 hz, sub_zero]

/-- The horocycle at the real point `0` through `i` is the circle with centre `i / 2` and radius
`1 / 2` (without the point `0`). -/
example : horosphere (lineRay pslS) 0 =
    {z : ℍ | dist (z : ℂ) ((1 / 2 : ℝ) * Complex.I) = 1 / 2} := by
  have h := horosphere_lineRay_real 0 0
  rwa [AddChar.map_zero_eq_one, one_mul, Real.exp_zero, Complex.ofReal_zero, zero_add] at h

end TopComb.IdealBoundary
