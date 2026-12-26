module

public import TopComb.AlexandrovCones.Suspensions
import TopComb.MetricCones.Overview

/-!
# Cones and suspensions with curvature bounded below

The `κ`-cone over a metric space is `KCone κ X` (`TopComb.MetricCones`): the Euclidean cone for
`κ = 0`, the spherical suspension for `κ = 1`. Alexandrov spaces of curvature at least `κ` are the
spaces with `IsAlexandrov κ X` (`TopComb.AlexandrovSpaces`).

## Main results

* `isAlexandrov_kCone_iff`: for a nonempty space with distances at most `π`, the `κ`-cone is an
  Alexandrov space of curvature at least `κ` **if and only if the base is an Alexandrov space of
  curvature at least `1` or consists of two points at distance `π`** (D. Burago, Y. Burago, S.
  Ivanov, *A Course in Metric Geometry*, 2001, Theorem 10.2.3). The two directions are
  `isAlexandrov_kCone` and `isAlexandrov_or_isAntipodalPair`.
* `isAlexandrov_and_exists_dist_eq_pi_iff`: **the Alexandrov spaces of curvature at least `1` with
  two points at the maximal distance `π` are the suspensions over such spaces** (Exercise 10.4.3 of
  the same book). `exists_kCone_equator_equiv` gives the isometry; the base is the set `equator p q`
  of points at distance `π / 2` from both points. `exists_kCone_equiv_of_dist_eq` is the statement
  for curvature at least `κ > 0`.
* `isAlexandrov_equator`, `isAntipodalPair_of_circle_equiv`: the case of two points occurs exactly
  for the circle of length `2π`.

## Tools

* `exists_comparison_configuration`, `quadruple_of_configuration`: the quadruple condition is
  equivalent to the existence of a configuration of four points in the model plane, with the same
  distances from the first point and with other distances at least as large.
* `kCone_quadruple`: the quadruple condition for cones, for base spaces without shortest paths.
* `sin_mul_cos_dist_eq`: equality in the triangle comparison along the shortest paths between two
  points at distance `π`.
* `equatorEquiv`: the base of a suspension is the equator of its poles.

The comparison for triangles in cones over arbitrary length spaces, also for upper bounds and in
the local form, is in `TopComb.ConeCurvature`.

The example is a segment: its cones are plane sectors and spherical lunes
(`isAlexandrov_kCone_Icc`).
-/

public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.AlexandrovSpaces
open TopComb.Discontinuity

namespace TopComb.AlexandrovCones

/-- The cone over a segment `[0, L]` with `0 ≤ L ≤ π` is an Alexandrov space of curvature at least
`κ`. For `κ = 0` this is a sector in the plane, for `κ = 1` a spherical lune. -/
theorem isAlexandrov_kCone_Icc (κ : ℝ) {L : ℝ} (h0 : 0 ≤ L) (hL : L ≤ π) :
    IsAlexandrov κ (KCone κ (Icc 0 L)) := by
  have : Nonempty (Icc 0 L) := ⟨⟨0, le_rfl, h0⟩⟩
  have := KCone.isGeodesicSpace_interval κ h0
  exact { (KCone.isCATSpace_and_isCBBSpace_interval κ h0 (by linarith)).2 with
    completeSpace := inferInstance
    isGeodesicSpace := inferInstance
    sqrt_mul_dist_le := KCone.sqrt_mul_dist_le }

/-- A segment of length at most `π` is an Alexandrov space of curvature at least `1`, because its
cone is a sector of the plane. -/
example {L : ℝ} (h0 : 0 < L) (hL : L < π) : IsAlexandrov 1 (Icc 0 L) := by
  have := isAlexandrov_kCone_Icc 0 h0.le hL.le
  have hd (x y : Icc 0 L) : dist x y < π := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
  refine (isAlexandrov_or_isAntipodalPair 0 fun x y => (hd x y).le).resolve_right ?_
  rintro ⟨x, y, hxy, -⟩
  exact (hd x y).ne hxy

end TopComb.AlexandrovCones
