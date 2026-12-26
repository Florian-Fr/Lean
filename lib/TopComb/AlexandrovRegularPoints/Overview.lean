module

public import TopComb.AlexandrovRegularPoints.VolumeRegularity

/-!
# Rigidity and regular points of Alexandrov spaces

A point `p` of a metric space is *regular* of dimension `n` if the space of directions at `p` is
isometric to the unit sphere of `ℝⁿ` with the angular metric (`IsRegularPoint`). This folder has the
theorems on regular points of Alexandrov spaces of finite dimension, and the rigidity and stability
of the sphere among the spaces of curvature at least `1` on which they rest.

## Curvature at least one: rigidity

The spaces are Alexandrov spaces of curvature at least `1`, or pairs of points at distance `π`; both
occur as spaces of directions.

* `nonempty_isometryEquiv_of_orthogonal`: a space of dimension smaller than `n` with `n` orthogonal
  pairs of points at distance `π` is the unit sphere of `ℝⁿ`; more generally if the matrix of the
  cosines of the distances is regular (`nonempty_isometryEquiv_angSphere`). Without a condition on
  the dimension the space contains the sphere (`exists_isometry_angSphere`).
* `nonempty_isometryEquiv_of_metricRadius_eq_pi`: a space of dimension `n` and radius `π` is the
  unit sphere of `ℝⁿ⁺¹`.

## Curvature at least one: stability

The Gromov-Hausdorff distance to the sphere is small for almost orthogonal pairs
(`exists_forall_correspondenceEGHDist_angSphere_lt`), for a radius near `π`
(`exists_forall_correspondenceEGHDist_lt_of_exists_dist`), and for a volume near that of the sphere
(`exists_forall_correspondenceEGHDist_lt_of_measure`). A space of diameter near `π` is near a
suspension (`exists_forall_correspondenceEGHDist_kCone_lt`).

## Regular points

* `IsAlexandrov.isRegularPoint_iff_exists_orthogonal`, and
  `IsAlexandrov.isRegularPoint_iff_forall_isStrained`: a point is regular if and only if it is
  `(n, ε)`-strained for all `ε > 0`.
* `IsAlexandrov.dense_isRegularPoint`, `IsAlexandrov.isGδ_isRegularPoint`: the regular points are
  dense and the intersection of countably many open dense sets.
* `IsAlexandrov.isRegularPoint_tfae`: regular points are characterized by neighbourhoods at small
  Lipschitz distances from open subsets of `ℝⁿ`, and by the limit of the rescaled spaces.

## Almost regular points

* `exists_forall_isStrained_lipschitzEDist_lt`, `exists_forall_lipschitzEDist_lt`: points with good
  strainers, or with a space of directions near the sphere, have neighbourhoods at a small Lipschitz
  distance from open subsets of `ℝⁿ`.
* `exists_forall_euclidean_neighbourhood_of_measure_ball`: if the volume of a ball about `p` is
  almost maximal, then `p` has a neighbourhood homeomorphic to `ℝⁿ`.

The example at the end: an Alexandrov space of finite dimension has a point at which the rescaled
spaces converge to a Euclidean space.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercise 10.4.5,
  Theorems 10.8.4 and 10.8.5, and Subsection 10.9.2.
* Yu. Burago, M. Gromov, G. Perelman, *A. D. Alexandrov spaces with curvature bounded below*,
  1992.
-/

open Set TopComb.AlexandrovSpaces TopComb.AlexandrovDirections TopComb.PointedConvergence

namespace TopComb.AlexandrovRegularPoints

example {X : Type*} [MetricSpace X] [Nonempty X] {κ : ℝ} [H : IsAlexandrov κ X]
    (hX : dimH (univ : Set X) ≠ ⊤) :
    ∃ (n : ℕ) (p : X), IsTangentCone p (0 : EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨n, hn⟩ := (H.exists_dimH_eq X κ).resolve_left hX
  obtain ⟨p, hp⟩ := (H.dense_isRegularPoint κ hn).nonempty
  exact ⟨n, p, (H.isRegularPoint_iff_isTangentCone κ hX).1 hp⟩

end TopComb.AlexandrovRegularPoints
