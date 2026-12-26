module

public import TopComb.LengthStructures.Finsler
public import TopComb.LengthStructures.InducedLength
public import TopComb.LengthStructures.Limits
public import TopComb.LengthStructures.LocalProperties
public import TopComb.LengthStructures.Plane
public import TopComb.LengthStructures.Recovery
public import TopComb.LengthStructures.Speed

/-!
# Length structures: overview

This module imports the theory of length structures and of length spaces with infinite distances.
The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Chapter 2.

Paths are maps `γ : ℝ → X` that are read on an interval `[a, b]`. The length of a path in a metric
space is `eVariationOn γ (Icc a b)`, length spaces are `TauCeti.IsLengthSpace`, and the infimum of
the lengths of the paths between two points is `TauCeti.intrinsicEDist`.

## Length structures

* `LengthStructure X`: a class of admissible paths in a topological space with a length.
  `LengthStructure.IsCompatible` is the condition that relates the length to the topology.
* `LengthStructure.pathEDist`: the associated distance, with values in `[0, ∞]`.
  `LengthStructure.Space` is the set with this distance; it is a length space.
  `LengthStructure.emetricSpace` is the extended metric of a compatible length structure.
* `LengthStructure.len_eq_eVariationOn_toSpace`: a lower semi-continuous length is the length for
  the associated distance.
* `isLengthSpace_iff_exists_lengthStructure`: the length spaces are the spaces whose distance comes
  from a length structure.

## Examples and constructions

* `ofMetric X`: all paths, with the length of the metric.
* `LengthStructure.comap`: the length structure induced by a map.
* `LengthStructure.restrict`, `LengthStructure.penalize`: restriction to a class of paths.
* `LengthStructure.finsler`, `LengthStructure.conformal`: integrals along paths.
* `axisParallel`, `brokenLine`: broken lines in the plane.

## Length of curves

* `eVariationOn_Icc_eq_iSup_partition`, `tendsto_sum_of_mesh_tendsto_zero`: the length as the
  supremum, and as the limit, of the sums along partitions.
* `eVariationOn_comp_of_edist_eq_intrinsicEDist`: a metric and its intrinsic metric define the same
  length.
* `eVariationOn_eq_integral_of_tendsto_speed`, `eVariationOn_eq_lintegral_of_differentiableOn`: the
  length as the integral of the speed.

## Infinite distances

* `finiteComponent x`: the points at finite distance from `x`; this is a metric space.
* `IsStrictlyIntrinsic X`: points at finite distance are joined by shortest paths. For finite
  distances this is `TauCeti.IsGeodesicSpace` (`isStrictlyIntrinsic_iff_isGeodesicSpace`).
* `isLengthSpace_iff_finiteComponent`, `isStrictlyIntrinsic_iff_finiteComponent`: reduction to the
  components.
* `isStrictlyIntrinsic_iff_exists_midpoint`, `isLengthSpace_iff_exists_edist_approx_half`,
  `isLengthSpace_iff_exists_edist_chain`: criteria for complete spaces.
* `isLengthSpace_of_isometry_of_denseRange`, `isLengthSpace_of_compactSpace`: completions and
  uniform limits.
* `lipschitzWith_of_locally`, `exists_intrinsicEDist_eq_edist`: locally Lipschitz maps, and open
  subsets.

## Example

If a path in the plane consists of finitely many pieces, each parallel to a coordinate axis, then
its length is at least the sum of the differences of the coordinates of its ends. Thus such a path
from `(0, 0)` to `(1, 1)` has length at least `2`, and `2` is the distance of the two points for the
length structure `axisParallel`. The Euclidean distance is `√2`.
-/

public section

open Set
open scoped ENNReal

namespace TopComb.LengthStructures

/-- The distance of opposite corners of the unit square for the paths parallel to the axes. -/
theorem pathEDist_axisParallel_zero_one : axisParallel.pathEDist !₂[0, 0] !₂[1, 1] = 2 := by
  rw [pathEDist_axisParallel]
  norm_num

/-- A path between opposite corners of the unit square that consists of finitely many pieces
parallel to the axes has length at least `2`. -/
theorem two_le_eVariationOn {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (h : Piecewise IsAxisParallelPath γ a b)
    (ha : γ a = !₂[0, 0]) (hb : γ b = !₂[1, 1]) : 2 ≤ eVariationOn γ (Icc a b) := by
  have h1 := LengthStructure.pathEDist_le_len (L := axisParallel) ⟨⟨h.le, hγ⟩, h⟩
  rwa [ha, hb, pathEDist_axisParallel_zero_one] at h1

end TopComb.LengthStructures
