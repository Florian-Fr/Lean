module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Chapter 15: The distance to a set

J. Matoušek, *Lectures on Discrete Geometry*, Section 15.6, p. 385.
-/

public section

namespace LecturesOnDiscreteGeometry

/-- **The distance to a set** (p. 385). For a subset `A` of a metric space `V` the function that
sends `v` to the distance of `v` from `A` does not expand distances: `|ρ(u, A) - ρ(v, A)| ≤ ρ(u,
v)`. -/
theorem page_385_distance_to_set {V : Type*} [PseudoMetricSpace V] (A : Set V) (u v : V) :
    |Metric.infDist u A - Metric.infDist v A| ≤ dist u v := by
  simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt A).dist_le_mul u v

end LecturesOnDiscreteGeometry
