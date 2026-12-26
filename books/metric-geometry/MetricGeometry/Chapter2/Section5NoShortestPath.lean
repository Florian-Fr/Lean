module

public import TopComb.MetricGraphs.Overview

/-!
# Chapter 2, Section 5: complete length spaces without shortest paths

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Exercise 2.5.24, p. 51.

The example is the metric graph with two vertices that are joined by one edge of length
`1 + 1 / (n + 1)` for each `n ∈ ℕ`. The distance of the vertices is `1`, and every curve between
them is longer.
-/

@[expose] public section

open Set TauCeti TopComb TopComb.LengthStructures TopComb.MetricGraphs
open scoped NNReal ENNReal

namespace MetricGeometry

/-- **Exercise 2.5.24** (p. 51): a complete length space with finite distances and two points in it
that are not joined by a shortest path. -/
theorem exercise_2_5_24 : ∃ (X : Type) (_ : MetricSpace X), CompleteSpace X ∧ IsLengthSpace X ∧
    ∃ x y : X, ¬ ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
      eVariationOn γ (Icc 0 1) = edist x y := by
  obtain ⟨X, _, h1, h2, x, y, h3⟩ := exists_not_exists_shortest_path
  exact ⟨X, _, h1, h2, x, y, fun ⟨γ, hc, h0, h1, hl⟩ => h3 ⟨γ, ⟨hc, h0, h1⟩, hl⟩⟩

/-- **Exercise 2.5.24** (p. 51), the example: if the infimum `a > 0` of the lengths `ℓ i` is not
attained, then in the metric graph with two vertices and with an edge of length `ℓ i` between them
for each `i`, the vertices have distance `a` and are not joined by a curve of length `a`. -/
theorem exercise_2_5_24_graph {ι : Type*} {ℓ : ι → ℝ≥0} {a : ℝ≥0} (ha : 0 < a)
    (h : ⨅ i, (ℓ i : ℝ≥0∞) = a) (hℓ : ∀ i, a < ℓ i) :
    edist (MetricGraph.vertex (parallelGraph ι) ℓ false) (.vertex _ ℓ true) = a ∧
      ¬ ∃ γ : ℝ → MetricGraph (parallelGraph ι) ℓ, ContinuousOn γ (Icc 0 1) ∧
        γ 0 = .vertex _ ℓ false ∧ γ 1 = .vertex _ ℓ true ∧ eVariationOn γ (Icc 0 1) = a := by
  have hd : edist (MetricGraph.vertex (parallelGraph ι) ℓ false) (.vertex _ ℓ true) = a := by
    rw [MetricGraph.edist_vertex_vertex, vertexEDist_parallelGraph, h]
  exact ⟨hd, fun ⟨γ, hc, h0, h1, hl⟩ =>
    not_exists_shortest_path_parallelGraph ha h hℓ ⟨γ, ⟨hc, h0, h1⟩, hl.trans hd.symm⟩⟩

end MetricGeometry
