module

public import TopComb.SphereGraphs.ConsecutiveColors

/-!
# Section 7: planar graphs

A. Björner, *Topological methods*, Section 7, p. 1838.

The graphs are finite and have at least one vertex. A planar embedding of a simple graph is a
drawing in the plane `ℂ` whose edges are arbitrary continuous arcs (`TopComb.GraphDrawing`). The
cyclic order around a vertex `v` is that of the points at which the edges leave a small disc with
centre `v` for the last time (`TopComb.GraphDrawing.IsExitPoint`).
-/

public section

open TopComb Set Topology

namespace TopologicalMethods

variable {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}

/-- **Lemma 7.3 (i)** (p. 1838). In a planarly embedded simple graph some vertex has degree at most
five. -/
theorem lemma_7_3_i (D : GraphDrawing (Subtype.val : G.edgeSet → Sym2 V) ℂ) :
    ∃ v, (G.neighborSet v).ncard ≤ 5 :=
  IsPlanarGraph.exists_neighborSet_le_five
    ⟨D.map euclideanPlaneHomeomorph.symm euclideanPlaneHomeomorph.symm.injective⟩

/-- **Lemma 7.3 (ii)** (p. 1838). If the edges of a planarly embedded simple graph have two colours,
then there is a vertex `v` around which the edges of each colour are consecutive in the cyclic order
induced by the embedding: for all sufficiently small `r > 0` and for each colour `b`, a connected
subset of the circle of radius `r` about `v` contains the exit points of the edges at `v` with the
colour `b`, and no exit point of the other edges at `v`. -/
theorem lemma_7_3_ii (D : GraphDrawing (Subtype.val : G.edgeSet → Sym2 V) ℂ)
    (c : G.edgeSet → Bool) :
    ∃ v, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∃ A ⊆ Metric.sphere (D.point v) r, IsPreconnected A ∧
      ∀ e y, D.IsExitPoint e v r y → (y ∈ A ↔ c e = b) :=
  D.exists_consecutive c

end TopologicalMethods
