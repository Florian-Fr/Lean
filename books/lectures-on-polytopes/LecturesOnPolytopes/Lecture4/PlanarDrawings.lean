module

public import TopComb.Polytopes.StraightLineRealizations

/-!
# Lecture 4: drawings of planar graphs with straight edges

G. M. Ziegler, *Lectures on Polytopes*, Corollary 4.9, p. 114, and Exercise 4.7, p. 120.

A straight drawing (`TopComb.IsStraightDrawing G p`) puts the vertices of the simple graph `G` into
different points `p v`; a vertex lies on the segment of an edge only if it is an end of this edge,
and the segments of two different edges have at most a common end in common. The regions of the
drawing (`TopComb.GraphDrawing.regions`) are the components of the complement of the union of all
vertices and segments. Graphs are finite and planar in the topological sense, with arbitrary arcs.
-/

public section

open Set Convex TopComb TopComb.Polytopes Bornology

namespace LecturesOnPolytopes

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- **Corollary 4.9** (p. 114). Every finite 3-connected planar graph has a drawing in the plane
with straight edges such that every bounded region is the interior of a convex polygon, and the
union of these polygons is a convex polygon `Q`. The complement of `Q` is the only unbounded
region. -/
theorem corollary_4_9 (hG : IsPlanarGraph G) (h3 : G.IsVertexConnected 3) :
    ∃ (p : V → EuclideanSpace ℝ (Fin 2)) (h : IsStraightDrawing G p)
      (Q : Set (EuclideanSpace ℝ (Fin 2))), IsPolytope Q ∧ affineDim Q = 2 ∧
      (∀ R ∈ h.drawing.regions univ, IsBounded R →
        IsPolytope (closure R) ∧ affineDim (closure R) = 2 ∧ R = interior (closure R)) ∧
      ⋃₀ {C | ∃ R ∈ h.drawing.regions univ, IsBounded R ∧ C = closure R} = Q ∧
      ∀ R ∈ h.drawing.regions univ, ¬ IsBounded R ↔ R = Qᶜ :=
  exists_convex_drawing hG h3

/-- **Corollary 4.9 with a given outer region** (p. 114). For every induced cycle that does not
separate the graph, the drawing can be chosen such that the vertices of the cycle are the vertices
of the polygon `Q`. -/
theorem corollary_4_9_outer (hG : IsPlanarGraph G) (h3 : G.IsVertexConnected 3) {S : Set V}
    (hS : IsNonseparatingInducedCycle G S) :
    ∃ (p : V → EuclideanSpace ℝ (Fin 2)) (h : IsStraightDrawing G p)
      (Q : Set (EuclideanSpace ℝ (Fin 2))),
      IsPolytope Q ∧ affineDim Q = 2 ∧ Q.extremePoints ℝ = p '' S ∧
      (∀ R ∈ h.drawing.regions univ, IsBounded R →
        IsPolytope (closure R) ∧ affineDim (closure R) = 2 ∧ R = interior (closure R)) ∧
      ⋃₀ {C | ∃ R ∈ h.drawing.regions univ, IsBounded R ∧ C = closure R} = Q ∧
      ∀ R ∈ h.drawing.regions univ, ¬ IsBounded R ↔ R = Qᶜ :=
  exists_convex_drawing_of_isNonseparatingInducedCycle hG h3 hS

/-- **Straight edges** (Exercise 4.7, p. 120, theorem of Wagner and Fáry): a finite simple graph
is planar if and only if it has a drawing in the plane with straight edges. -/
theorem exercise_4_7 :
    IsPlanarGraph G ↔ ∃ p : V → EuclideanSpace ℝ (Fin 2), IsStraightDrawing G p :=
  isPlanarGraph_iff_exists_isStraightDrawing

end LecturesOnPolytopes
