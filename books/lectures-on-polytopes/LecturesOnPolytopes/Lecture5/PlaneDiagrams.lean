module

public import TopComb.Polytopes.PlaneDiagramTypes

/-!
# Lecture 5: diagrams of dimension two

G. M. Ziegler, *Lectures on Polytopes*, Theorem 5.8, pp. 138–139.

A 2-diagram is a complex with `TopComb.GeometricPolyhedralComplex.IsDiagram Γ 2`: a finite complex
of polytopes whose union is a convex polygon, such that every cell meets the boundary of the polygon
in a face of the polygon (Definition 5.7). The last condition concerns the outer region; for example
the square with one of its diagonals does not satisfy it. The polygon may lie in a space of any
finite dimension. The graph of the diagram has the vertices and the edges of the complex.
-/

public section

open Set Convex TopComb TopComb.Polytopes GeometricPolyhedralComplex

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Γ : GeometricPolyhedralComplex E}

/-- **The graph of a 2-diagram** (p. 139) is finite, planar and 3-connected. -/
theorem page_139_graph (h : Γ.IsDiagram 2) :
    Finite Γ.vertices ∧ IsPlanarGraph Γ.graph ∧ Γ.graph.IsVertexConnected 3 :=
  ⟨h.finite_vertices, isPlanarGraph_graph h.isPolytope.convex h.affineDim_eq.le,
    h.isVertexConnected_graph⟩

/-- **The polytope of a 2-diagram** (p. 139). Let `P` be a 3-polytope and let its graph be
isomorphic to the graph of the 2-diagram `Γ`. Then the isomorphism extends to an isomorphism of
the face lattices; the boundary of the polygon corresponds to a facet of `P`. -/
theorem page_139_lattice {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {P : Set E'} (h : Γ.IsDiagram 2) (hP : IsPolytope P)
    (hd : affineDim P = 3) (σ : Γ.graph ≃g Polytopes.graph P) :
    ∃ φ : DiagramLattice Γ ≃o FaceLattice P,
      ∀ (x : DiagramLattice Γ) (v : Γ.vertices), (σ v : E') ∈ (φ x).1 ↔ v ∈ x.vertexSet :=
  h.exists_latticeIso_of_graph_iso hP hd σ

/-- **Theorem 5.8** (p. 138). Every 2-diagram is combinatorially equivalent to a Schlegel
diagram. -/
theorem theorem_5_8 (h : Γ.IsDiagram 2) : Γ.IsCombinatoriallySchlegel :=
  h.isCombinatoriallySchlegel

end LecturesOnPolytopes
