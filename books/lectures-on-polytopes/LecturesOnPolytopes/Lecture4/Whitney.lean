module

public import TopComb.Polytopes.GraphsDetermineTypes

/-!
# Lecture 4: the graph of a 3-polytope determines its combinatorial type

G. M. Ziegler, *Lectures on Polytopes*, Section 4.1, p. 105, and Corollary 4.8, p. 113.

`P` is a polytope of dimension three in a space of any finite dimension. A set `S` of vertices of a
graph is a nonseparating induced cycle (`TopComb.IsNonseparatingInducedCycle`) if the subgraph
induced by `S` is a cycle with at least three vertices, and the graph without the vertices in `S` is
connected or empty. The book derives the statement for polytopes from the uniqueness of the
embedding of a 3-connected planar graph; here it is proved for polytopes directly.
-/

public section

open Set Convex TopComb TopComb.Polytopes

namespace LecturesOnPolytopes

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {P : Set E} {Q : Set E'}

/-- **Whitney's theorem, facets** (p. 105). A set of vertices of a 3-polytope is the set of the
vertices of a facet if and only if it is an induced cycle of the graph that does not separate the
graph. -/
theorem page_105_whitney_facets (hP : IsPolytope P) (hd : affineDim P = 3)
    {S : Set (P.extremePoints ℝ)} :
    (∃ F, IsFacet P F ∧ ∀ v, v ∈ S ↔ (v : E) ∈ F) ↔
      (∃ n, 3 ≤ n ∧ Nonempty (SimpleGraph.cycleGraph n ≃g (graph P).induce S)) ∧
        ((graph P).induce Sᶜ).Preconnected := by
  refine Iff.trans ⟨fun ⟨F, hF, h⟩ => ⟨F, hF, Set.ext h⟩,
    fun ⟨F, hF, h⟩ => ⟨F, hF, Set.ext_iff.1 h⟩⟩
    (mem_facetVertexSets_iff_isNonseparatingInducedCycle hP hd)

/-- **Whitney's theorem, isomorphisms** (p. 105). Every isomorphism of the graphs of two 3-polytopes
comes from an isomorphism of the face lattices. -/
theorem page_105_whitney_lattice (hP : IsPolytope P) (hd : affineDim P = 3) (hQ : IsPolytope Q)
    (hd' : affineDim Q = 3) (σ : graph P ≃g graph Q) :
    ∃ e : FaceLattice P ≃o FaceLattice Q, ∀ F v, ((σ v : E') ∈ (e F).1 ↔ (v : E) ∈ F.1) :=
  exists_orderIso_of_affineDim_eq_three hP hd hQ hd' σ

/-- **Whitney's theorem** (p. 105). Two 3-polytopes, in spaces of any dimensions, are
combinatorially equivalent if and only if their graphs are isomorphic. -/
theorem page_105_whitney (hP : IsPolytope P) (hd : affineDim P = 3) (hQ : IsPolytope Q)
    (hd' : affineDim Q = 3) :
    Nonempty (FaceLattice P ≃o FaceLattice Q) ↔ Nonempty (graph P ≃g graph Q) :=
  nonempty_orderIso_iff_nonempty_graph_iso hP hd hQ hd'

/-- **Corollary 4.8** (p. 113), with integral vertices: every 3-polytope is combinatorially
equivalent to a polytope in `ℝ³` whose vertices have integral coordinates. -/
theorem corollary_4_8_integral (hP : IsPolytope P) (hd : affineDim P = 3) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope Q ∧
      (∀ v ∈ Q.extremePoints ℝ, ∀ i, ∃ m : ℤ, v i = m) ∧
      Nonempty (FaceLattice P ≃o FaceLattice Q) :=
  exists_integral_of_affineDim_eq_three hP hd

/-- **Corollary 4.8** (p. 113). Every 3-polytope is combinatorially equivalent to a rational
polytope in `ℝ³`. -/
theorem corollary_4_8 (hP : IsPolytope P) (hd : affineDim P = 3) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope Q ∧ HasRationalVertices Q ∧
      Nonempty (FaceLattice P ≃o FaceLattice Q) := by
  obtain ⟨Q, hQ, h, e⟩ := corollary_4_8_integral hP hd
  refine ⟨Q, hQ, fun v hv i => ?_, e⟩
  obtain ⟨m, hm⟩ := h v hv i
  exact ⟨m, by rw [hm, Rat.cast_intCast]⟩

end LecturesOnPolytopes
