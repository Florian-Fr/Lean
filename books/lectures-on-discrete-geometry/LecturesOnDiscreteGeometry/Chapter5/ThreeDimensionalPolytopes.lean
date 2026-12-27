module

public import TopComb.Polytopes.GraphsDetermineTypes
public import TopComb.Polytopes.RationalRealizations

/-!
# Chapter 5: Polytopes of dimension three and realizations

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.3, pp. 88 and 94.

`IsPlanarGraph G` says that `G` can be drawn in the plane without crossings, where the edges are
injective continuous arcs.
-/

public section

open Set Convex TopComb TopComb.Polytope TopComb.Polytopes

namespace LecturesOnDiscreteGeometry

/-- **The graph of a polytope of dimension three** (p. 88) is planar and `3`-connected. -/
theorem page_88_graph_planar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : IsPolytope P) (hd : affineDim P = 3) :
    IsPlanarGraph (graph P) ∧ (graph P).IsVertexConnected 3 :=
  (isPlanarGraph_of_graph_iso hP hd SimpleGraph.Iso.refl).2

/-- **Theorem 5.3.3, Steinitz's theorem** (p. 88). A finite graph is isomorphic to the graph of a
polytope of dimension three if and only if it is planar and `3`-connected. -/
theorem theorem_5_3_3 {V : Type*} [Finite V] (G : SimpleGraph V) :
    (∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope P ∧ affineDim P = 3 ∧
      Nonempty (G ≃g graph P)) ↔ IsPlanarGraph G ∧ G.IsVertexConnected 3 :=
  exists_graph_iso_iff.trans (and_iff_right inferInstance)

/-- **Integral realizations** (p. 94). Every polytope of dimension three is combinatorially
equivalent to a polytope in `ℝ^3` whose vertices have integer coordinates, and every simple and
every simplicial polytope of dimension `d` to such a polytope in `ℝ^d`. -/
theorem page_94_integral_realizations {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : IsPolytope P)
    (h : affineDim P = 3 ∨ IsSimple P ∨ IsSimplicial P) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin (affineDim P))), IsPolytope Q ∧
      (∀ v ∈ Q.extremePoints ℝ, ∀ i, ∃ m : ℤ, v i = m) ∧ 
        Nonempty (FaceLattice P ≃o FaceLattice Q) := by
  rcases h with h | h
  · rw [h]
    exact exists_integral_of_affineDim_eq_three hP h
  · exact exists_integral_realization hP h

end LecturesOnDiscreteGeometry
