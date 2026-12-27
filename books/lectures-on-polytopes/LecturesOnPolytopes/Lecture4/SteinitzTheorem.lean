module

public import TopComb.Polytopes.SteinitzTheorem

/-!
# Lecture 4: Steinitz' theorem

G. M. Ziegler, *Lectures on Polytopes*, Lecture 4, Introduction and Sections 4.1 and 4.2,
pp. 103-109.

A 3-polytope is a polytope of dimension three. Graphs are simple by their type, planar graphs are
graphs with a drawing in the plane by arbitrary continuous arcs (`TopComb.IsPlanarGraph`), and
3-connected graphs are those that have at least four vertices and stay connected if fewer than three
vertices are removed (`SimpleGraph.IsVertexConnected`). The graph of a polytope is finite; this is
part of the theorem. The dual graph of `G(P)` is read as the facet graph of `P`
(`TopComb.Polytopes.facetGraph`): its vertices are the facets, and two facets are adjacent if they
have an edge of `P` in common.
-/

public section

open Set Convex TopComb TopComb.Polytopes

namespace LecturesOnPolytopes

variable {V : Type*} {G : SimpleGraph V}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-! ### Theorem 4.1 -/

/-- **Theorem 4.1 (Steinitz' theorem)** (p. 103). A simple graph is the graph of a 3-polytope if and
only if it is finite, planar and 3-connected. -/
theorem theorem_4_1 :
    (∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope P ∧ affineDim P = 3 ∧
      Nonempty (G ≃g graph P)) ↔ Finite V ∧ IsPlanarGraph G ∧ G.IsVertexConnected 3 :=
  exists_graph_iso_iff

/-- **Theorem 4.1, the first direction** (p. 103): the graph of a 3-polytope in a space of any
dimension is planar. -/
theorem theorem_4_1_planar (hP : IsPolytope P) (hd : affineDim P = 3) : IsPlanarGraph (graph P) :=
  isPlanarGraph_graph hP hd

/-- **Theorem 4.1, the first direction** (p. 103): the graph of a 3-polytope in a space of any
dimension is 3-connected. -/
theorem theorem_4_1_connected (hP : IsPolytope P) (hd : affineDim P = 3) :
    (graph P).IsVertexConnected 3 :=
  (isPlanarGraph_of_graph_iso hP hd SimpleGraph.Iso.refl).2.2

/-- **Theorem 4.1, the second direction** (p. 103), with rational coordinates: every finite planar
3-connected graph is the graph of a 3-polytope whose vertices have rational coordinates. -/
theorem theorem_4_1_rational [Finite V] (hG : IsPlanarGraph G) (h3 : G.IsVertexConnected 3) :
    ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope P ∧ affineDim P = 3 ∧
      (∀ v ∈ P.extremePoints ℝ, ∀ i, ∃ q : ℚ, v i = q) ∧ Nonempty (G ≃g graph P) :=
  exists_graph_iso_of_isPlanarGraph hG h3

/-! ### Triangles that bound a face, and duality -/

/-- **Nonseparating triangles** (p. 106). If a triangle of the graph of a 3-polytope does not
separate the graph, then it bounds a facet of the polytope. -/
theorem page_106_triangle (hP : IsPolytope P) (hd : affineDim P = 3) {a b c : P.extremePoints ℝ}
    (hab : (graph P).Adj a b) (hac : (graph P).Adj a c) (hbc : (graph P).Adj b c)
    (h : ((graph P).induce ({a, b, c} : Set (P.extremePoints ℝ))ᶜ).Preconnected) :
    IsFacet P (convexHull ℝ {(a : E), (b : E), (c : E)}) :=
  isFacet_convexHull_triangle hP hd hab hac hbc h

omit [FiniteDimensional ℝ E] in
/-- **The dual graph** (p. 107): two facets of a 3-polytope are adjacent in the facet graph if and
only if they are different and have an edge in common. -/
theorem page_107_dual_graph (hd : affineDim P = 3) {F H : {F : Set E // IsFacet P F}} :
    (facetGraph P).Adj F H ↔ F ≠ H ∧ affineDim (F.1 ∩ H.1) = 1 :=
  facetGraph_adj_iff_affineDim_eq_one hd

/-- **Duality of graphs and polarity** (p. 107), `G(P)* = G(P^Δ)`: the graph of the polar of a
3-polytope is the dual graph of `P`, and the graph of `P` is the dual graph of the polar. -/
theorem page_107_polar (hP : IsPolytope P) (h0 : 0 ∈ interior P) (hd : affineDim P = 3) :
    Nonempty (graph (StrongDual.oneSidedPolar P) ≃g facetGraph P) ∧
      Nonempty (graph P ≃g facetGraph (StrongDual.oneSidedPolar P)) := by
  have hQ := StrongDual.isPolytope_oneSidedPolar hP h0
  have h : IsCombinatoriallyPolar P (StrongDual.oneSidedPolar P) :=
    ⟨StrongDual.dualFaceOrderIso hP h0⟩
  have hd' := h.affineDim_eq hP hQ
  exact ⟨h.symm.nonempty_graph_iso_facetGraph hQ hP (by omega),
    h.nonempty_graph_iso_facetGraph hP hQ (by omega)⟩

/-- **Duality and connectedness** (pp. 105 and 107): the dual graph of a 3-polytope is planar and
3-connected. -/
theorem page_107_dual_connected (hP : IsPolytope P) (hd : affineDim P = 3) :
    IsPlanarGraph (facetGraph P) ∧ (facetGraph P).IsVertexConnected 3 :=
  ⟨isPlanarGraph_facetGraph hP hd, isVertexConnected_facetGraph hP hd⟩

/-! ### Lemma 4.3 -/

/-- **Lemma 4.3** (p. 108), Y-to-Δ transformations. Let `v` be a vertex of degree three of a planar
3-connected graph `G`. If the graph obtained from `G` by the Y-to-Δ transformation at `v` and the
deletion of the parallel edges is the graph of a 3-polytope, then so is `G`; the vertices of the
second polytope are rational if those of the first are. The polar polytope is cut at a vertex. -/
theorem lemma_4_3_wye (hG : IsPlanarGraph G) [Finite V] (h3 : G.IsVertexConnected 3) {v : V}
    (hv : (G.neighborSet v).encard = 3) {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : IsPolytope Q)
    (hd : affineDim Q = 3) (e : eliminateVertex G v ≃g graph Q) :
    ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope P ∧ affineDim P = 3 ∧
      (HasRationalVertices Q → HasRationalVertices P) ∧ Nonempty (G ≃g graph P) :=
  exists_graph_iso_of_eliminateVertex (le_encard_neighborSet_of_isVertexConnected h3) hv
    (preconnected_induce_eliminateVertex_of_not_isMinorOf h3 hv
      (hG.isPlanarMinor (isMinorOf_refl G)).not_isMinorOf_completeBipartite) hQ hd e

/-- **Lemma 4.3** (p. 108), Δ-to-Y transformations. Let `T` be a triangle of a 3-connected graph
`G`, with any number of vertices of degree three. If the graph obtained from `G` by the Δ-to-Y
transformation of `T` and the series reductions is the graph of a 3-polytope, then so is `G`; the
vertices of the second polytope are rational if those of the first are. The polytope is cut at a
vertex. -/
theorem lemma_4_3_delta (h3 : G.IsVertexConnected 3) {T : Finset V} (hT : G.IsNClique 3 T)
    {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : IsPolytope Q) (hd : affineDim Q = 3)
    (e : simpleDeltaToWye G T ≃g graph Q) :
    ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope P ∧ affineDim P = 3 ∧
      (HasRationalVertices Q → HasRationalVertices P) ∧ Nonempty (G ≃g graph P) := by
  refine exists_graph_iso_of_simpleDeltaToWye hT ?_ hQ hd e
  by_contra! h
  have h1 := h3.add_one_le_card
  rw [← encard_univ, ← eq_univ_of_forall (s := (T : Set V)) h, encard_coe_eq_coe_finsetCard,
    hT.card_eq] at h1
  exact absurd h1 (by decide)

/-- **Lemma 4.3** (p. 108). Let `G` be a finite planar 3-connected graph, and let the graph `G'` be
obtained from `G` by a simple `ΔY` transformation: a Y-to-Δ transformation at a vertex of degree
three with deletion of the parallel edges, or a Δ-to-Y transformation of a triangle with the series
reductions that are then possible. If `G'` is the graph of a 3-polytope, in a space of any
dimension, then so is `G`. (For `G = K₄` the graph `G'` is not 3-connected and hence not the graph
of a 3-polytope.) -/
theorem lemma_4_3 [Finite V] (hG : IsPlanarGraph G) (h3 : G.IsVertexConnected 3)
    (hP : IsPolytope P) (hd : affineDim P = 3)
    (h : (∃ v, (G.neighborSet v).encard = 3 ∧ Nonempty (eliminateVertex G v ≃g graph P)) ∨
      ∃ T : Finset V, G.IsNClique 3 T ∧ Nonempty (simpleDeltaToWye G T ≃g graph P)) :
    ∃ P' : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope P' ∧ affineDim P' = 3 ∧
      Nonempty (G ≃g graph P') := by
  obtain ⟨Q, hQ, hQd, ⟨i⟩⟩ := exists_orderIso_euclideanSpace_three hP hd
  obtain ⟨σ, -⟩ := exists_graphIso hP hQ i
  rcases h with ⟨v, hv, ⟨e⟩⟩ | ⟨T, hT, ⟨e⟩⟩
  · obtain ⟨P', h1, h2, -, h4⟩ := lemma_4_3_wye hG h3 hv hQ hQd (e.trans σ)
    exact ⟨P', h1, h2, h4⟩
  · obtain ⟨P', h1, h2, -, h4⟩ := lemma_4_3_delta h3 hT hQ hQd (e.trans σ)
    exact ⟨P', h1, h2, h4⟩

end LecturesOnPolytopes
