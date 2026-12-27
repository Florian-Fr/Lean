module

public import TopComb.FaceNumbers.Cyclic
public import TopComb.PolytopeTverberg.Neighborly
public import TopComb.Polytopes.SimplexFaces
public import TopComb.Polytopes.VertexFacetIncidence

/-!
# Polytopes with complete graphs

The graph of a polytope does not determine its combinatorial type in general: the graphs of
`2`-neighborly polytopes are complete.

* `TopComb.Polytopes.graph_eq_top_of_isNeighborly`, `TopComb.Polytopes.graph_eq_top_of_isSimplex`:
  the graph of a `2`-neighborly polytope and the graph of a simplex are complete.
* `TopComb.Polytopes.nonempty_graphIso_cyclicPolytope_isSimplex`: for `4 ≤ d` **the graphs of a
  cyclic polytope of dimension `d` with `N + 1` vertices and of a simplex of dimension `N` are
  isomorphic**; for `d < N` the face lattices are not isomorphic.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Remark 3.13.
-/

@[expose] public section

open Set Convex TopComb.PolytopeTverberg TopComb.Polytope

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

/-- **The graph of a `2`-neighborly polytope is complete.** -/
theorem graph_eq_top_of_isNeighborly (h : IsNeighborly P 2) : graph P = ⊤ := by
  classical
  ext u v
  rw [graph_adj, SimpleGraph.top_adj]
  refine and_iff_left_of_imp fun _ => ?_
  have h1 := h {(u : E), (v : E)} (by
    rw [Finset.coe_pair]
    rintro x (rfl | rfl)
    · exact u.2
    · exact v.2) Finset.card_le_two
  rwa [Finset.coe_pair, convexHull_pair] at h1

variable [FiniteDimensional ℝ E]

/-- The graph of a simplex is complete. -/
theorem graph_eq_top_of_isSimplex (h : IsSimplex P) : graph P = ⊤ :=
  graph_eq_top_of_isNeighborly fun _ hS _ => h.isFace_convexHull hS

/-- **Polytopes are not determined by their graphs**: for `4 ≤ d < N` the graph of a cyclic polytope
of dimension `d` with `N + 1` vertices is isomorphic to the graph of a simplex of dimension `N`, but
their face lattices are not isomorphic. -/
theorem nonempty_graphIso_cyclicPolytope_isSimplex {N d : ℕ} {t : Fin (N + 1) → ℝ}
    (ht : StrictMono t) (hd : 4 ≤ d) (hN : d < N) (hP : IsSimplex P) (hdim : affineDim P = N) :
    Nonempty (graph (cyclicPolytope d t) ≃g graph P) ∧
      IsEmpty (FaceLattice (cyclicPolytope d t) ≃o FaceLattice P) := by
  have hC := isPolytope_cyclicPolytope d t
  constructor
  · rw [graph_eq_top_of_isNeighborly (isNeighborly_cyclicPolytope ht hd),
      graph_eq_top_of_isSimplex hP]
    have h1 : Nat.card ((cyclicPolytope d t).extremePoints ℝ) = Nat.card (P.extremePoints ℝ) := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq,
        ncard_extremePoints_cyclicPolytope ht (by omega), ← hdim]
      have hne : P.Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty] at h
        subst h
        rw [affineDim, vectorSpan_empty, finrank_bot] at hdim
        omega
      rw [(isSimplex_iff_ncard_extremePoints hP.1).1 hP, faceRank_of_nonempty hne]
    have := hC.extremePoints_finite.to_subtype
    have := hP.1.extremePoints_finite.to_subtype
    exact ⟨SimpleGraph.Iso.completeGraph (Finite.card_eq.1 h1).some⟩
  · refine ⟨fun e => ?_⟩
    have h1 := affineDim_eq_of_orderIso hC hP.1 e
    have h2 : affineDim (cyclicPolytope d t) = d :=
      FaceNumbers.finrank_vectorSpan_hull_cyclicPts ht hN.le
    omega

end TopComb.Polytopes
