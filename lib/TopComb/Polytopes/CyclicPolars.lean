module

public import TopComb.Polytopes.CompleteGraphs
public import TopComb.Polytopes.FacetGraphs
public import TopComb.Polytopes.PascalPolar
public import TopComb.Polytopes.SimpleForms

/-!
# Polars of cyclic polytopes

A polytope that is combinatorially polar to a cyclic polytope of dimension `d` with `N + 1`
vertices is simple and has `N + 1` facets. For `d ≥ 4` any two of its facets are adjacent.

## Main results

* `TopComb.Polytopes.isSimple_of_isCombinatoriallyPolar_cyclicPolytope`
* `TopComb.Polytopes.ncard_facets_of_isCombinatoriallyPolar_cyclicPolytope`
* `TopComb.Polytopes.facetGraph_eq_top_of_isCombinatoriallyPolar_cyclicPolytope`

## References

* D. Gale, *Neighborly and cyclic polytopes*, Proc. Sympos. Pure Math. 7 (1963), 225–232.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 0.6 and Section 2.3.
-/

@[expose] public section

open Set Convex TopComb.PolytopeTverberg TopComb.Polytope TopComb.FaceNumbers

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
  {N d : ℕ} {t : Fin (N + 1) → ℝ}

/-- The dimension of a cyclic polytope with at least `d + 1` vertices. -/
theorem affineDim_cyclicPolytope (ht : StrictMono t) (hN : d ≤ N) :
    affineDim (cyclicPolytope d t) = d :=
  finrank_vectorSpan_hull_cyclicPts ht hN

/-- The polar of a cyclic polytope has the same dimension. -/
theorem affineDim_of_isCombinatoriallyPolar_cyclicPolytope (ht : StrictMono t) (hN : d ≤ N)
    (hP : IsPolytope P) (h : IsCombinatoriallyPolar (cyclicPolytope d t) P) : affineDim P = d :=
  (h.affineDim_eq (isPolytope_cyclicPolytope d t) hP).symm.trans (affineDim_cyclicPolytope ht hN)

/-- **The polar of a cyclic polytope is simple.** -/
theorem isSimple_of_isCombinatoriallyPolar_cyclicPolytope (ht : StrictMono t)
    (hP : IsPolytope P) (h : IsCombinatoriallyPolar (cyclicPolytope d t) P) : IsSimple P :=
  (h.symm.isSimple_iff hP (isPolytope_cyclicPolytope d t)).2 (isSimplicial_hull_cyclicPts ht)

/-- **The number of facets** of the polar of a cyclic polytope with `N + 1` vertices. -/
theorem ncard_facets_of_isCombinatoriallyPolar_cyclicPolytope (ht : StrictMono t) (hd : 2 ≤ d)
    (hN : d ≤ N) (hP : IsPolytope P) (h : IsCombinatoriallyPolar (cyclicPolytope d t) P) :
    {F | IsFacet P F}.ncard = N + 1 := by
  rw [h.ncard_facets (isPolytope_cyclicPolytope d t) hP
    (by rw [affineDim_of_isCombinatoriallyPolar_cyclicPolytope ht hN hP h]; omega),
    ncard_extremePoints_cyclicPolytope ht hd]

/-- **Any two facets of the polar of a cyclic polytope are adjacent** in dimension at least
four. -/
theorem facetGraph_eq_top_of_isCombinatoriallyPolar_cyclicPolytope (ht : StrictMono t) (hd : 4 ≤ d)
    (hN : d ≤ N) (hP : IsPolytope P) (h : IsCombinatoriallyPolar (cyclicPolytope d t) P) :
    facetGraph P = ⊤ := by
  obtain ⟨e⟩ := h.nonempty_graph_iso_facetGraph (isPolytope_cyclicPolytope d t) hP
    (by rw [affineDim_of_isCombinatoriallyPolar_cyclicPolytope ht hN hP h]; omega)
  have h1 (u v) : (graph (cyclicPolytope d t)).Adj u v ↔ u ≠ v := by
    rw [graph_eq_top_of_isNeighborly (isNeighborly_cyclicPolytope ht hd), SimpleGraph.top_adj]
  ext F G
  rw [← e.symm.map_adj_iff, h1, SimpleGraph.top_adj, e.symm.injective.ne_iff]

/-- There is a polytope that is combinatorially polar to the cyclic polytope. -/
theorem exists_isCombinatoriallyPolar_cyclicPolytope (ht : StrictMono t) (hN : d ≤ N) :
    ∃ P : Set (EuclideanSpace ℝ (Fin d)), IsPolytope P ∧
      IsCombinatoriallyPolar (cyclicPolytope d t) P := by
  have hne : (cyclicPolytope d t).Nonempty :=
    ⟨_, subset_convexHull ℝ _ (mem_range_self (0 : Fin (N + 1)))⟩
  have h := exists_isCombinatoriallyPolar (isPolytope_cyclicPolytope d t) hne
  rw [affineDim_cyclicPolytope ht hN] at h
  obtain ⟨P, hP, -, -, h⟩ := h
  exact ⟨P, hP, h⟩

end TopComb.Polytopes
