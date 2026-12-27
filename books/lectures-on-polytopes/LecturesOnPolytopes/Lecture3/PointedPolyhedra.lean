module

public import TopComb.Polytopes.PlanarPolyhedra

/-!
# Lecture 3: graphs of pointed polyhedra

G. M. Ziegler, *Lectures on Polytopes*, Section 3.3, p. 83.

A pointed polyhedron is a polyhedron with a vertex (`IsPointedPolyhedron`). Its graph is `graph P`,
with the same definition as for polytopes: the edges are the bounded edges. The number `Δ_u(d, n)`
is `maxDiamPolyhedron d n`: the largest diameter of the graph of a pointed polyhedron of dimension
`d` with at most `n` facets. Polytopes are admitted, so `Δ(d, n) ≤ Δ_u(d, n)`.
-/

@[expose] public section

open Set Convex TopComb TopComb.Polytopes

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

/-- **Pointed polyhedra** (pp. 83 and 86). A nonempty polyhedron has a vertex if and only if its
lineality space is `{0}`. -/
theorem page_83_pointed (hP : TauCeti.IsConvexPolyhedron P) (hne : P.Nonempty) :
    IsPointedPolyhedron P ↔ linealitySpace P = ⊥ :=
  isPointedPolyhedron_iff_linealitySpace hP hne

/-- **The edges of a polyhedron** (p. 83). Two different vertices of a polyhedron are adjacent if
and only if the segment between them is a face, and this means that it is an extreme subset. -/
theorem page_83_polyhedron_adj (hP : TauCeti.IsConvexPolyhedron P) (u v : P.extremePoints ℝ) :
    ((graph P).Adj u v ↔ u ≠ v ∧ IsFace P (segment ℝ (u : E) v)) ∧
      ((graph P).Adj u v ↔ u ≠ v ∧ IsExtreme ℝ P (segment ℝ (u : E) v)) :=
  ⟨graph_adj, graph_adj_iff_isExtreme hP⟩

variable [FiniteDimensional ℝ E]

/-- **Polytopes among the pointed polyhedra** (p. 83): the nonempty polytopes are the bounded
pointed polyhedra. -/
theorem page_83_bounded (hne : P.Nonempty) :
    IsPolytope P ↔ IsPointedPolyhedron P ∧ Bornology.IsBounded P :=
  isPolytope_iff_isPointedPolyhedron_and_isBounded hne

/-- **The graph of a pointed polyhedron** (p. 83): it is finite and connected. -/
theorem page_83_polyhedron_connected (hP : IsPointedPolyhedron P) :
    (P.extremePoints ℝ).Finite ∧ (graph P).Connected :=
  ⟨finite_extremePoints_of_isConvexPolyhedron hP.1, connected_graph_of_isPointedPolyhedron hP⟩

/-- **The number `Δ_u(d, n)`** (p. 83), for `n ≥ d`: it is the largest diameter of the graph of a
pointed polyhedron of dimension `d` in `ℝ^d` with at most `n` facets. -/
theorem page_83_max_diameter_unbounded {d n : ℕ} (hn : d ≤ n) :
    IsGreatest {k | ∃ P : Set (EuclideanSpace ℝ (Fin d)), IsPointedPolyhedron P ∧ affineDim P = d ∧
      {H | IsFacet P H}.ncard ≤ n ∧ (graph P).diam = k} (maxDiamPolyhedron d n) :=
  isGreatest_maxDiamPolyhedron hn

/-- The number `Δ_u(d, n)` bounds the diameters of the pointed polyhedra of dimension `d` with at
most `n` facets in every space (p. 83). -/
theorem page_83_diameter_le_unbounded (hP : IsPointedPolyhedron P) {n : ℕ}
    (hn : {H | IsFacet P H}.ncard ≤ n) : (graph P).diam ≤ maxDiamPolyhedron (affineDim P) n :=
  diam_graph_le_maxDiamPolyhedron hP hn

/-- **Dimension two** (p. 83): `Δ_u(2, n) = n - 2` for `n ≥ 2`. -/
theorem page_83_dimension_two_unbounded {n : ℕ} (hn : 2 ≤ n) : maxDiamPolyhedron 2 n = n - 2 :=
  maxDiamPolyhedron_two hn

end LecturesOnPolytopes
