module

public import TopComb.PerfectGraphs.MatchingPolytope

/-!
# Chapter 12: Matching polytopes

J. Matoušek, *Lectures on Discrete Geometry*, Section 12.1, p. 294.

The matching polytope `matchingPolytope G` lies in the space with one coordinate for each edge of
the graph `G`. A set of edges is a matching if two different edges of the set have no common
vertex. -/

public section

open Finset TopComb
open TopComb.MatroidGeometry (setVec)

namespace LecturesOnDiscreteGeometry

variable {V : Type*} [Finite V] [DecidableEq V]

omit [Finite V] in
/-- **The matching polytope** (p. 294): the matching polytope `M(G)` is the convex hull of the
characteristic vectors of the matchings. The inequalities of Edmonds hold for its points `x`: the
coordinates are nonnegative, the sum of the coordinates over the edges at a vertex is at most `1`,
and for a set `S` with an odd number of vertices the sum over the edges with both ends in `S` is at
most `(|S| - 1) / 2`. -/
theorem page_294_matching_polytope (G : SimpleGraph V) [Fintype G.edgeSet] :
    matchingPolytope G = convexHull ℝ (setVec '' {M : Set G.edgeSet |
      ∀ e ∈ M, ∀ f ∈ M, ∀ v : V, v ∈ e.1 → v ∈ f.1 → e = f}) ∧
    ∀ x ∈ matchingPolytope G, (∀ e, 0 ≤ x e) ∧ (∀ v, ∑ e with v ∈ e.1, x e ≤ 1) ∧
      ∀ S : Finset V, Odd #S → ∑ e : G.edgeSet with e.1 ∈ S.sym2, x e ≤ ((#S : ℝ) - 1) / 2 :=
  ⟨rfl, fun _ hx => matchingPolytope_subset_edmonds G hx⟩

/-- **The matching polytope of a bipartite graph** (p. 294), a theorem of Birkhoff: for a bipartite
graph `G` the matching polytope is described by the inequalities `x_e ≥ 0` for the edges and the
inequalities that the sum of `x_e` over the edges at a vertex is at most `1`. The inequalities for
odd sets of vertices are consequences. -/
theorem page_294_bipartite {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.IsBipartite) :
    matchingPolytope G = {x | (∀ e, 0 ≤ x e) ∧ ∀ v, ∑ e with v ∈ e.1, x e ≤ 1} :=
  matchingPolytope_eq_of_isBipartite hG

end LecturesOnDiscreteGeometry
