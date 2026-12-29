module

public import TopComb.Convex.TverbergEdgeColorings

/-!
# Chapter 8: Tverberg partitions and edge colorings of cubic graphs

J. Matoušek, *Lectures on Discrete Geometry*, Section 8.3, pp. 204–205.

For a finite graph `G` on the set `V` of vertices, `TopComb.edgeVectors G` is the set of the points
`e_u + e_v ∈ ℝ^V` for the edges `uv` of `G`. A set `X` has a Tverberg `r`-partition if it has an
`r`-divisible point, that is, a point in the convex hulls of `r` pairwise disjoint subsets of `X`.
-/

public section

open Finset TopComb

namespace LecturesOnDiscreteGeometry

variable {V : Type*} [Fintype V]

open scoped Classical in
/-- **Edge colorings and Tverberg partitions** (pp. 204–205), an observation of Kalai. Let `G` be a
finite connected graph in which every vertex has degree `3`. The edges of `G` can be colored by `3`
colors such that edges with a common vertex have different colors if and only if the set of the
points `e_u + e_v ∈ ℝ^V`, for the edges `uv` of `G`, has three pairwise disjoint subsets whose
convex hulls have a common point. -/
theorem page_204_edge_colorings {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 3) (hconn : G.Connected) :
    (∀ y : V → ℝ, y ∈ edgeVectors G ↔ ∃ u v, G.Adj u v ∧ y = Pi.single u 1 + Pi.single v 1) ∧
    ((∃ c : Sym2 V → Fin 3, ∀ v w w', G.Adj v w → G.Adj v w' → w ≠ w' → c s(v, w) ≠ c s(v, w')) ↔
      ∃ A : Fin 3 → Finset (V → ℝ), (∀ k, A k ⊆ edgeVectors G) ∧
        (∀ k l, k ≠ l → Disjoint (A k) (A l)) ∧
          (⋂ k, convexHull ℝ (A k : Set (V → ℝ))).Nonempty) := by
  constructor
  · intro y
    rw [mem_edgeVectors]
    have h : ∀ u v, G.Adj u v → edgeVector s(u, v) = (Pi.single u 1 + Pi.single v 1 : V → ℝ) := by
      intro u v huv
      ext w
      have h1 := huv.ne
      by_cases hu : w = u <;> by_cases hv : w = v <;> simp_all [edgeVector]
    constructor
    · rintro ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | _ u v => exact ⟨u, v, he, h u v he⟩
    · rintro ⟨u, v, huv, rfl⟩
      exact ⟨s(u, v), huv, h u v huv⟩
  · rw [← colorable_lineGraph_iff (by norm_num),
      ← exists_isDivisiblePoint_edgeVectors_iff_colorable (by norm_num) hG hconn]
    constructor
    · rintro ⟨x, A, h1, h2, h3⟩
      exact ⟨A, h1, h2, x, Set.mem_iInter.2 h3⟩
    · rintro ⟨A, h1, h2, x, hx⟩
      exact ⟨x, A, h1, h2, Set.mem_iInter.1 hx⟩

/-- **Graphs that are not connected** (p. 204). Let `G` be a finite graph in which every vertex has
degree `3`. The set of the points `e_u + e_v` has a Tverberg `3`-partition if and only if some
connected component of `G` has an edge coloring by `3` colors. -/
theorem page_204_components {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 3) :
    (∃ x, IsDivisiblePoint 3 (edgeVectors G) x) ↔
      ∃ (C : G.ConnectedComponent) (c : Sym2 V → Fin 3), ∀ v ∈ C.supp, ∀ w w', G.Adj v w →
        G.Adj v w' → w ≠ w' → c s(v, w) ≠ c s(v, w') :=
  exists_isDivisiblePoint_edgeVectors_iff (by norm_num) hG

end LecturesOnDiscreteGeometry
