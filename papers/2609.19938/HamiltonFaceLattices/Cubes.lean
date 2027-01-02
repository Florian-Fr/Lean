module

public import TopComb.Hamiltonicity.Cubes

/-!
# Gregor's theorem on perfect matchings and disjoint cubes

Theorem 8 of arXiv:2609.19938, due to P. Gregor.

* `HamiltonFaceLattices.theorem_8`: a perfect matching of the complete graph on the vertices of
  disjoint cubes that connects the cubes extends to a Hamilton cycle by edges of the cubes.

The disjoint union of cubes of the dimensions `n i` is the graph
`TopComb.Hamiltonicity.cubesGraph n`.
-/

@[expose] public section

open SimpleGraph TopComb.Hamiltonicity

namespace HamiltonFaceLattices

/-- **Theorem 8** (Gregor). Let `E` be a graph on `V` that is the disjoint union of finitely many
cubes of positive dimensions `n i`, with at least four vertices in total, and let `M` be a perfect
matching of the complete graph on `V`. If the graph with the edges of `E` and `M` is connected, then
there is a perfect matching `M'` of edges of `E` such that `M ∪ M'` is the edge set of a Hamilton
cycle. -/
theorem theorem_8 {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {n : ι → ℕ}
    (hn : ∀ i, 1 ≤ n i) {E : SimpleGraph V} (φ : cubesGraph n ≃g E) (hcard : 4 ≤ Fintype.card V)
    {M : (⊤ : SimpleGraph V).Subgraph} (hM : M.IsPerfectMatching)
    (hcon : (E ⊔ M.spanningCoe).Connected) :
    ∃ M' : E.Subgraph, M'.IsPerfectMatching ∧
      ∃ (v : V) (p : (M.spanningCoe ⊔ M'.spanningCoe).Walk v v), p.IsHamiltonianCycle ∧
        {e | e ∈ p.edges} = M.edgeSet ∪ M'.edgeSet :=
  exists_isHamiltonianCycle_cubes hn φ hcard hM hcon

end HamiltonFaceLattices
