import TopComb.Tverberg.GraphTverberg

/-!
# Tverberg partitions avoiding the edges of a graph

Theorem 3.3 of arXiv:1710.09434 (Hell) for disjoint unions of paths and every prime power
`r ≥ 4`, for graphs of maximum degree two (disjoint unions of paths and cycles) and every prime
power `r ≥ 7`, and Theorem 4.8 (Engström). The graph `G` lives on the vertices of `Δ_N`,
`N = (r - 1)(d + 1)`, and `Cx.avoidEdges G` is the complex of faces containing no edge of `G`.
`TverbergCx r d L` says that every continuous map `L → ℝ^d` has `r` pairwise disjoint faces of
`L` whose images meet.
-/

noncomputable section

open TopComb TopComb.IndCx Finset

namespace StableKneser

/-- Theorem 3.3 of arXiv:1710.09434 (Hell) for a disjoint union of paths `G` (an acyclic graph
of maximum degree at most two) and a prime power `r ≥ 4`. -/
theorem theorem_3_3_paths {r d : ℕ} (hpp : IsPrimePow r) (hr : 4 ≤ r)
    (G : SimpleGraph (Fin ((r - 1) * (d + 1) + 1))) [DecidableRel G.Adj]
    (hacyc : G.IsAcyclic) (hdeg : ∀ v, G.degree v ≤ 2) :
    TverbergCx r d (Cx.avoidEdges G) :=
  tverbergCx_avoidLinearForest hpp hr le_rfl G hacyc hdeg

/-- Theorem 3.3 of arXiv:1710.09434 for a graph `G` of maximum degree at most two, in particular
a disjoint union of cycles, and a prime power `r ≥ 7`. -/
theorem theorem_3_3_cycles {r d : ℕ} (hpp : IsPrimePow r) (hr : 7 ≤ r)
    (G : SimpleGraph (Fin ((r - 1) * (d + 1) + 1))) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 2) :
    TverbergCx r d (Cx.avoidEdges G) :=
  tverbergCx_avoidMaxDegTwo hpp hr le_rfl G fun v => by
    rw [nbr_univ_eq_neighborFinset, SimpleGraph.card_neighborFinset_eq_degree]
    exact hdeg v

/-- Theorem 4.8 of arXiv:1710.09434 (Engström): for a prime power `r` and a graph `G` with
`2 |N(v)| + |N²(v)| < r` for every vertex `v`, where `N²(v)` is the set of vertices at distance
two from `v`. -/
theorem theorem_4_8 {r d : ℕ} (hpp : IsPrimePow r)
    (G : SimpleGraph (Fin ((r - 1) * (d + 1) + 1))) [DecidableRel G.Adj]
    (h : ∀ v, 2 * G.degree v +
      (univ.filter fun u => u ≠ v ∧ ¬ G.Adj v u ∧ ∃ w, G.Adj v w ∧ G.Adj w u).card < r) :
    TverbergCx r d (Cx.avoidEdges G) := by
  refine tverbergCx_engstrom hpp le_rfl G fun v => ?_
  have hn2 : nbr2 G univ v =
      univ.filter fun u => u ≠ v ∧ ¬ G.Adj v u ∧ ∃ w, G.Adj v w ∧ G.Adj w u := by
    ext u
    simp [mem_nbr2]
  rw [nbr_univ_eq_neighborFinset, SimpleGraph.card_neighborFinset_eq_degree, hn2]
  exact h v

end StableKneser
