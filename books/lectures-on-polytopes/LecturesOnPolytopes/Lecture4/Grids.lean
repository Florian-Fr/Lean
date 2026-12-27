module

public import TopComb.Planar.GridMinors

/-!
# Lecture 4: grid graphs

G. M. Ziegler, *Lectures on Polytopes*, Section 4.3, pp. 110-111.
-/

public section

open TopComb

namespace LecturesOnPolytopes

/-- **Grid graphs** (p. 110): `G(m,n)` has `m n` vertices and `m (n - 1) + n (m - 1)` edges. -/
theorem gridGraph_card (m n : ℕ) : Nat.card (Fin m × Fin n) = m * n ∧
    (gridGraph m n).edgeSet.ncard = m * (n - 1) + n * (m - 1) :=
  ⟨card_gridGraph_vertices m n, ncard_edgeSet_gridGraph m n⟩

/-- **Grid graphs** (p. 110): `G(m,n)` and `G(n,m)` are isomorphic. -/
theorem gridGraph_iso (m n : ℕ) : Nonempty (gridGraph m n ≃g gridGraph n m) :=
  ⟨gridGraphComm m n⟩

/-- **Lemma 4.5** (p. 111). Every finite planar graph is a minor of a grid graph. A planar graph is
a graph with a drawing in the plane whose edges are arbitrary continuous curves. -/
theorem lemma_4_5 {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsPlanarGraph G) :
    ∃ m n, IsMinorOf G (gridGraph m n) := by
  obtain ⟨k, hk⟩ := hG.exists_forall_isMinorOf_gridGraph
  exact ⟨k, k, hk k k le_rfl le_rfl⟩

/-- **Lemma 4.5** (p. 111), for large grids: every finite planar graph is a minor of all grid graphs
`G(m,n)` with `m, n ≥ k`, for some `k`. -/
theorem lemma_4_5_large {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsPlanarGraph G) :
    ∃ k, ∀ m n, k ≤ m → k ≤ n → IsMinorOf G (gridGraph m n) :=
  hG.exists_forall_isMinorOf_gridGraph

end LecturesOnPolytopes
