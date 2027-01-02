module

public import RainbowTrees.Defs
public import TopComb.TreePartitions.Packing

/-!
# The packing counterpart for goods

Proposition 6.4 of arXiv:2609.38628.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph TopComb.TreePartitions
open scoped Classical

namespace RainbowTrees

variable {V : Type*} [Fintype V] {T : SimpleGraph V} {k : ℕ}

/-- **Proposition 6.4** of arXiv:2609.38628: for families `𝓕 1, …, 𝓕 k`, each consisting of at
least `k` pairwise disjoint connected sets of vertices of a tree, there is a partition of the
vertices into connected sets `A 1, …, A k` such that `A i` contains a member of `𝓕 i`. -/
theorem proposition_6_4 (hT : T.IsTree) (hk : 1 ≤ k) (𝓕 : Fin k → Finset (Finset V))
    (hcard : ∀ i, k ≤ #(𝓕 i)) (hconn : ∀ i, ∀ X ∈ 𝓕 i, IsConnectedSet T X)
    (hdisj : ∀ i, ((𝓕 i : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id) :
    ∃ A : Fin k → Finset V, IsAllocation A ∧
      ∀ i, IsConnectedSet T (A i) ∧ ∃ X ∈ 𝓕 i, X ⊆ A i := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact exists_connected_packing hT 𝓕 (by simpa using hcard) hconn hdisj

end RainbowTrees
