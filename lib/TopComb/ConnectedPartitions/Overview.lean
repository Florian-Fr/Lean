module

public import TopComb.ConnectedPartitions.Partitions

/-!
# Partitions of graphs into connected parts: overview

* `exists_connected_partition`: **the theorem of Győri and Lovász**. If no two vertices of a finite
  graph can be separated by removing fewer than `k` other vertices, then for different vertices
  `v₁, …, v_k` and positive integers `n₁, …, n_k` with sum `|V|` there is a partition of the vertices
  into sets `V_i ∋ v_i` with `n_i` elements that induce connected subgraphs.
* `exists_equitable_connected_partition`: an example. The vertices of a `k`-connected graph with
  `k m` vertices, `m ≥ 1`, can be divided into `k` sets with `m` elements that induce connected
  subgraphs.
* `exists_rounding` and `exists_eq_of_faces`: the two general tools, a rounding lemma for fractional
  assignments and a covering property of the simplex.
* `apexGraph`, `IsBranchMap`: the graph with a new vertex and the branches of its trees.
-/

@[expose] public section

open Finset

namespace TopComb.ConnectedPartitions

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- **Division into equal parts**: the vertices of a `k`-connected graph with `k m` vertices,
`m ≥ 1`, can be divided into `k` sets with `m` elements that induce connected subgraphs. -/
theorem exists_equitable_connected_partition {k m : ℕ} (hG : G.IsVertexConnected k) (hm : 0 < m)
    (hV : Fintype.card V = k * m) :
    ∃ U : Fin k → Finset V, (Pairwise fun i j => Disjoint (U i) (U j)) ∧ (∀ x, ∃ i, x ∈ U i) ∧
      ∀ i, (U i).card = m ∧ (G.induce (U i : Set V)).Connected := by
  classical
  obtain ⟨v⟩ : Nonempty (Fin k ↪ V) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, hV]
    exact Nat.le_mul_of_pos_right k hm)
  obtain ⟨U, h1, h2, h3⟩ := exists_connected_partition hG.isVertexReachable v.injective
    (n := fun _ => m) (fun _ => hm) (by simp [hV])
  exact ⟨U, h1, h2, fun i => (h3 i).2⟩

end TopComb.ConnectedPartitions
