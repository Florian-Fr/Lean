module

public import TopComb.TreePartitions.RainbowPartition
public import TopComb.TreePartitions.OrientedTrees

/-!
# Definitions

The notions of Sections 1, 2 and 7 of arXiv:2609.38628. All graphs are finite simple graphs on a
type `V`; sets of vertices are finite sets `Finset V`, and partitions of the vertex set are
elements of `Finpartition (univ : Finset V)`, whose parts are nonempty.

An allocation of the vertices, `TopComb.TreePartitions.IsAllocation`, is a family of pairwise
disjoint sets, some of which may be empty, whose union is the vertex set. Orientations
(`TopComb.TreePartitions.Orientation`) and inward sets are defined in the shared library.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph TopComb.TreePartitions
open scoped Classical

namespace RainbowTrees

variable {V : Type*} {κ : Type*}

/-- **Connected sets** (Section 1.1 of arXiv:2609.38628): nonempty sets of vertices that induce a
connected subgraph. -/
def IsConnectedSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce (S : Set V)).Connected

theorem IsConnectedSet.nonempty {G : SimpleGraph V} {S : Finset V} (h : IsConnectedSet G S) :
    S.Nonempty := by
  obtain ⟨⟨u, hu⟩⟩ := Connected.nonempty h
  exact ⟨u, hu⟩

variable [Fintype V]

/-- **Connected partitions** (Section 1.1 of arXiv:2609.38628): partitions of the vertex set into
connected sets. -/
def IsConnectedPartition (G : SimpleGraph V) (P : Finpartition (univ : Finset V)) : Prop :=
  ∀ S ∈ P.parts, IsConnectedSet G S

/-- **Rainbow partitions** subordinate to a family of partitions (Theorem 1.1 of arXiv:2609.38628):
allocations `B` of the vertices such that every nonempty set `B c` is connected and contained in a
member of `P c`. -/
structure IsRainbow (G : SimpleGraph V) (P : κ → Finpartition (univ : Finset V))
    (B : κ → Finset V) : Prop where
  /-- The sets are pairwise disjoint and cover the vertices. -/
  allocation : IsAllocation B
  /-- Every nonempty set is connected. -/
  connected : ∀ c, (B c).Nonempty → IsConnectedSet G (B c)
  /-- Every nonempty set is contained in a member of the partition with the same index. -/
  subset : ∀ c, (B c).Nonempty → ∃ S ∈ (P c).parts, B c ⊆ S

omit [Fintype V] in
/-- **Solutions** of an instance of the edge-color form (Section 2.2 of arXiv:2609.38628):
allocations `B` of the vertices such that every nonempty set `B c` is connected and the subgraph
induced by `B c` contains no edge of `E c`. -/
structure IsSolution (T : SimpleGraph V) (E : κ → Finset (Sym2 V)) (B : κ → Finset V) : Prop where
  /-- The sets are pairwise disjoint and cover the vertices. -/
  allocation : IsAllocation B
  /-- Every nonempty set is connected. -/
  connected : ∀ c, (B c).Nonempty → IsConnectedSet T (B c)
  /-- No edge inside `B c` belongs to `E c`. -/
  avoids : ∀ c, ∀ u ∈ B c, ∀ v ∈ B c, T.Adj u v → s(u, v) ∉ E c

/-- The conclusion of Theorem 1.1 of arXiv:2609.38628 for a graph `G` and a number `k`: for all
connected partitions `P 1, …, P k` with at most `k` parts there is a rainbow partition, and if there
are at least `k` vertices, then there is a rainbow partition with nonempty sets. -/
def RainbowConclusion (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ P : Fin k → Finpartition (univ : Finset V), (∀ i, IsConnectedPartition G (P i)) →
    (∀ i, #(P i).parts ≤ k) → (∃ B, IsRainbow G P B) ∧
      (k ≤ Fintype.card V → ∃ B, IsRainbow G P B ∧ ∀ i, (B i).Nonempty)

/-- The first statement of Theorem 1.1 of arXiv:2609.38628 for a graph `G` and a number `k`. -/
def RainbowStatement (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ P : Fin k → Finpartition (univ : Finset V), (∀ i, IsConnectedPartition G (P i)) →
    (∀ i, #(P i).parts ≤ k) → ∃ B, IsRainbow G P B

omit [Fintype V] in
/-- The partition statement of Theorem 1.2 of arXiv:2609.38628 for a graph `T` and a number `k`. -/
def EdgeColorStatement (T : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ E : Fin k → Finset (Sym2 V), (∀ i, (E i : Set (Sym2 V)) ⊆ T.edgeSet) →
    (∀ i, #(E i) ≤ k - 1) → ∃ B, IsSolution T E B

omit [Fintype V] in
/-- The covering statement of Theorem 1.2 of arXiv:2609.38628 for a graph `T` and a number `k`:
one can choose components of `T - E i` that cover the vertices. -/
def CoveringStatement (T : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ E : Fin k → Finset (Sym2 V), (∀ i, (E i : Set (Sym2 V)) ⊆ T.edgeSet) →
    (∀ i, #(E i) ≤ k - 1) →
      ∃ K : ∀ i, (T.deleteEdges (E i : Set (Sym2 V))).ConnectedComponent, ∀ v, ∃ i, v ∈ (K i).supp

/-- **The rainbow partition property** (Section 7 of arXiv:2609.38628). -/
def RainbowPartitionProperty (G : SimpleGraph V) : Prop :=
  ∀ k, 1 ≤ k → ∀ P : Fin k → Finpartition (univ : Finset V), (∀ i, IsConnectedPartition G (P i)) →
    (∀ i, #(P i).parts ≤ k) → ∃ B, IsRainbow G P B

/-- **The packing property** (Section 7 of arXiv:2609.38628): for `1 ≤ k ≤ |V|` and connected
partitions `P 1, …, P k` with exactly `k` parts there is a connected partition into `k` sets
`A 1, …, A k` such that `A i` contains a member of `P i`. -/
def PackingProperty (G : SimpleGraph V) : Prop :=
  ∀ k, 1 ≤ k → k ≤ Fintype.card V → ∀ P : Fin k → Finpartition (univ : Finset V),
    (∀ i, IsConnectedPartition G (P i)) → (∀ i, #(P i).parts = k) →
      ∃ A : Fin k → Finset V, IsAllocation A ∧
        ∀ i, IsConnectedSet G (A i) ∧ ∃ S ∈ (P i).parts, S ⊆ A i

end RainbowTrees
