module

public import RainbowTrees.Defs
public import TopComb.TreePartitions.ComponentPartition

/-!
# The rainbow partition theorem

Theorems 1.1 and 1.2 and Propositions 2.2 and 2.4 of arXiv:2609.38628.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph TopComb.TreePartitions
open scoped Classical

namespace RainbowTrees

variable {V : Type*} {κ : Type*} [Fintype V] {T : SimpleGraph V} {k : ℕ}

/-- **Proposition 2.4** of arXiv:2609.38628 for rainbow partitions. -/
theorem proposition_2_4 (hT : T.IsTree) (hV : k ≤ Fintype.card V)
    (P : Fin k → Finpartition (univ : Finset V)) (h : ∃ B, IsRainbow T P B) :
    ∃ B, IsRainbow T P B ∧ ∀ i, (B i).Nonempty := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨B', h1, h2⟩ := exists_rainbow_nonempty hT (by rwa [Fintype.card_fin])
    (fun i S => ∃ Z ∈ (P i).parts, S ⊆ Z)
    (fun i x => ⟨(P i).part x, (P i).part_mem.2 (mem_univ x),
      singleton_subset_iff.2 ((P i).mem_part (mem_univ x))⟩)
    (fun _ _ _ hS ⟨Z, hZ, h⟩ => ⟨Z, hZ, hS.trans h⟩)
    ⟨B, hB.allocation, fun c hc => ⟨hB.connected c hc, hB.subset c hc⟩⟩
  exact ⟨B', ⟨h1, fun c _ => (h2 c).2.1, fun c _ => (h2 c).2.2⟩, fun c => (h2 c).1⟩

/-- **Proposition 2.4** of arXiv:2609.38628 for solutions of the edge-color form. -/
theorem proposition_2_4_edges (hT : T.IsTree) (hV : k ≤ Fintype.card V)
    (E : Fin k → Finset (Sym2 V)) (h : ∃ B, IsSolution T E B) :
    ∃ B, IsSolution T E B ∧ ∀ i, (B i).Nonempty := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨B', h1, h2⟩ := exists_rainbow_nonempty hT (by rwa [Fintype.card_fin])
    (fun i S => ∀ u ∈ S, ∀ v ∈ S, T.Adj u v → s(u, v) ∉ E i)
    (fun i x u hu v hv huv => absurd ((mem_singleton.1 hu).trans (mem_singleton.1 hv).symm) huv.ne)
    (fun _ _ _ hS h u hu v hv => h u (hS hu) v (hS hv))
    ⟨B, hB.allocation, fun c hc => ⟨hB.connected c hc, hB.avoids c⟩⟩
  exact ⟨B', ⟨h1, fun c _ => (h2 c).2.1, fun c => (h2 c).2.2⟩, fun c => (h2 c).1⟩

/-- **Theorem 1.1** of arXiv:2609.38628, the rainbow partition theorem: for connected partitions
`P 1, …, P k` of a finite tree with at most `k` parts there is an allocation `B` of the vertices
such that every nonempty `B i` is connected and contained in a member of `P i`. If there are at
least `k` vertices, then the sets `B i` can be chosen nonempty. -/
theorem theorem_1_1 (hT : T.IsTree) (hk : 1 ≤ k) (P : Fin k → Finpartition (univ : Finset V))
    (hP : ∀ i, IsConnectedPartition T (P i)) (hcard : ∀ i, #(P i).parts ≤ k) :
    (∃ B, IsRainbow T P B) ∧
      (k ≤ Fintype.card V → ∃ B, IsRainbow T P B ∧ ∀ i, (B i).Nonempty) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨B, h1, h2⟩ := exists_rainbow_of_partitions hT P hP (by simpa using hcard)
  have h : ∃ B, IsRainbow T P B := ⟨B, h1, fun c hc => (h2 c hc).1, fun c hc => (h2 c hc).2⟩
  exact ⟨h, fun hV => proposition_2_4 hT hV P h⟩

/-- For the components of `T - E c`, the rainbow partitions are the solutions of the edge-color form
(proof of Proposition 2.2 of arXiv:2609.38628). -/
theorem isRainbow_iff_isSolution {P : κ → Finpartition (univ : Finset V)}
    {E : κ → Finset (Sym2 V)} (h : ∀ c, IsComponentPartition T (E c) (P c)) (B : κ → Finset V) :
    IsRainbow T P B ↔ IsSolution T E B := by
  constructor
  · refine fun hB => ⟨hB.allocation, hB.connected, fun c u hu => ?_⟩
    exact ((h c).exists_subset_iff (hB.connected c ⟨u, hu⟩)).1 (hB.subset c ⟨u, hu⟩) u hu
  · exact fun hB => ⟨hB.allocation, hB.connected, fun c hc =>
      ((h c).exists_subset_iff (hB.connected c hc)).2 (hB.avoids c)⟩

/-- **Proposition 2.2** of arXiv:2609.38628: the first statement of Theorem 1.1 and the partition
statement of Theorem 1.2 are equivalent for every tree and every `k ≥ 1`. -/
theorem proposition_2_2 (hT : T.IsTree) (hk : 1 ≤ k) :
    RainbowStatement T k ↔ EdgeColorStatement T k := by
  constructor
  · intro h E hE hcard
    choose P hP hPcard using fun i => exists_componentPartition hT (hE i)
    obtain ⟨B, hB⟩ := h P (fun i => (hP i).connected) fun i => by
      have := hcard i
      rw [hPcard i]
      omega
    exact ⟨B, (isRainbow_iff_isSolution hP B).1 hB⟩
  · intro h P hP hcard
    choose E hE hcomp hEcard using fun i => exists_edges_of_partition hT (P i) (hP i)
    obtain ⟨B, hB⟩ := h E hE fun i => by
      have := hcard i
      rw [hEcard i] at this
      omega
    exact ⟨B, (isRainbow_iff_isSolution hcomp B).2 hB⟩

omit [Fintype V] in
/-- A solution gives a covering by components of `T - E c` (proof of Proposition 2.2 of
arXiv:2609.38628). -/
theorem IsSolution.exists_components {E : κ → Finset (Sym2 V)} {B : κ → Finset V}
    (hT : T.IsTree) (hB : IsSolution T E B) :
    ∃ K : ∀ c, (T.deleteEdges (E c : Set (Sym2 V))).ConnectedComponent,
      (∀ c, ∀ v ∈ B c, v ∈ (K c).supp) ∧ ∀ v, ∃ c, v ∈ (K c).supp := by
  have h : ∀ c, ∃ K : (T.deleteEdges (E c : Set (Sym2 V))).ConnectedComponent,
      ∀ v ∈ B c, v ∈ K.supp := fun c => by
    rcases (B c).eq_empty_or_nonempty with h | ⟨u, hu⟩
    · obtain ⟨r⟩ := hT.connected.nonempty
      exact ⟨connectedComponentMk _ r, by simp [h]⟩
    · refine ⟨connectedComponentMk _ u, fun v hv => ?_⟩
      refine eq_of_connected_induce (hB.connected c ⟨u, hu⟩)
        (g := (T.deleteEdges (E c : Set (Sym2 V))).connectedComponentMk)
        (fun a ha b hb hab => ?_) hv hu
      exact ConnectedComponent.sound (Adj.reachable
        ((deleteEdges_adj ..).2 ⟨hab, hB.avoids c a ha b hb hab⟩))
  choose K hK using h
  refine ⟨K, hK, fun v => ?_⟩
  obtain ⟨c, hc⟩ := hB.allocation.exists_mem v
  exact ⟨c, hK c v hc⟩

omit [Fintype V] in
/-- **Proposition 2.2** of arXiv:2609.38628, second assertion: the partition statement of Theorem
1.2 implies its covering statement. -/
theorem proposition_2_2_covering (hT : T.IsTree) (h : EdgeColorStatement T k) :
    CoveringStatement T k := fun E hE hcard => by
  obtain ⟨B, hB⟩ := h E hE hcard
  obtain ⟨K, -, hK⟩ := hB.exists_components hT
  exact ⟨K, hK⟩

/-- **Theorem 1.2** of arXiv:2609.38628, the edge-color form: for sets `E 1, …, E k` of at most `k
- 1` edges of a finite tree there is an allocation `B` of the vertices such that every nonempty `B
i` is connected and contains no edge of `E i`. In particular, one can choose components of `T - E
i` that cover the vertices. -/
theorem theorem_1_2 (hT : T.IsTree) (hk : 1 ≤ k) (E : Fin k → Finset (Sym2 V))
    (hE : ∀ i, (E i : Set (Sym2 V)) ⊆ T.edgeSet) (hcard : ∀ i, #(E i) ≤ k - 1) :
    (∃ B, IsSolution T E B) ∧
      ∃ K : ∀ i, (T.deleteEdges (E i : Set (Sym2 V))).ConnectedComponent,
        ∀ v, ∃ i, v ∈ (K i).supp := by
  have h : EdgeColorStatement T k :=
    (proposition_2_2 hT hk).1 fun P hP hPcard => (theorem_1_1 hT hk P hP hPcard).1
  exact ⟨h E hE hcard, proposition_2_2_covering hT h E hE hcard⟩

end RainbowTrees
