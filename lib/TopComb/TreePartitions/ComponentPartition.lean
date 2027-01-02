module

public import TopComb.TreePartitions.ConnectedPartitions

/-!
# Partitions of a tree into the components after deleting edges

* `exists_componentPartition`: for a set `E` of edges of a finite tree `T`, the components of `T -
  E` are the sets of a partition into `#E + 1` connected sets, and an edge of `T` belongs to `E`
  if and only if its ends belong to different sets.
* `exists_edges_of_partition`: every partition into connected sets arises in this way.
* `IsComponentPartition.exists_subset_iff`: a connected set is contained in a component of `T - E`
  if and only if it contains no edge of `E`.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.TreePartitions

variable {V : Type*} [Fintype V] {T : SimpleGraph V}

/-- **The partition into components**: the edges of `T` in `E` are the edges between different
sets of `P`, and two vertices belong to the same set if and only if they are connected in `T - E`.
-/
structure IsComponentPartition (T : SimpleGraph V) (E : Finset (Sym2 V))
    (P : Finpartition (univ : Finset V)) : Prop where
  /-- The sets of the partition are connected in `T`. -/
  connected : ∀ S ∈ P.parts, (T.induce (S : Set V)).Connected
  /-- The edges in `E` are the edges between different sets. -/
  mem_iff : ∀ u v, T.Adj u v → (s(u, v) ∈ E ↔ P.part u ≠ P.part v)
  /-- The sets of the partition are the components of `T - E`. -/
  part_eq_iff : ∀ u v, P.part u = P.part v ↔ (T.deleteEdges (E : Set (Sym2 V))).Reachable u v

/-- The partition given by a set of edges, for the lower ends of these edges. -/
theorem isComponentPartition_edgePartition (hT : T.IsTree) (r : V) (E : Finset (Sym2 V)) :
    IsComponentPartition T E (edgePartition hT r (lowerEnds hT r E)) := by
  let _ := treeOrder hT r
  have hmem : ∀ u v, T.Adj u v → (s(u, v) ∈ E ↔
      partTop (lowerEnds hT r E) r u ≠ partTop (lowerEnds hT r E) r v) := by
    have key : ∀ u v, T.Adj u v → u < v → (s(u, v) ∈ E ↔
        partTop (lowerEnds hT r E) r u ≠ partTop (lowerEnds hT r E) r v) := fun u v huv h => by
      refine ⟨fun hE => partTop_ne_of_mem hT r h ((mem_lowerEnds hT r).2 ⟨v, huv, h, hE⟩),
        fun hne => ?_⟩
      obtain ⟨y, h1, h2, h3⟩ := (mem_lowerEnds hT r).1 (mem_of_partTop_ne hT r huv h hne)
      rwa [eq_parent hT r huv h, ← eq_parent hT r h1 h2]
    intro u v huv
    rcases lt_or_lt_of_adj hT r huv with h | h
    · exact key u v huv h
    · rw [Sym2.eq_swap, ne_comm]
      exact key v u huv.symm h
  refine ⟨connected_edgePartition hT r _, fun u v huv => ?_, fun u v => ?_⟩
  · rw [hmem u v huv, ne_eq, ne_eq, part_edgePartition_eq_iff]
  · rw [part_edgePartition_eq_iff]
    constructor
    · intro h
      have hS := isSubtree_edgePart hT r (lowerEnds hT r E)
        ((isTreeOrder_treeOrder hT r).partTop_mem_insert (x := v))
      refine ConnectedComponent.exact (eq_of_connected_induce (hS.connected_induce hT r)
        (g := (T.deleteEdges (E : Set (Sym2 V))).connectedComponentMk) (fun a ha b hb hab => ?_)
        (by simpa using h) (by simp))
      refine ConnectedComponent.sound (Adj.reachable ((deleteEdges_adj ..).2 ⟨hab, fun h' => ?_⟩))
      rw [mem_coe, mem_filter] at ha hb
      exact (hmem a b hab).1 h' (ha.2.trans hb.2.symm)
    · intro h
      rw [reachable_iff_reflTransGen] at h
      induction h with
      | refl => rfl
      | @tail b c _ hbc ih =>
        obtain ⟨h1, h2⟩ := (deleteEdges_adj ..).1 hbc
        exact ih.trans (not_not.1 fun h' => h2 ((hmem b c h1).2 h'))

theorem card_lowerEnds (hT : T.IsTree) (r : V) {E : Finset (Sym2 V)}
    (hE : (E : Set (Sym2 V)) ⊆ T.edgeSet) : #(lowerEnds hT r E) = #E := by
  let _ := treeOrder hT r
  refine (card_lowerEnds_le hT r E).antisymm ?_
  have h : E ⊆ (lowerEnds hT r E).image fun x => s(x, parent hT r x) := by
    intro f hf
    induction f using Sym2.ind with
    | _ u v =>
    have huv : T.Adj u v := hE hf
    rcases lt_or_lt_of_adj hT r huv with h | h
    · exact mem_image.2 ⟨u, (mem_lowerEnds hT r).2 ⟨v, huv, h, hf⟩, by rw [← eq_parent hT r huv h]⟩
    · rw [Sym2.eq_swap] at hf ⊢
      exact mem_image.2
        ⟨v, (mem_lowerEnds hT r).2 ⟨u, huv.symm, h, hf⟩, by rw [← eq_parent hT r huv.symm h]⟩
  exact (card_le_card h).trans card_image_le

theorem root_notMem_lowerEnds (hT : T.IsTree) (r : V) (E : Finset (Sym2 V)) :
    r ∉ lowerEnds hT r E := by
  let _ := treeOrder hT r
  intro h
  obtain ⟨y, -, h, -⟩ := (mem_lowerEnds hT r).1 h
  exact h.not_ge (le_root_treeOrder hT r y)

/-- **The components of a tree after deleting edges** form a partition into `#E + 1` connected
sets. -/
theorem exists_componentPartition (hT : T.IsTree) {E : Finset (Sym2 V)}
    (hE : (E : Set (Sym2 V)) ⊆ T.edgeSet) :
    ∃ P : Finpartition (univ : Finset V), IsComponentPartition T E P ∧ #P.parts = #E + 1 := by
  obtain ⟨r⟩ := hT.connected.nonempty
  refine ⟨_, isComponentPartition_edgePartition hT r E, ?_⟩
  rw [card_parts_edgePartition hT r _ (root_notMem_lowerEnds hT r E), card_lowerEnds hT r hE]

/-- **Every partition into connected sets consists of the components after deleting edges**,
namely of the edges between different sets. -/
theorem exists_edges_of_partition (hT : T.IsTree) (P : Finpartition (univ : Finset V))
    (hP : ∀ S ∈ P.parts, (T.induce (S : Set V)).Connected) :
    ∃ E : Finset (Sym2 V), (E : Set (Sym2 V)) ⊆ T.edgeSet ∧ IsComponentPartition T E P ∧
      #P.parts = #E + 1 := by
  obtain ⟨r⟩ := hT.connected.nonempty
  let _ := treeOrder hT r
  obtain ⟨F, hrF, hF, rfl⟩ := exists_edgePartition hT r P hP
  have hne : ∀ x ∈ F, x ≠ r := fun x hx h => hrF (h ▸ hx)
  have hE : ((F.image fun x => s(x, parent hT r x) : Finset (Sym2 V)) : Set (Sym2 V)) ⊆
      T.edgeSet := fun f hf => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 hf)
    exact (parent_spec hT r (hne x hx)).1
  have hlow : lowerEnds hT r (F.image fun x => s(x, parent hT r x)) = F := by
    ext x
    rw [mem_lowerEnds]
    constructor
    · rintro ⟨y, h1, h2, h3⟩
      obtain ⟨z, hz, h⟩ := mem_image.1 h3
      rcases Sym2.eq_iff.1 h with h | ⟨h4, h5⟩
      · exact h.1 ▸ hz
      · exact absurd ((h4 ▸ h5 ▸ (parent_spec hT r (hne z hz)).2.1).trans h2) (lt_irrefl _)
    · intro hx
      obtain ⟨h1, h2, -⟩ := parent_spec hT r (hne x hx)
      exact ⟨_, h1, h2, mem_image_of_mem _ hx⟩
  refine ⟨_, hE, ?_, ?_⟩
  · have := isComponentPartition_edgePartition hT r (F.image fun x => s(x, parent hT r x))
    rwa [hlow] at this
  · rw [card_parts_edgePartition hT r F hrF, ← card_lowerEnds hT r hE, hlow]

/-- **Connected sets without edges of `E`** are the connected sets that are contained in a component
of `T - E`. -/
theorem IsComponentPartition.exists_subset_iff {E : Finset (Sym2 V)}
    {P : Finpartition (univ : Finset V)} (h : IsComponentPartition T E P) {S : Finset V}
    (hS : (T.induce (S : Set V)).Connected) :
    (∃ Z ∈ P.parts, S ⊆ Z) ↔ ∀ u ∈ S, ∀ v ∈ S, T.Adj u v → s(u, v) ∉ E := by
  constructor
  · rintro ⟨Z, hZ, hSZ⟩ u hu v hv huv hE
    refine (h.mem_iff u v huv).1 hE ?_
    rw [P.part_eq_of_mem hZ (hSZ hu), P.part_eq_of_mem hZ (hSZ hv)]
  · exact fun h' => exists_subset_of_forall_adj hS P fun u hu v hv huv =>
      not_not.1 fun hne => h' u hu v hv huv ((h.mem_iff u v huv).2 hne)

end TopComb.TreePartitions
