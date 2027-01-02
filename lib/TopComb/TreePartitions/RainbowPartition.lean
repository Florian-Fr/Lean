module

public import TopComb.TreePartitions.RainbowOrder
public import TopComb.TreePartitions.TreeOrder

/-!
# Rainbow partitions of trees

Let `T` be a finite tree and let `κ` be a set of `k ≥ 1` colors.

* `exists_rainbow_of_edges`: if `E c` is a set of at most `k - 1` edges for every color `c`, then
  the vertices can be divided into disjoint sets `B c`, each of them empty or connected, such that
  `B c` contains no edge of `E c`.
* `exists_rainbow_of_partitions`: if `P c` is a partition of the vertices into at most `k` connected
  sets for every color `c`, then the vertices can be divided into disjoint sets `B c`, each of them
  empty or connected, such that `B c` is contained in a set of `P c`.
* `exists_rainbow_nonempty`: if there are at least `k` vertices, then the sets can be made nonempty.
  This works for every property of sets of vertices that passes to connected subsets.

## References

* M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, Z. Lonc, P. Rzążewski, *A rainbow partition
  theorem for trees and connected maximin share allocations of chores*, arXiv:2609.38628,
  Theorems 1.1 and 1.2, Proposition 2.4.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.TreePartitions

variable {V : Type*} {κ : Type*}

/-- **An allocation** of the elements of `V` to the indices: pairwise disjoint sets, some of which
may be empty, whose union is `V`. -/
structure IsAllocation (B : κ → Finset V) : Prop where
  /-- Different indices have disjoint sets. -/
  disjoint : Pairwise fun c c' => Disjoint (B c) (B c')
  /-- Every element belongs to one of the sets. -/
  exists_mem : ∀ x, ∃ c, x ∈ B c

theorem IsAllocation.eq_of_mem {B : κ → Finset V} (h : IsAllocation B) {c c' : κ} {x : V}
    (hx : x ∈ B c) (hx' : x ∈ B c') : c = c' := by
  by_contra hne
  exact disjoint_left.1 (h.disjoint hne) hx hx'

/-- The fibres of a map form an allocation. -/
theorem isAllocation_fibres [Fintype V] (χ : V → κ) :
    IsAllocation fun c => univ.filter fun x => χ x = c where
  disjoint _ _ h := disjoint_left.2 fun _ hx hx' =>
    h ((mem_filter.1 hx).2.symm.trans (mem_filter.1 hx').2)
  exists_mem x := ⟨χ x, mem_filter.2 ⟨mem_univ x, rfl⟩⟩

variable [Fintype V] {T : SimpleGraph V} [Fintype κ] [Nonempty κ]

/-- **Rainbow partitions, edge form.** -/
theorem exists_rainbow_of_edges (hT : T.IsTree) (E : κ → Finset (Sym2 V))
    (hE : ∀ c, #(E c) < Fintype.card κ) :
    ∃ B : κ → Finset V, IsAllocation B ∧ ∀ c, (B c).Nonempty →
      (T.induce (B c : Set V)).Connected ∧ ∀ u ∈ B c, ∀ v ∈ B c, T.Adj u v → s(u, v) ∉ E c := by
  obtain ⟨r⟩ := hT.connected.nonempty
  let _ := treeOrder hT r
  have hU : IsSubtree r (univ : Finset V) :=
    ⟨mem_univ r, fun x _ => le_root_treeOrder hT r x, fun _ _ _ _ _ => mem_univ _⟩
  obtain ⟨χ, -, hχ⟩ := (isTreeOrder_treeOrder hT r).exists_rainbow (fun c => lowerEnds hT r (E c)) _
    (univ : Finset κ) rfl univ_nonempty r univ hU fun c _ =>
      (card_le_card fun x hx => (mem_filter.1 hx).2.2).trans_lt
        ((card_lowerEnds_le hT r (E c)).trans_lt (by rw [card_univ]; exact hE c))
  refine ⟨_, isAllocation_fibres χ, fun c hc => ?_⟩
  obtain ⟨s, hs, h⟩ := hχ c (mem_univ c) hc
  exact ⟨hs.connected_induce hT r, notMem_of_isSubtree hT r hs fun x hx =>
    h x (mem_univ x) (mem_filter.1 hx).2⟩

/-- **The rainbow partition theorem for trees.** -/
theorem exists_rainbow_of_partitions (hT : T.IsTree) (P : κ → Finpartition (univ : Finset V))
    (hP : ∀ c, ∀ S ∈ (P c).parts, (T.induce (S : Set V)).Connected)
    (hcard : ∀ c, #(P c).parts ≤ Fintype.card κ) :
    ∃ B : κ → Finset V, IsAllocation B ∧ ∀ c, (B c).Nonempty →
      (T.induce (B c : Set V)).Connected ∧ ∃ S ∈ (P c).parts, B c ⊆ S := by
  obtain ⟨r⟩ := hT.connected.nonempty
  let _ := treeOrder hT r
  have hr := le_root_treeOrder hT r
  have hV := isTreeOrder_treeOrder hT r
  have hU : IsSubtree r (univ : Finset V) :=
    ⟨mem_univ r, fun x _ => hr x, fun _ _ _ _ _ => mem_univ _⟩
  choose F hrF hFcard hF using fun c => exists_partTop_of_connected_parts hT r (P c) (hP c)
  obtain ⟨χ, -, hχ⟩ := hV.exists_rainbow F _ (univ : Finset κ) rfl univ_nonempty r univ hU
    fun c _ => by
      have h1 : #{x ∈ (univ : Finset V) | x ≠ r ∧ x ∈ F c} ≤ #(F c) :=
        card_le_card fun x hx => (mem_filter.1 hx).2.2
      have h2 := hFcard c
      have h3 := hcard c
      rw [card_univ]
      omega
  refine ⟨_, isAllocation_fibres χ, fun c hc => ?_⟩
  obtain ⟨s, hs, h⟩ := hχ c (mem_univ c) hc
  refine ⟨hs.connected_induce hT r, ?_⟩
  obtain ⟨S, hS, hsS⟩ := (P c).exists_mem (mem_univ s)
  obtain ⟨s', -, -, hmem⟩ := hF c S hS
  refine ⟨S, hS, fun x hx => (hmem x).2 ?_⟩
  rw [← (hmem s).1 hsS]
  -- no element of `F c` separates `x` from the top `s`
  refine hV.partTop_congr fun f hf => ⟨fun hxf => ?_, (hs.le_top x hx).trans⟩
  rcases hV (hs.le_top x hx) hxf with h' | h'
  · exact h'
  · have hfB := hs.mem_of_le x hx f hxf h'
    exact (h f (mem_univ f) (mem_filter.1 hfB).2 hf).ge

omit [Nonempty κ] in
/-- **Nonempty pieces.** Let `p c` be properties of sets of vertices that hold for single vertices
and pass to subsets. If the vertices are divided into disjoint sets `B c` that are empty or
connected and have the property `p c`, and if there are at least as many vertices as indices, then
there is such an allocation with nonempty sets. -/
theorem exists_rainbow_nonempty (hT : T.IsTree) (hcard : Fintype.card κ ≤ Fintype.card V)
    (p : κ → Finset V → Prop) (hp1 : ∀ c x, p c {x}) (hp2 : ∀ c S S', S' ⊆ S → p c S → p c S')
    (h : ∃ B : κ → Finset V, IsAllocation B ∧ ∀ c, (B c).Nonempty →
      (T.induce (B c : Set V)).Connected ∧ p c (B c)) :
    ∃ B : κ → Finset V, IsAllocation B ∧ ∀ c, (B c).Nonempty ∧
      (T.induce (B c : Set V)).Connected ∧ p c (B c) := by
  obtain ⟨r⟩ := hT.connected.nonempty
  let _ := treeOrder hT r
  -- induction on the number of empty sets
  suffices H : ∀ (n : ℕ) (B : κ → Finset V), IsAllocation B → (∀ c, (B c).Nonempty →
      (T.induce (B c : Set V)).Connected ∧ p c (B c)) → #{c | B c = ∅} = n →
      ∃ B : κ → Finset V, IsAllocation B ∧ ∀ c, (B c).Nonempty ∧
        (T.induce (B c : Set V)).Connected ∧ p c (B c) by
    obtain ⟨B, hB, h⟩ := h
    exact H _ B hB h rfl
  intro n
  induction n with
  | zero =>
    intro B hB h h0
    have hne : ∀ c, (B c).Nonempty := fun c => by
      rw [nonempty_iff_ne_empty]
      intro hc
      rw [card_eq_zero, filter_eq_empty_iff] at h0
      exact h0 (mem_univ c) hc
    exact ⟨B, hB, fun c => ⟨hne c, h c (hne c)⟩⟩
  | succ n ih =>
    intro B hB h hn
    obtain ⟨i, hi⟩ : ({c | B c = ∅} : Finset κ).Nonempty := card_pos.1 (by omega)
    have hi : B i = ∅ := (mem_filter.1 hi).2
    -- a set with two elements
    obtain ⟨j, hj⟩ : ∃ j, 1 < #(B j) := by
      by_contra! hle
      choose g hg using hB.exists_mem
      have hginj : Function.Injective g := fun x y hxy =>
        card_le_one.1 (hle (g x)) x (hg x) y (hxy ▸ hg y)
      have hlt : Fintype.card V < Fintype.card κ :=
        Fintype.card_lt_of_injective_of_notMem g (b := i) hginj fun ⟨x, hx⟩ => by
          have := hg x
          rw [hx, hi] at this
          exact notMem_empty x this
      omega
    have hij : i ≠ j := fun h' => by rw [← h', hi] at hj; simp at hj
    obtain ⟨hconn, hpj⟩ := h j (card_pos.1 (by omega))
    obtain ⟨s, hs⟩ := exists_isSubtree hT r hconn
    -- a leaf
    obtain ⟨v, hv, hmin⟩ := (B j).exists_minimal (card_pos.1 (by omega))
    have hvs : v ≠ s := fun h' => by
      obtain ⟨x, hx, hxv⟩ := exists_mem_ne hj v
      exact hxv ((h' ▸ hs.le_top x hx).antisymm (hmin hx (h' ▸ hs.le_top x hx)))
    have hs' : IsSubtree s ((B j).erase v) :=
      ⟨mem_erase.2 ⟨hvs.symm, hs.top_mem⟩, fun x hx => hs.le_top x (mem_of_mem_erase hx),
        fun x hx y hxy hy => mem_erase.2 ⟨fun h' => (mem_erase.1 hx).1
          ((h' ▸ hxy).antisymm (hmin (mem_of_mem_erase hx) (h' ▸ hxy))),
          hs.mem_of_le x (mem_of_mem_erase hx) y hxy hy⟩⟩
    let B' : κ → Finset V := Function.update (Function.update B j ((B j).erase v)) i {v}
    have hB'i : B' i = {v} := Function.update_self ..
    have hB'j : B' j = (B j).erase v := by
      rw [show B' j = Function.update B j ((B j).erase v) j from Function.update_of_ne hij.symm _ _,
        Function.update_self]
    have hB' : ∀ c, c ≠ i → c ≠ j → B' c = B c := fun c h1 h2 => by
      rw [show B' c = Function.update B j ((B j).erase v) c from Function.update_of_ne h1 _ _,
        Function.update_of_ne h2]
    have hmem : ∀ c x, x ∈ B' c ↔ if x = v then c = i else x ∈ B c := fun c x => by
      by_cases hci : c = i
      · subst hci
        rw [hB'i, mem_singleton, hi]
        split_ifs with hx <;> simp [hx]
      by_cases hcj : c = j
      · subst hcj
        rw [hB'j, mem_erase]
        split_ifs with hx <;> simp [hx, hci]
      · rw [hB' c hci hcj]
        split_ifs with hx
        · exact iff_of_false (fun h' => hcj (hB.eq_of_mem h' (hx ▸ hv))) hci
        · rfl
    refine ih B' ⟨fun c c' hcc' => disjoint_left.2 fun x hx hx' => hcc' ?_, fun x => ?_⟩
      (fun c hc => ?_) ?_
    · rw [hmem] at hx hx'
      split_ifs at hx hx' with hxv
      exacts [hx.trans hx'.symm, hB.eq_of_mem hx hx']
    · by_cases hxv : x = v
      · exact ⟨i, (hmem i x).2 (by rw [hxv]; simp)⟩
      · obtain ⟨c, hc⟩ := hB.exists_mem x
        exact ⟨c, (hmem c x).2 (by simpa [hxv] using hc)⟩
    · by_cases hci : c = i
      · subst hci
        rw [hB'i]
        exact ⟨(isSubtree_singleton v).connected_induce hT r, hp1 c v⟩
      by_cases hcj : c = j
      · subst hcj
        rw [hB'j]
        exact ⟨hs'.connected_induce hT r, hp2 c _ _ (erase_subset v _) hpj⟩
      · rw [hB' c hci hcj] at hc ⊢
        exact h c hc
    · have h1 : ({c | B' c = ∅} : Finset κ) = ({c | B c = ∅} : Finset κ).erase i := by
        ext c
        rw [mem_filter, mem_erase, mem_filter]
        by_cases hci : c = i
        · subst hci; simp [hB'i]
        by_cases hcj : c = j
        · subst hcj
          have h1 : (B c).erase v ≠ ∅ := ne_empty_of_mem hs'.top_mem
          have h2 : B c ≠ ∅ := ne_empty_of_mem hv
          simp [hB'j, h1, h2]
        · simp [hB' c hci hcj, hci]
      rw [h1, card_erase_of_mem (mem_filter.2 ⟨mem_univ i, hi⟩), hn, Nat.add_sub_cancel]

end TopComb.TreePartitions
