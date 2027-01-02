module

public import TopComb.TreePartitions.RainbowPartition

/-!
# Packing connected sets in trees

* `exists_connected_packing`: for families `𝓕 1, …, 𝓕 k`, each consisting of at least `k` pairwise
  disjoint connected sets of vertices of a finite tree, the vertices can be partitioned into
  connected sets `A 1, …, A k` such that `A c` contains a member of `𝓕 c`.

The proof cuts off the vertices below a lowest vertex that is the top of a member of a family.

## References

* S. Bouveret, K. Cechlárová, E. Elkind, A. Igarashi, D. Peters, *Fair division of a graph*,
  IJCAI 2017.
* M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, Z. Lonc, P. Rzążewski, *A rainbow partition
  theorem for trees and connected maximin share allocations of chores*, arXiv:2609.38628,
  Proposition 6.4.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.TreePartitions

variable {V : Type*} {κ : Type*}

/-- **Packing subtrees.** -/
theorem IsTreeOrder.exists_packing [PartialOrder V] (hV : IsTreeOrder V) :
    ∀ (n : ℕ) (C : Finset κ), #C = n → C.Nonempty → ∀ (t : V) (U : Finset V), IsSubtree t U →
      ∀ 𝓕 : κ → Finset (Finset V), (∀ c ∈ C, #C ≤ #(𝓕 c)) →
      (∀ c ∈ C, ∀ X ∈ 𝓕 c, X ⊆ U ∧ ∃ s, IsSubtree s X) →
      (∀ c ∈ C, ((𝓕 c : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id) →
      ∃ χ : V → κ, (∀ x ∈ U, χ x ∈ C) ∧ ∀ c ∈ C, (∃ s, IsSubtree s (U.filter fun x => χ x = c)) ∧
        ∃ X ∈ 𝓕 c, X ⊆ U.filter fun x => χ x = c := by
  intro n
  induction n with
  | zero => exact fun C hC hne => absurd (card_eq_zero.1 hC) hne.ne_empty
  | succ n ih =>
    intro C hC hne t U hU 𝓕 hcard hsub hdisj
    -- a lowest top of a member of a family
    let tops : Finset V := U.filter fun v => ∃ c ∈ C, ∃ X ∈ 𝓕 c, IsSubtree v X
    have htops : tops.Nonempty := by
      obtain ⟨c, hc⟩ := hne
      obtain ⟨X, hX⟩ := card_pos.1 ((card_pos.2 ⟨c, hc⟩).trans_le (hcard c hc))
      obtain ⟨hXU, s, hs⟩ := hsub c hc X hX
      exact ⟨s, mem_filter.2 ⟨hXU hs.top_mem, c, hc, X, hX, hs⟩⟩
    obtain ⟨v, hv, hmin⟩ := tops.exists_minimal htops
    obtain ⟨hvU, i, hi, X, hX, hXv⟩ := mem_filter.1 hv
    -- a member that meets the vertices below `v` contains `v`
    have hmeet : ∀ c ∈ C, ∀ Y ∈ 𝓕 c, ∀ x ∈ Y, x ≤ v → v ∈ Y := fun c hc Y hY x hx hxv => by
      obtain ⟨hYU, w, hw⟩ := hsub c hc Y hY
      have hvw : v ≤ w := (hV hxv (hw.le_top x hx)).elim id fun h =>
        hmin (mem_filter.2 ⟨hYU hw.top_mem, c, hc, Y, hY, hw⟩) h
      exact hw.mem_of_le x hx v hxv hvw
    by_cases hn : n = 0
    · -- one family
      obtain ⟨c, rfl⟩ := card_eq_one.1 (by rw [hC, hn])
      refine ⟨fun _ => c, fun _ _ => mem_singleton_self c, fun c' hc' => ?_⟩
      obtain rfl := mem_singleton.1 hc'
      obtain rfl := mem_singleton.1 hi
      rw [filter_true_of_mem fun _ _ => rfl]
      exact ⟨⟨t, hU⟩, X, hX, (hsub _ hi X hX).1⟩
    have hvt : v ≠ t := fun h => by
      obtain ⟨Y, hY, hYX⟩ := exists_mem_ne (by have := hcard i hi; omega : 1 < #(𝓕 i)) X
      obtain ⟨hYU, w, hw⟩ := hsub i hi Y hY
      have := hmeet i hi Y hY w hw.top_mem (h ▸ hU.le_top w (hYU hw.top_mem))
      exact disjoint_left.1 (hdisj i hi hY hX hYX) this hXv.top_mem
    let U' : Finset V := U.filter fun x => ¬ x ≤ v
    have hU' : IsSubtree t U' :=
      ⟨mem_filter.2 ⟨hU.top_mem, fun h => hvt ((hU.le_top v hvU).antisymm h)⟩,
        fun x hx => hU.le_top x (mem_filter.1 hx).1, fun x hx y hxy hy =>
        mem_filter.2 ⟨hU.mem_of_le x (mem_filter.1 hx).1 y hxy hy,
          fun h => (mem_filter.1 hx).2 (hxy.trans h)⟩⟩
    have hC' : #(C.erase i) = n := by rw [card_erase_of_mem hi, hC, Nat.add_sub_cancel]
    have hind := ih (C.erase i) hC' (card_pos.1 (by omega)) t U' hU'
      (fun c => (𝓕 c).filter (· ⊆ U')) (fun c hc => ?_) (fun c hc Y hY => ?_) fun c hc => ?_
    · obtain ⟨χ, hχ, hχ'⟩ := hind
      have hχi : ∀ x ∈ U', χ x ≠ i := fun x hx => ne_of_mem_erase (hχ x hx)
      refine ⟨fun x => if x ≤ v then i else χ x, fun x hx => ?_, fun c hc => ?_⟩
      · dsimp only
        split_ifs with h
        exacts [hi, mem_of_mem_erase (hχ x (mem_filter.2 ⟨hx, h⟩))]
      by_cases hci : c = i
      · subst hci
        have h1 : (U.filter fun x => (if x ≤ v then c else χ x) = c) = U.filter (· ≤ v) := by
          refine filter_congr fun x hx => ?_
          split_ifs with h
          exacts [iff_of_true rfl h, iff_of_false (hχi x (mem_filter.2 ⟨hx, h⟩)) h]
        rw [h1]
        refine ⟨⟨v, mem_filter.2 ⟨hvU, le_rfl⟩, fun x hx => (mem_filter.1 hx).2,
          fun x hx y hxy hy => mem_filter.2 ⟨hU.mem_of_le x (mem_filter.1 hx).1 y hxy
            (hy.trans (hU.le_top v hvU)), hy⟩⟩, X, hX, fun x hx =>
            mem_filter.2 ⟨(hsub _ hi X hX).1 hx, hXv.le_top x hx⟩⟩
      · have h1 : (U.filter fun x => (if x ≤ v then i else χ x) = c) =
            U'.filter fun x => χ x = c := by
          ext x
          simp only [U', mem_filter, and_assoc]
          refine and_congr_right fun _ => ?_
          split_ifs with h
          exacts [iff_of_false (fun h' => hci h'.symm) fun h' => h'.1 h,
            ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩]
        rw [h1]
        obtain ⟨h2, Y, hY, hYs⟩ := hχ' c (mem_erase.2 ⟨hci, hc⟩)
        exact ⟨h2, Y, (mem_filter.1 hY).1, hYs⟩
    · -- at most one member of each family meets the vertices below `v`
      have hc := mem_of_mem_erase hc
      have h1 : #((𝓕 c).filter fun Y => ¬ Y ⊆ U') ≤ 1 := by
        refine card_le_one.2 fun Y hY Z hZ => ?_
        have hvmem : ∀ Y ∈ (𝓕 c).filter fun Y => ¬ Y ⊆ U', v ∈ Y := fun Y hY => by
          obtain ⟨hY, h⟩ := mem_filter.1 hY
          obtain ⟨x, hx, hxU'⟩ := not_subset.1 h
          refine hmeet c hc Y hY x hx (by_contra fun h' => hxU' ?_)
          exact mem_filter.2 ⟨(hsub c hc Y hY).1 hx, h'⟩
        by_contra hYZ
        exact disjoint_left.1 (hdisj c hc (mem_filter.1 hY).1 (mem_filter.1 hZ).1 hYZ)
          (hvmem Y hY) (hvmem Z hZ)
      have h2 := card_filter_add_card_filter_not (s := 𝓕 c) (· ⊆ U')
      have h3 := hcard c hc
      omega
    · obtain ⟨h1, h2⟩ := mem_filter.1 hY
      exact ⟨h2, (hsub c (mem_of_mem_erase hc) Y h1).2⟩
    · exact (hdisj c (mem_of_mem_erase hc)).subset (by exact_mod_cast filter_subset _ _)

variable [Fintype V] {T : SimpleGraph V} [Fintype κ] [Nonempty κ]

/-- **Packing connected sets in trees.** For families of at least `k` pairwise disjoint connected
sets, one for each of `k` indices, the vertices of the tree can be partitioned into connected sets
that contain members of the corresponding families. -/
theorem exists_connected_packing (hT : T.IsTree) (𝓕 : κ → Finset (Finset V))
    (hcard : ∀ c, Fintype.card κ ≤ #(𝓕 c))
    (hconn : ∀ c, ∀ X ∈ 𝓕 c, (T.induce (X : Set V)).Connected)
    (hdisj : ∀ c, ((𝓕 c : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id) :
    ∃ A : κ → Finset V, IsAllocation A ∧ ∀ c, (T.induce (A c : Set V)).Connected ∧
      ∃ X ∈ 𝓕 c, X ⊆ A c := by
  obtain ⟨r⟩ := hT.connected.nonempty
  let _ := treeOrder hT r
  obtain ⟨χ, -, hχ⟩ := (isTreeOrder_treeOrder hT r).exists_packing _ (univ : Finset κ) rfl
    univ_nonempty r univ
    ⟨mem_univ r, fun x _ => le_root_treeOrder hT r x, fun _ _ _ _ _ => mem_univ _⟩ 𝓕
    (fun c _ => by rw [card_univ]; exact hcard c)
    (fun c _ X hX => ⟨subset_univ X, exists_isSubtree hT r (hconn c X hX)⟩) fun c _ => hdisj c
  refine ⟨_, isAllocation_fibres χ, fun c => ?_⟩
  obtain ⟨⟨s, hs⟩, h⟩ := hχ c (mem_univ c)
  exact ⟨hs.connected_induce hT r, h⟩

end TopComb.TreePartitions
