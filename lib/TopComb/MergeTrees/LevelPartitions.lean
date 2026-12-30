module

public import TopComb.MergeTrees.PartitionChains
public import TopComb.MergeTrees.Tree
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

/-!
# The partitions of the leaves of a merge tree at each height

Read from the leaves upwards, a merge tree merges two components of its sublevel set at each
internal node. For a tree whose leaves are at the heights `0, …, n` and a height `c` at least `n`,
`HTree.blocksAt n c t` is the set of leaf sets (labelled by `Fin (n + 1)`) of the components of the
sublevel set `{h ≤ c}`. This is the map from merge trees to chains of partitions in the proof of
J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari, B. Mallery, *From trees to barcodes and back
again II*, arXiv:2107.11212, Theorem 3.19.

* `HTree.blocksAt`, `HTree.existsUnique_mem_blocksAt`: the blocks partition the leaves;
  `HTree.card_blocksAt`: there are `#leaves - #{nodes ≤ c}` of them; `HTree.blocksAt_mono`: they
  coarsen as `c` grows; `HTree.Iso.blocksAt_eq`: isomorphic trees have equal blocks.
* `HTree.iso_of_blocksAt_eq`: a tree with distinct heights and leaves in `{0, …, n}` is determined
  up to isomorphism by its blocks at all heights.
* `HTree.IsStandard n t`: the tree is in standard form ([CDGHKM] Definition 3.16): its leaves are
  at the heights `0, …, n` and its internal nodes at `n + 1, …, 2n`.
* `HTree.chain`, `HTree.isCoverSeq_chain`: the partitions at the heights `n, n + 1, …, 2n` of a
  standard tree form a maximal chain `⊥ = P_0 ⋖ P_1 ⋖ ⋯ ⋖ P_n = ⊤` of the lattice of partitions of
  `{0, …, n}`; `HTree.iso_of_chain_eq`: standard trees with the same chain are isomorphic.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.MergeTrees

namespace HTree

variable {n : ℕ} {c d : ℝ} {s t : HTree}

/-! ### Leaf labels -/

/-- The labels `i : Fin (n + 1)` of the leaves at height `i`. -/
def leafSet (n : ℕ) (t : HTree) : Finset (Fin (n + 1)) := {i | (i : ℝ) ∈ t.leaves}

lemma mem_leafSet {i : Fin (n + 1)} : i ∈ leafSet n t ↔ (i : ℝ) ∈ t.leaves := by
  simp [leafSet]

lemma leafSet_node (h : ℝ) (l r : HTree) :
    leafSet n (node h l r) = leafSet n l ∪ leafSet n r := by
  ext i
  simp [mem_leafSet, leaves]

/-- The leaves have distinct heights in `{0, …, n}`. -/
def LeafLabelled (n : ℕ) (t : HTree) : Prop :=
  t.leaves.Nodup ∧ ∀ x ∈ t.leaves, ∃ i : Fin (n + 1), (i : ℝ) = x

lemma LeafLabelled.left {h : ℝ} {l r : HTree} (ht : LeafLabelled n (node h l r)) :
    LeafLabelled n l :=
  ⟨(Multiset.nodup_add.1 ht.1).1, fun x hx => ht.2 x (by simp [leaves, hx])⟩

lemma LeafLabelled.right {h : ℝ} {l r : HTree} (ht : LeafLabelled n (node h l r)) :
    LeafLabelled n r :=
  ⟨(Multiset.nodup_add.1 ht.1).2.1, fun x hx => ht.2 x (by simp [leaves, hx])⟩

lemma leafSet_nonempty (ht : LeafLabelled n t) : (leafSet n t).Nonempty := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero t.leaves_ne_zero
  obtain ⟨i, rfl⟩ := ht.2 x hx
  exact ⟨i, mem_leafSet.2 hx⟩

lemma disjoint_leafSet {h : ℝ} {l r : HTree} (ht : (node h l r).leaves.Nodup) :
    Disjoint (leafSet n l) (leafSet n r) := by
  rw [Finset.disjoint_left]
  intro i hl hr
  exact Multiset.disjoint_left.1 (Multiset.nodup_add.1 ht).2.2 (mem_leafSet.1 hl)
    (mem_leafSet.1 hr)

/-! ### Blocks -/

/-- The leaf sets of the components of the sublevel set `{h ≤ c}` (for `c` at least the heights of
the leaves): the subtrees with top at height at most `c` that are maximal with this property. -/
def blocksAt (n : ℕ) (c : ℝ) : HTree → Finset (Finset (Fin (n + 1)))
  | leaf b => {leafSet n (leaf b)}
  | node h l r => if h ≤ c then {leafSet n (node h l r)} else blocksAt n c l ∪ blocksAt n c r

lemma blocksAt_node_of_lt {h : ℝ} {l r : HTree} (hc : c < h) :
    blocksAt n c (node h l r) = blocksAt n c l ∪ blocksAt n c r := by
  simp [blocksAt, not_le.2 hc]

lemma blocksAt_of_height_le (hc : t.height ≤ c) : blocksAt n c t = {leafSet n t} := by
  cases t with
  | leaf b => rfl
  | node h l r => simp [blocksAt, show h ≤ c from hc]

lemma subset_of_mem_blocksAt {B : Finset (Fin (n + 1))} :
    ∀ {t : HTree}, B ∈ blocksAt n c t → B ⊆ leafSet n t
  | leaf b, hB => by simp only [blocksAt, mem_singleton] at hB; exact hB.le
  | node h l r, hB => by
    by_cases hc : h ≤ c
    · simp only [blocksAt, hc, ite_true, mem_singleton] at hB
      exact hB.le
    · rw [blocksAt_node_of_lt (not_le.1 hc), mem_union] at hB
      rw [leafSet_node]
      rcases hB with hB | hB
      · exact (subset_of_mem_blocksAt hB).trans subset_union_left
      · exact (subset_of_mem_blocksAt hB).trans subset_union_right

lemma nonempty_of_mem_blocksAt {B : Finset (Fin (n + 1))} :
    ∀ {t : HTree}, LeafLabelled n t → B ∈ blocksAt n c t → B.Nonempty
  | leaf b, ht, hB => by
    simp only [blocksAt, mem_singleton] at hB
    exact hB ▸ leafSet_nonempty ht
  | node h l r, ht, hB => by
    by_cases hc : h ≤ c
    · simp only [blocksAt, hc, ite_true, mem_singleton] at hB
      exact hB ▸ leafSet_nonempty ht
    · rw [blocksAt_node_of_lt (not_le.1 hc), mem_union] at hB
      rcases hB with hB | hB
      · exact nonempty_of_mem_blocksAt ht.left hB
      · exact nonempty_of_mem_blocksAt ht.right hB

lemma existsUnique_mem_blocksAt {x : Fin (n + 1)} :
    ∀ {t : HTree}, LeafLabelled n t → x ∈ leafSet n t → ∃! B, B ∈ blocksAt n c t ∧ x ∈ B
  | leaf b, _, hx => ⟨_, ⟨mem_singleton_self _, hx⟩, fun B hB => by
      simpa [blocksAt] using hB.1⟩
  | node h l r, ht, hx => by
    by_cases hc : h ≤ c
    · simp only [blocksAt, hc, ite_true, mem_singleton]
      exact ⟨_, ⟨rfl, hx⟩, fun B hB => hB.1⟩
    rw [blocksAt_node_of_lt (not_le.1 hc)]
    have hdis := disjoint_leafSet (n := n) ht.1
    rw [leafSet_node, mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨B, ⟨hB, hxB⟩, huniq⟩ := existsUnique_mem_blocksAt ht.left hx
      refine ⟨B, ⟨mem_union_left _ hB, hxB⟩, fun B' hB' => ?_⟩
      rcases mem_union.1 hB'.1 with h1 | h1
      · exact huniq B' ⟨h1, hB'.2⟩
      · exact (Finset.disjoint_left.1 hdis hx (subset_of_mem_blocksAt h1 hB'.2)).elim
    · obtain ⟨B, ⟨hB, hxB⟩, huniq⟩ := existsUnique_mem_blocksAt ht.right hx
      refine ⟨B, ⟨mem_union_right _ hB, hxB⟩, fun B' hB' => ?_⟩
      rcases mem_union.1 hB'.1 with h1 | h1
      · exact (Finset.disjoint_left.1 hdis (subset_of_mem_blocksAt h1 hB'.2) hx).elim
      · exact huniq B' ⟨h1, hB'.2⟩

lemma exists_mem_blocksAt (ht : LeafLabelled n t) : ∃ B, B ∈ blocksAt n c t := by
  obtain ⟨x, hx⟩ := leafSet_nonempty ht
  obtain ⟨B, hB, -⟩ := existsUnique_mem_blocksAt (c := c) ht hx
  exact ⟨B, hB.1⟩

lemma disjoint_blocksAt {h : ℝ} {l r : HTree} (ht : LeafLabelled n (node h l r)) :
    Disjoint (blocksAt n c l) (blocksAt n c r) := by
  rw [Finset.disjoint_left]
  intro B hl hr
  obtain ⟨x, hx⟩ := nonempty_of_mem_blocksAt ht.left hl
  exact Finset.disjoint_left.1 (disjoint_leafSet (n := n) ht.1) (subset_of_mem_blocksAt hl hx)
    (subset_of_mem_blocksAt hr hx)

lemma card_nodes_add_one : ∀ t : HTree, Multiset.card t.nodes + 1 = Multiset.card t.leaves
  | leaf _ => rfl
  | node h l r => by
    simp only [nodes, leaves, Multiset.card_cons, Multiset.card_add]
    have := card_nodes_add_one l
    have := card_nodes_add_one r
    omega

lemma le_height_of_mem_nodes' : ∀ {t : HTree}, t.Increasing → ∀ x ∈ t.nodes, x ≤ t.height
  | leaf _, _, x, hx => by simp [nodes] at hx
  | node h l r, ⟨hl, hr, hl', hr'⟩, x, hx => by
    simp only [nodes, Multiset.mem_cons, Multiset.mem_add] at hx
    rcases hx with rfl | hx | hx
    · exact le_rfl
    · exact (le_height_of_mem_nodes' hl' x hx).trans hl
    · exact (le_height_of_mem_nodes' hr' x hx).trans hr

/-- The number of blocks at height `c` is the number of leaves minus the number of internal nodes
at height at most `c`. -/
theorem card_blocksAt : ∀ {t : HTree}, t.Increasing → LeafLabelled n t →
    #(blocksAt n c t) + Multiset.card (t.nodes.filter (· ≤ c)) = Multiset.card t.leaves
  | leaf _, _, _ => rfl
  | node h l r, hi, ht => by
    by_cases hc : h ≤ c
    · simp only [blocksAt, hc, ite_true, card_singleton]
      rw [Multiset.filter_eq_self.2 fun x hx =>
        (le_height_of_mem_nodes' (t := node h l r) hi x hx).trans hc]
      have := card_nodes_add_one (node h l r)
      omega
    · rw [blocksAt_node_of_lt (not_le.1 hc), card_union_of_disjoint (disjoint_blocksAt ht)]
      simp only [nodes, leaves]
      rw [Multiset.filter_cons_of_neg (p := fun x => x ≤ c) _ hc, Multiset.filter_add,
        Multiset.card_add, Multiset.card_add]
      have := card_blocksAt hi.2.2.1 ht.left
      have := card_blocksAt hi.2.2.2 ht.right
      omega

/-- The blocks coarsen as the height grows. -/
lemma blocksAt_mono (hcd : c ≤ d) {B : Finset (Fin (n + 1))} :
    ∀ {t : HTree}, B ∈ blocksAt n c t → ∃ B' ∈ blocksAt n d t, B ⊆ B'
  | leaf b, hB => ⟨B, hB, le_rfl⟩
  | node h l r, hB => by
    by_cases hc : h ≤ c
    · simp only [blocksAt, hc, ite_true, hc.trans hcd] at hB ⊢
      exact ⟨B, hB, le_rfl⟩
    rw [blocksAt_node_of_lt (not_le.1 hc), mem_union] at hB
    by_cases hd : h ≤ d
    · simp only [blocksAt, hd, ite_true, mem_singleton, exists_eq_left, leafSet_node]
      rcases hB with hB | hB
      · exact (subset_of_mem_blocksAt hB).trans subset_union_left
      · exact (subset_of_mem_blocksAt hB).trans subset_union_right
    rw [blocksAt_node_of_lt (not_le.1 hd)]
    rcases hB with hB | hB
    · obtain ⟨B', hB', hBB'⟩ := blocksAt_mono hcd hB
      exact ⟨B', mem_union_left _ hB', hBB'⟩
    · obtain ⟨B', hB', hBB'⟩ := blocksAt_mono hcd hB
      exact ⟨B', mem_union_right _ hB', hBB'⟩

/-- The blocks depend only on which internal nodes lie below the height. -/
lemma blocksAt_congr : ∀ {t : HTree}, (∀ x ∈ t.nodes, x ≤ c ↔ x ≤ d) →
    blocksAt n c t = blocksAt n d t
  | leaf _, _ => rfl
  | node h l r, H => by
    have hh := H h (by simp [nodes])
    have hl : blocksAt n c l = blocksAt n d l :=
      blocksAt_congr fun x hx => H x (by simp [nodes, hx])
    have hr : blocksAt n c r = blocksAt n d r :=
      blocksAt_congr fun x hx => H x (by simp [nodes, hx])
    simp only [blocksAt, hh, hl, hr]

lemma leafSet_eq_of_leaves_eq (h : s.leaves = t.leaves) : leafSet n s = leafSet n t := by
  ext i
  rw [mem_leafSet, mem_leafSet, h]

/-- Isomorphic trees have the same blocks. -/
theorem Iso.blocksAt_eq (h : Iso s t) : blocksAt n c s = blocksAt n c t := by
  induction h with
  | leaf b => rfl
  | node h1 h2 ihl ihr =>
    simp only [blocksAt, ihl, ihr, leafSet_eq_of_leaves_eq (Iso.node h1 h2).leaves_eq]
  | swap h1 h2 ihl ihr =>
    simp only [blocksAt, ihl, ihr, leafSet_eq_of_leaves_eq (Iso.swap h1 h2).leaves_eq,
      union_comm]

/-! ### Trees are determined by their blocks -/

/-- All heights of leaves and internal nodes are distinct. -/
def Distinct (t : HTree) : Prop := (t.leaves + t.nodes).Nodup

lemma distinct_node_iff {h : ℝ} {l r : HTree} :
    Distinct (node h l r) ↔ h ∉ (l.leaves + l.nodes) + (r.leaves + r.nodes) ∧
      ((l.leaves + l.nodes) + (r.leaves + r.nodes)).Nodup := by
  have : (node h l r).leaves + (node h l r).nodes =
      h ::ₘ ((l.leaves + l.nodes) + (r.leaves + r.nodes)) := by
    simp only [leaves, nodes, ← Multiset.singleton_add]
    abel
  rw [Distinct, this, Multiset.nodup_cons]

lemma Distinct.left {h : ℝ} {l r : HTree} (ht : Distinct (node h l r)) : Distinct l :=
  (Multiset.nodup_add.1 (distinct_node_iff.1 ht).2).1

lemma Distinct.right {h : ℝ} {l r : HTree} (ht : Distinct (node h l r)) : Distinct r :=
  (Multiset.nodup_add.1 (distinct_node_iff.1 ht).2).2.1

lemma height_mem : ∀ t : HTree, t.height ∈ t.leaves + t.nodes
  | leaf b => by simp [height, leaves]
  | node h l r => by simp [height, nodes]

lemma Distinct.height_left_ne {h : ℝ} {l r : HTree} (ht : Distinct (node h l r)) :
    l.height ≠ h := fun he =>
  (distinct_node_iff.1 ht).1 (he ▸ Multiset.mem_add.2 (Or.inl (height_mem l)))

lemma Distinct.height_right_ne {h : ℝ} {l r : HTree} (ht : Distinct (node h l r)) :
    r.height ≠ h := fun he =>
  (distinct_node_iff.1 ht).1 (he ▸ Multiset.mem_add.2 (Or.inr (height_mem r)))

lemma two_le_card_blocksAt {h : ℝ} {l r : HTree} (ht : LeafLabelled n (node h l r))
    (hc : c < h) : 2 ≤ #(blocksAt n c (node h l r)) := by
  rw [blocksAt_node_of_lt hc, card_union_of_disjoint (disjoint_blocksAt ht)]
  obtain ⟨B, hB⟩ := exists_mem_blocksAt (c := c) ht.left
  obtain ⟨B', hB'⟩ := exists_mem_blocksAt (c := c) ht.right
  have := card_pos.2 ⟨B, hB⟩
  have := card_pos.2 ⟨B', hB'⟩
  omega

lemma blocksAt_left_eq_filter {h : ℝ} {l r : HTree} (ht : LeafLabelled n (node h l r))
    (hc : c < h) :
    blocksAt n c l = (blocksAt n c (node h l r)).filter (· ⊆ leafSet n l) := by
  rw [blocksAt_node_of_lt hc, filter_union, filter_true_of_mem fun B hB =>
    subset_of_mem_blocksAt hB, filter_false_of_mem fun B hB hBl => ?_, union_empty]
  obtain ⟨x, hx⟩ := nonempty_of_mem_blocksAt ht.right hB
  exact Finset.disjoint_left.1 (disjoint_leafSet (n := n) ht.1) (hBl hx)
    (subset_of_mem_blocksAt hB hx)

lemma blocksAt_right_eq_filter {h : ℝ} {l r : HTree} (ht : LeafLabelled n (node h l r))
    (hc : c < h) :
    blocksAt n c r = (blocksAt n c (node h l r)).filter (· ⊆ leafSet n r) := by
  rw [blocksAt_node_of_lt hc, filter_union, filter_true_of_mem (s := blocksAt n c r) fun B hB =>
    subset_of_mem_blocksAt hB, filter_false_of_mem fun B hB hBr => ?_, empty_union]
  obtain ⟨x, hx⟩ := nonempty_of_mem_blocksAt ht.left hB
  exact Finset.disjoint_left.1 (disjoint_leafSet (n := n) ht.1) (subset_of_mem_blocksAt hB hx)
    (hBr hx)

lemma eq_or_eq_of_pair_eq {β : Type*} [DecidableEq β] {a b a' b' : β} (hab : a ≠ b)
    (h : ({a, b} : Finset β) = {a', b'}) : (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  have ha : a ∈ ({a', b'} : Finset β) := h ▸ mem_insert_self _ _
  have hb : b ∈ ({a', b'} : Finset β) := h ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.trans hb.symm) hab
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exact absurd (ha.trans hb.symm) hab

/-- A tree with distinct heights and leaves in `{0, …, n}` is determined up to isomorphism by its
blocks at all heights. -/
theorem iso_of_blocksAt_eq : ∀ {s t : HTree}, s.Increasing → t.Increasing → Distinct s →
    Distinct t → LeafLabelled n s → LeafLabelled n t →
    (∀ c, blocksAt n c s = blocksAt n c t) → Iso s t
  | leaf b, leaf b', _, _, _, _, hs, _, H => by
    have h0 := H 0
    simp only [blocksAt, singleton_inj] at h0
    obtain ⟨i, rfl⟩ := hs.2 b (by simp [leaves])
    have hi : i ∈ leafSet n (leaf b') := h0 ▸ mem_leafSet.2 (by simp [leaves])
    rw [mem_leafSet] at hi
    simp only [leaves, Multiset.mem_singleton] at hi
    rw [hi]
  | leaf b, node h' l' r', _, _, _, _, _, ht, H => by
    have h2 := two_le_card_blocksAt (c := h' - 1) ht (by linarith)
    rw [← H (h' - 1)] at h2
    simp [blocksAt] at h2
  | node h l r, leaf b', _, _, _, _, hs, _, H => by
    have h2 := two_le_card_blocksAt (c := h - 1) hs (by linarith)
    rw [H (h - 1)] at h2
    simp [blocksAt] at h2
  | node h l r, node h' l' r', hi, hi', hd, hd', hs, ht, H => by
    have hh : h = h' := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h2 := two_le_card_blocksAt (c := h) ht hlt
        rw [← H h, blocksAt_of_height_le (t := node h l r) (c := h) le_rfl, card_singleton] at h2
        omega
      · have h2 := two_le_card_blocksAt (c := h') hs hlt
        rw [H h', blocksAt_of_height_le (t := node h' l' r') (c := h') le_rfl, card_singleton] at h2
        omega
    subst hh
    have hl := lt_of_le_of_ne hi.1 hd.height_left_ne
    have hr := lt_of_le_of_ne hi.2.1 hd.height_right_ne
    have hl' := lt_of_le_of_ne hi'.1 hd'.height_left_ne
    have hr' := lt_of_le_of_ne hi'.2.1 hd'.height_right_ne
    let c₀ := max (max l.height r.height) (max l'.height r'.height)
    have hc₀ : c₀ < h := max_lt (max_lt hl hr) (max_lt hl' hr')
    have hpair : ({leafSet n l, leafSet n r} : Finset _) = {leafSet n l', leafSet n r'} := by
      have := H c₀
      rwa [blocksAt_node_of_lt hc₀, blocksAt_node_of_lt hc₀,
        blocksAt_of_height_le (t := l) (by simp [c₀]),
        blocksAt_of_height_le (t := r) (by simp [c₀]),
        blocksAt_of_height_le (t := l') (by simp [c₀]),
        blocksAt_of_height_le (t := r') (by simp [c₀]), ← insert_eq, ← insert_eq] at this
    have hne : leafSet n l ≠ leafSet n r := fun he => by
      obtain ⟨x, hx⟩ := leafSet_nonempty hs.left
      exact Finset.disjoint_left.1 (disjoint_leafSet hs.1) hx (he ▸ hx)
    have child : ∀ u u' : HTree, u.height < h → u'.height < h →
        (∀ c < h, blocksAt n c u = (blocksAt n c (node h l r)).filter (· ⊆ leafSet n u)) →
        (∀ c < h, blocksAt n c u' = (blocksAt n c (node h l' r')).filter (· ⊆ leafSet n u')) →
        leafSet n u = leafSet n u' → ∀ c, blocksAt n c u = blocksAt n c u' := by
      intro u u' hu hu' Hu Hu' hL c
      by_cases hc : c < h
      · rw [Hu c hc, Hu' c hc, H c, hL]
      · rw [blocksAt_of_height_le (hu.le.trans (not_lt.1 hc)),
          blocksAt_of_height_le (hu'.le.trans (not_lt.1 hc)), hL]
    rcases eq_or_eq_of_pair_eq hne hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Iso.node
        (iso_of_blocksAt_eq hi.2.2.1 hi'.2.2.1 hd.left hd'.left hs.left ht.left
          (child l l' hl hl' (fun c hc => blocksAt_left_eq_filter hs hc)
            (fun c hc => blocksAt_left_eq_filter ht hc) h1))
        (iso_of_blocksAt_eq hi.2.2.2 hi'.2.2.2 hd.right hd'.right hs.right ht.right
          (child r r' hr hr' (fun c hc => blocksAt_right_eq_filter hs hc)
            (fun c hc => blocksAt_right_eq_filter ht hc) h2))
    · exact Iso.swap
        (iso_of_blocksAt_eq hi.2.2.1 hi'.2.2.2 hd.left hd'.right hs.left ht.right
          (child l r' hl hr' (fun c hc => blocksAt_left_eq_filter hs hc)
            (fun c hc => blocksAt_right_eq_filter ht hc) h1))
        (iso_of_blocksAt_eq hi.2.2.2 hi'.2.2.1 hd.right hd'.left hs.right ht.left
          (child r l' hr hl' (fun c hc => blocksAt_right_eq_filter hs hc)
            (fun c hc => blocksAt_left_eq_filter ht hc) h2))

/-! ### Standard trees and their chains of partitions -/

/-- A merge tree is in standard form ([CDGHKM] Definition 3.16, arXiv:2107.11212) if its leaves
are at the heights `0, 1, …, n` and its internal nodes (other than the root) at the heights
`n + 1, …, 2n`, each height taken once. -/
def IsStandard (n : ℕ) (t : HTree) : Prop :=
  t.Increasing ∧ t.leaves = (Multiset.range (n + 1)).map (fun i : ℕ => (i : ℝ)) ∧
    t.nodes = (Multiset.range n).map (fun k : ℕ => ((n + 1 + k : ℕ) : ℝ))

lemma IsStandard.leafLabelled (ht : IsStandard n t) : LeafLabelled n t := by
  refine ⟨?_, fun x hx => ?_⟩
  · rw [ht.2.1]
    exact (Multiset.nodup_range _).map Nat.cast_injective
  · rw [ht.2.1, Multiset.mem_map] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    exact ⟨⟨k, Multiset.mem_range.1 hk⟩, rfl⟩

lemma IsStandard.leafSet_eq (ht : IsStandard n t) : leafSet n t = univ :=
  eq_univ_of_forall fun i => mem_leafSet.2 (by
    rw [ht.2.1]
    exact Multiset.mem_map.2 ⟨i, Multiset.mem_range.2 i.isLt, rfl⟩)

lemma IsStandard.distinct (ht : IsStandard n t) : Distinct t := by
  rw [Distinct, ht.2.1, ht.2.2, Multiset.nodup_add]
  refine ⟨(Multiset.nodup_range _).map Nat.cast_injective,
    (Multiset.nodup_range _).map fun a b h => by simpa using h, ?_⟩
  rw [Multiset.disjoint_left]
  intro x hx hx'
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨k, -, hk⟩ := Multiset.mem_map.1 hx'
  rw [Multiset.mem_range] at hi
  have := Nat.cast_injective (R := ℝ) hk
  omega

lemma IsStandard.card_filter_nodes (ht : IsStandard n t) {k : ℕ} (hk : k ≤ n) :
    Multiset.card (t.nodes.filter (· ≤ ((n + k : ℕ) : ℝ))) = k := by
  rw [ht.2.2, Multiset.filter_map, Multiset.card_map]
  have h1 : (Multiset.range n).filter ((· ≤ ((n + k : ℕ) : ℝ)) ∘
      fun j : ℕ => ((n + 1 + j : ℕ) : ℝ)) = (Finset.range k).val := by
    rw [← Finset.range_val, ← Finset.filter_val]
    congr 1
    ext j
    simp only [mem_filter, mem_range, Function.comp, Nat.cast_le]
    omega
  rw [h1, Finset.card_val, card_range]

/-- The blocks of a standard tree at a height `c` are those at the integer height
`n + min n ⌊c - n⌋₊`. -/
lemma IsStandard.blocksAt_eq (ht : IsStandard n t) (c : ℝ) :
    blocksAt n c t = blocksAt n ((n + min n ⌊c - n⌋₊ : ℕ) : ℝ) t := by
  refine blocksAt_congr fun x hx => ?_
  rw [ht.2.2, Multiset.mem_map] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  rw [Multiset.mem_range] at hj
  rw [Nat.cast_le]
  have h1 : ((n + 1 + j : ℕ) : ℝ) ≤ c ↔ ((j + 1 : ℕ) : ℝ) ≤ c - n := by
    push_cast
    constructor <;> intro <;> linarith
  rw [h1, ← Nat.le_floor_iff' (by omega)]
  omega

/-- The partition of `{0, …, n}` by the blocks at height `c` of a tree with leaves `0, …, n`. -/
def levelPartition (t : HTree) (ht : LeafLabelled n t) (hU : leafSet n t = univ) (c : ℝ) :
    Finpartition (univ : Finset (Fin (n + 1))) :=
  Finpartition.ofExistsUnique (blocksAt n c t) (fun _ _ => subset_univ _)
    (fun _ _ => existsUnique_mem_blocksAt ht (hU ▸ mem_univ _))
    (fun h0 => by
      obtain ⟨x, hx⟩ := nonempty_of_mem_blocksAt ht h0
      simp at hx)

@[simp] lemma levelPartition_parts (t : HTree) (ht : LeafLabelled n t)
    (hU : leafSet n t = univ) (c : ℝ) : (levelPartition t ht hU c).parts = blocksAt n c t :=
  rfl

/-- The chain of partitions of a standard tree: the blocks at the heights `n, n + 1, …, 2n`. -/
def chain (t : HTree) (ht : IsStandard n t) (k : Fin (n + 1)) :
    Finpartition (univ : Finset (Fin (n + 1))) :=
  levelPartition t ht.leafLabelled ht.leafSet_eq ((n + k : ℕ) : ℝ)

lemma card_parts_chain (ht : IsStandard n t) (k : Fin (n + 1)) :
    #(chain t ht k).parts = n + 1 - k := by
  have := card_blocksAt (c := ((n + k : ℕ) : ℝ)) ht.1 ht.leafLabelled
  rw [ht.card_filter_nodes (by omega), ht.2.1, Multiset.card_map, Multiset.card_range] at this
  simp only [chain, levelPartition_parts]
  omega

lemma eq_bot_of_card_parts {α : Type*} [DecidableEq α] {s : Finset α} (P : Finpartition s)
    (h : #P.parts = #s) : P = ⊥ := by
  by_contra hne
  have := card_parts_lt_of_lt (bot_lt_iff_ne_bot.2 hne)
  rw [Finpartition.card_bot] at this
  omega

/-- The chain of partitions of a standard tree is a maximal chain
`⊥ = P_0 ⋖ P_1 ⋖ ⋯ ⋖ P_n = ⊤` ([CDGHKM] proof of Theorem 3.19, arXiv:2107.11212). -/
theorem isCoverSeq_chain (ht : IsStandard n t) : IsCoverSeq ⊥ (chain t ht) := by
  refine ⟨eq_bot_of_card_parts _ ?_, (eq_top_iff_card_parts univ_nonempty _).2 ?_, fun k => ?_⟩
  · rw [card_parts_chain, card_univ, Fintype.card_fin]
    simp
  · rw [card_parts_chain]
    simp
  · refine covBy_iff.2 ⟨fun B hB => blocksAt_mono ?_ hB, ?_⟩
    · simp only [Fin.val_castSucc, Fin.val_succ]
      exact_mod_cast (by omega : n + k ≤ n + (k + 1))
    · rw [card_parts_chain, card_parts_chain]
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega

/-- Standard trees with the same chain of partitions are isomorphic. -/
theorem iso_of_chain_eq {s t : HTree} (hs : IsStandard n s) (ht : IsStandard n t)
    (h : chain s hs = chain t ht) : Iso s t := by
  refine iso_of_blocksAt_eq hs.1 ht.1 hs.distinct ht.distinct hs.leafLabelled ht.leafLabelled
    fun c => ?_
  rw [hs.blocksAt_eq, ht.blocksAt_eq]
  have := congrArg Finpartition.parts (congrFun h ⟨min n ⌊c - n⌋₊, by omega⟩)
  simpa [chain] using this

end HTree

end TopComb.MergeTrees
