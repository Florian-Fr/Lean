module

public import TopComb.MergeTrees.Combinatorial
public import TopComb.MergeTrees.LevelPartitions
public import TopComb.MergeTrees.RealizationLaw

/-!
# Merge trees in standard form and maximal chains of partitions

J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari, B. Mallery, *From trees to barcodes and back
again II*, arXiv:2107.11212 ([CDGHKM]), Theorem 3.19: combinatorial equivalence classes of merge
trees with `n + 1` leaves correspond to the maximal chains of the lattice of partitions of
`{0, …, n}`, and there are `(n + 1)! n! / 2^n` of them. Every class has a representative in
standard form (Definition 3.16), with leaves at the heights `0, …, n` and internal nodes at the
heights `n + 1, …, 2n`; this file proves the correspondence for these representatives.

* `standardMergeTreeEquivFlag n`: merge trees in standard form with `n + 1` leaves, up to
  isomorphism, are in bijection with the maximal chains (`Flag`s) of the lattice of partitions
  `Finpartition (univ : Finset (Fin (n + 1)))`. A tree is sent to its partitions of the leaves into
  the components of the sublevel sets at the heights `n, n + 1, …, 2n` (`HTree.chain`); the
  inverse builds the tree from the leaves upwards, joining the two merged blocks at height
  `n + 1 + k` at step `k` (`treeOf`).
* `card_standardMergeTree`: their number is `(n + 1)! n! / 2^n`.
* `StandardMergeTree.isGeneric`: trees in standard form are generic.

A combinatorial class is represented by `MergeTree.combType` ([CDGHKM] Definition 2.6 and
Remark 2.7: leaves and internal nodes replaced by their ranks; `MergeTree.combEquiv_mk_iff`
shows that equal types mean combinatorial equivalence as printed). The classes of generic merge
trees with `n + 1` leaves form `combClasses n`.

* `standardEquivCombClasses n`: every class has exactly one representative in standard form.
* `combClassesEquivFlag n`: Theorem 3.19, the bijection of the classes with the maximal chains.
* `card_combClasses`: their number is `(n + 1)! n! / 2^n`, and `card_combClasses_eq_sum` the sum
  of the realization numbers `∑_σ ∏ l_i(σ)`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Nat

namespace TopComb.MergeTrees

variable {n : ℕ}

/-! ### Two facts about partitions -/

lemma filter_subset_eq_singleton {α : Type*} [DecidableEq α] {s : Finset α}
    (P : Finpartition s) {B : Finset α} (hB : B ∈ P.parts) : P.parts.filter (· ⊆ B) = {B} := by
  ext C
  simp only [mem_filter, mem_singleton]
  refine ⟨fun ⟨hC, hCB⟩ => ?_, fun h => by subst h; exact ⟨hB, subset_refl _⟩⟩
  obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hC
  exact P.eq_of_mem_parts hC hB hx (hCB hx)

/-- A part of `Q` that is not a part of `P ⋖ Q` is the union of two parts of `P`. -/
lemma exists_pair_of_covBy_of_notMem {α : Type*} [DecidableEq α] {s : Finset α}
    {P Q : Finpartition s} (hPQ : P ⋖ Q) {B : Finset α} (hB : B ∈ Q.parts) (hBP : B ∉ P.parts) :
    ∃ a ∈ P.parts, ∃ b ∈ P.parts, a ≠ b ∧ B = a ∪ b := by
  obtain ⟨t, ht, rfl⟩ := exists_merge_of_covBy hPQ
  rw [mem_powersetCard] at ht
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 ht.2
  rw [merge_parts P ht.1 ⟨a, by simp⟩, mem_insert] at hB
  rcases hB with rfl | hB
  · exact ⟨a, ht.1 (by simp), b, ht.1 (by simp), hab, by simp [sup_insert]⟩
  · exact (hBP (mem_sdiff.1 hB).1).elim

lemma part_split {α : Type*} [DecidableEq α] {s : Finset α} (P : Finpartition s)
    {a b : Finset α} (ha : a ∈ P.parts) (hb : b ∈ P.parts) (hab : a ≠ b) {x : α}
    (hx : x ∈ a ∪ b) :
    P.part x ∈ P.parts ∧ (a ∪ b) \ P.part x ∈ P.parts ∧ P.part x ⊆ a ∪ b := by
  have hdis : Disjoint a b := P.disjoint ha hb hab
  rcases mem_union.1 hx with hx | hx
  · rw [P.part_eq_of_mem ha hx, union_sdiff_left, sdiff_eq_self_of_disjoint hdis.symm]
    exact ⟨ha, hb, subset_union_left⟩
  · rw [P.part_eq_of_mem hb hx, union_sdiff_right, sdiff_eq_self_of_disjoint hdis]
    exact ⟨hb, ha, subset_union_right⟩

/-! ### The steps of a maximal chain -/

/-- The partitions `P_0, …, P_n` of a maximal chain, extended by `P_k = P_n` for `k > n`. -/
def seqAt (f : Fin (n + 1) → Finpartition (univ : Finset (Fin (n + 1)))) (k : ℕ) :
    Finpartition (univ : Finset (Fin (n + 1))) :=
  f ⟨min k n, by omega⟩

variable {f : Fin (n + 1) → Finpartition (univ : Finset (Fin (n + 1)))}

lemma seqAt_zero (hf : IsCoverSeq ⊥ f) : seqAt f 0 = ⊥ := by
  rw [← hf.1]
  rfl

lemma seqAt_self (hf : IsCoverSeq ⊥ f) : seqAt f n = ⊤ := by
  rw [← hf.2.1, seqAt]
  congr 1
  ext
  simp

lemma seqAt_covBy (hf : IsCoverSeq ⊥ f) {k : ℕ} (hk : k < n) :
    seqAt f k ⋖ seqAt f (k + 1) := by
  have e1 : (⟨min k n, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨k, hk⟩ :=
    Fin.ext (by simp only [Fin.val_castSucc]; omega)
  have e2 : (⟨min (k + 1) n, by omega⟩ : Fin (n + 1)) = Fin.succ ⟨k, hk⟩ :=
    Fin.ext (by simp only [Fin.val_succ]; omega)
  simp only [seqAt]
  rw [e1, e2]
  exact hf.2.2 _

lemma seqAt_mono (hf : IsCoverSeq ⊥ f) : Monotone (seqAt f) := monotone_nat_of_le_succ fun k => by
  by_cases hk : k < n
  · exact (seqAt_covBy hf hk).le
  · have : seqAt f (k + 1) = seqAt f k := by
      simp only [seqAt]
      congr 2
      omega
    rw [this]

lemma card_parts_seqAt (hf : IsCoverSeq ⊥ f) : ∀ {j : ℕ}, j ≤ n → #(seqAt f j).parts = n + 1 - j
  | 0, _ => by rw [seqAt_zero hf, Finpartition.card_bot, card_univ, Fintype.card_fin]; rfl
  | j + 1, hj => by
    have := (covBy_iff.1 (seqAt_covBy hf (k := j) (by omega))).2
    have := card_parts_seqAt hf (j := j) (by omega)
    omega

/-! ### The tree of a maximal chain -/

/-- The smallest element of a set of labels (`0` for the empty set). -/
def minLabel (B : Finset (Fin (n + 1))) : Fin (n + 1) := if h : B.Nonempty then B.min' h else 0

lemma minLabel_mem {B : Finset (Fin (n + 1))} (h : B.Nonempty) : minLabel B ∈ B := by
  simp only [minLabel, h, dite_true]
  exact min'_mem B h

/-- The forest of a maximal chain after `k` steps: the tree of a block `B` of `P_k`. A leaf `i` has
height `i`; when the blocks `A` and `A'` of `P_k` merge, their trees are joined by a node at height
`n + 1 + k`. -/
def forest (f : Fin (n + 1) → Finpartition (univ : Finset (Fin (n + 1)))) :
    ℕ → Finset (Fin (n + 1)) → HTree
  | 0, B => .leaf ((minLabel B : ℕ) : ℝ)
  | k + 1, B =>
    if B ∈ (seqAt f k).parts then forest f k B
    else .node ((n + 1 + k : ℕ) : ℝ) (forest f k ((seqAt f k).part (minLabel B)))
      (forest f k (B \ (seqAt f k).part (minLabel B)))

/-- The properties of the tree of a block `B` of `P_k`. -/
structure ForestSpec (f : Fin (n + 1) → Finpartition (univ : Finset (Fin (n + 1)))) (k : ℕ)
    (B : Finset (Fin (n + 1))) (t : HTree) : Prop where
  /-- The heights increase towards the root. -/
  increasing : t.Increasing
  /-- The top is at height at most `n + k`. -/
  height_le : t.height ≤ ((n + k : ℕ) : ℝ)
  /-- The leaves have distinct heights in `{0, …, n}`. -/
  leafLabelled : HTree.LeafLabelled n t
  /-- The leaves are the elements of `B`. -/
  leafSet_eq : HTree.leafSet n t = B
  /-- The blocks at height `n + j` are the blocks of `P_j` inside `B`. -/
  blocksAt_eq : ∀ j ≤ k, HTree.blocksAt n ((n + j : ℕ) : ℝ) t = (seqAt f j).parts.filter (· ⊆ B)
  /-- The internal nodes are at heights `n + 1 + j` with `j < k`. -/
  nodes : ∀ x ∈ t.nodes, ∃ j < k, x = ((n + 1 + j : ℕ) : ℝ)

theorem forestSpec (hf : IsCoverSeq ⊥ f) :
    ∀ k ≤ n, ∀ B ∈ (seqAt f k).parts, ForestSpec f k B (forest f k B)
  | 0, _, B, hB => by
    rw [seqAt_zero hf, Finpartition.mem_bot_iff] at hB
    obtain ⟨i, -, rfl⟩ := hB
    have hmin : minLabel ({i} : Finset (Fin (n + 1))) = i := by simp [minLabel]
    have hls : HTree.leafSet n (.leaf ((i : ℕ) : ℝ)) = {i} := by
      ext j
      simp [HTree.mem_leafSet, HTree.leaves, Fin.ext_iff]
    simp only [forest, hmin]
    refine ⟨trivial, ?_, ⟨by simp [HTree.leaves], fun x hx => ⟨i, ?_⟩⟩, hls, fun j hj => ?_,
      fun x hx => by simp [HTree.nodes] at hx⟩
    · simp only [HTree.height, add_zero, Nat.cast_le]
      exact Nat.lt_succ_iff.1 i.isLt
    · simp only [HTree.leaves, Multiset.mem_singleton] at hx
      exact hx.symm
    · obtain rfl : j = 0 := by omega
      rw [HTree.blocksAt_of_height_le (by simp [HTree.height]; exact Nat.lt_succ_iff.1 i.isLt),
        hls, seqAt_zero hf, filter_subset_eq_singleton _ (Finpartition.mem_bot_iff.2 ⟨i, by simp,
          rfl⟩)]
  | k + 1, hk, B, hB => by
    by_cases hBk : B ∈ (seqAt f k).parts
    · have ih := forestSpec hf k (by omega) B hBk
      have hfo : forest f (k + 1) B = forest f k B := by simp only [forest, hBk, ↓reduceIte]
      rw [hfo]
      have hle : ((n + k : ℕ) : ℝ) ≤ ((n + (k + 1) : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
      refine ⟨ih.increasing, ih.height_le.trans hle, ih.leafLabelled, ih.leafSet_eq,
        fun j hj => ?_, fun x hx => ?_⟩
      · rcases (show j ≤ k ∨ j = k + 1 by omega) with hj | rfl
        · exact ih.blocksAt_eq j hj
        · rw [HTree.blocksAt_of_height_le (ih.height_le.trans hle), ih.leafSet_eq,
            filter_subset_eq_singleton _ hB]
      · obtain ⟨j, hj, rfl⟩ := ih.nodes x hx
        exact ⟨j, by omega, rfl⟩
    obtain ⟨a, ha, b, hb, hab, rfl⟩ :=
      exists_pair_of_covBy_of_notMem (seqAt_covBy hf (by omega)) hB hBk
    have hne : (a ∪ b).Nonempty :=
      ((seqAt f k).nonempty_of_mem_parts ha).mono subset_union_left
    obtain ⟨hA, hA', hAB⟩ := part_split _ ha hb hab (minLabel_mem hne)
    have ihA := forestSpec hf k (by omega) _ hA
    have ihA' := forestSpec hf k (by omega) _ hA'
    have hfo : forest f (k + 1) (a ∪ b) = .node ((n + 1 + k : ℕ) : ℝ)
        (forest f k ((seqAt f k).part (minLabel (a ∪ b))))
        (forest f k ((a ∪ b) \ (seqAt f k).part (minLabel (a ∪ b)))) := by
      simp only [forest, hBk, ↓reduceIte]
    rw [hfo]
    set A := (seqAt f k).part (minLabel (a ∪ b))
    have hunion : A ∪ ((a ∪ b) \ A) = a ∪ b := union_sdiff_of_subset hAB
    have hlt : ((n + k : ℕ) : ℝ) < ((n + 1 + k : ℕ) : ℝ) := Nat.cast_lt.2 (by omega)
    have hle2 : ((n + 1 + k : ℕ) : ℝ) ≤ ((n + (k + 1) : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
    refine ⟨⟨(ihA.height_le.trans_lt hlt).le, (ihA'.height_le.trans_lt hlt).le, ihA.increasing,
      ihA'.increasing⟩, ?_, ⟨?_, fun x hx => ?_⟩, ?_, fun j hj => ?_, fun x hx => ?_⟩
    · exact hle2
    · simp only [HTree.leaves]
      refine Multiset.nodup_add.2 ⟨ihA.leafLabelled.1, ihA'.leafLabelled.1,
        Multiset.disjoint_left.2 fun hx hx' => ?_⟩
      obtain ⟨i, rfl⟩ := ihA.leafLabelled.2 _ hx
      have h1 : i ∈ A := ihA.leafSet_eq ▸ HTree.mem_leafSet.2 hx
      have h2 : i ∈ (a ∪ b) \ A := ihA'.leafSet_eq ▸ HTree.mem_leafSet.2 hx'
      exact (mem_sdiff.1 h2).2 h1
    · simp only [HTree.leaves, Multiset.mem_add] at hx
      rcases hx with hx | hx
      · exact ihA.leafLabelled.2 x hx
      · exact ihA'.leafLabelled.2 x hx
    · rw [HTree.leafSet_node, ihA.leafSet_eq, ihA'.leafSet_eq, hunion]
    · rcases (show j ≤ k ∨ j = k + 1 by omega) with hj | rfl
      · rw [HTree.blocksAt_node_of_lt (Nat.cast_lt.2 (by omega)), ihA.blocksAt_eq j hj,
          ihA'.blocksAt_eq j hj]
        ext C
        simp only [mem_union, mem_filter]
        constructor
        · rintro (⟨hC, hCA⟩ | ⟨hC, hCA'⟩)
          · exact ⟨hC, hCA.trans hAB⟩
          · exact ⟨hC, hCA'.trans sdiff_subset⟩
        · rintro ⟨hC, hCB⟩
          obtain ⟨D, hD, hCD⟩ := seqAt_mono hf hj hC
          obtain ⟨x, hxC⟩ := (seqAt f j).nonempty_of_mem_parts hC
          have hxB := hCB hxC
          rw [← hunion, mem_union] at hxB
          rcases hxB with hxA | hxA'
          · left
            rw [(seqAt f k).eq_of_mem_parts hD hA (hCD hxC) hxA] at hCD
            exact ⟨hC, hCD⟩
          · right
            rw [(seqAt f k).eq_of_mem_parts hD hA' (hCD hxC) hxA'] at hCD
            exact ⟨hC, hCD⟩
      · rw [HTree.blocksAt_of_height_le hle2, HTree.leafSet_node, ihA.leafSet_eq,
          ihA'.leafSet_eq, hunion, filter_subset_eq_singleton _ hB]
    · simp only [HTree.nodes, Multiset.mem_cons, Multiset.mem_add] at hx
      rcases hx with rfl | hx | hx
      · exact ⟨k, by omega, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := ihA.nodes x hx
        exact ⟨j, by omega, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := ihA'.nodes x hx
        exact ⟨j, by omega, rfl⟩

/-- The merge tree (below the root) of a maximal chain of partitions. -/
def treeOf (f : Fin (n + 1) → Finpartition (univ : Finset (Fin (n + 1)))) : HTree :=
  forest f n univ

lemma univ_mem_seqAt_self (hf : IsCoverSeq ⊥ f) : univ ∈ (seqAt f n).parts := by
  rw [seqAt_self hf, top_parts univ_nonempty]
  exact mem_singleton_self _

lemma forestSpec_treeOf (hf : IsCoverSeq ⊥ f) : ForestSpec f n univ (treeOf f) :=
  forestSpec hf n le_rfl univ (univ_mem_seqAt_self hf)

lemma leaves_treeOf (hf : IsCoverSeq ⊥ f) :
    (treeOf f).leaves = (Multiset.range (n + 1)).map (fun i : ℕ => (i : ℝ)) := by
  have hs := forestSpec_treeOf hf
  refine (Multiset.Nodup.ext hs.leafLabelled.1
    ((Multiset.nodup_range _).map Nat.cast_injective)).2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨i, rfl⟩ := hs.leafLabelled.2 x hx
    exact Multiset.mem_map.2 ⟨i, Multiset.mem_range.2 i.isLt, rfl⟩
  · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hx
    have : (⟨k, Multiset.mem_range.1 hk⟩ : Fin (n + 1)) ∈ HTree.leafSet n (treeOf f) :=
      hs.leafSet_eq ▸ mem_univ _
    exact HTree.mem_leafSet.1 this

/-- The tree of a maximal chain is in standard form. -/
theorem isStandard_treeOf (hf : IsCoverSeq ⊥ f) : HTree.IsStandard n (treeOf f) := by
  have hs := forestSpec_treeOf hf
  refine ⟨hs.increasing, leaves_treeOf hf, ?_⟩
  have hcl : Multiset.card (treeOf f).leaves = n + 1 := by
    rw [leaves_treeOf hf, Multiset.card_map, Multiset.card_range]
  have hcard : Multiset.card (treeOf f).nodes = n := by
    have := HTree.card_nodes_add_one (treeOf f)
    omega
  have hfilt : ∀ j ≤ n,
      Multiset.card ((treeOf f).nodes.filter (· ≤ ((n + j : ℕ) : ℝ))) = j := by
    intro j hj
    have h1 := HTree.card_blocksAt (c := ((n + j : ℕ) : ℝ)) hs.increasing hs.leafLabelled
    rw [hs.blocksAt_eq j hj, filter_true_of_mem fun _ _ => subset_univ _,
      card_parts_seqAt hf hj, hcl] at h1
    omega
  have hinj : Function.Injective fun k : ℕ => ((n + 1 + k : ℕ) : ℝ) := fun a b h => by
    simpa using h
  have hsub : (Multiset.range n).map (fun k : ℕ => ((n + 1 + k : ℕ) : ℝ)) ≤ (treeOf f).nodes := by
    rw [Multiset.le_iff_subset ((Multiset.nodup_range _).map hinj)]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hx
    rw [Multiset.mem_range] at hj
    by_contra hnot
    have heq : (treeOf f).nodes.filter (· ≤ ((n + (j + 1) : ℕ) : ℝ)) =
        (treeOf f).nodes.filter (· ≤ ((n + j : ℕ) : ℝ)) := Multiset.filter_congr fun y hy => by
      obtain ⟨i, -, rfl⟩ := hs.nodes y hy
      have hij : i ≠ j := fun h => hnot (h ▸ hy)
      simp only [Nat.cast_le]
      omega
    have h1 := hfilt (j + 1) (by omega)
    have h2 := hfilt j (by omega)
    rw [heq] at h1
    omega
  exact (Multiset.eq_of_le_of_card_le hsub (by
    rw [Multiset.card_map, Multiset.card_range, hcard])).symm

/-- The chain of partitions of the tree of a maximal chain is that chain. -/
theorem chain_treeOf (hf : IsCoverSeq ⊥ f) :
    HTree.chain (treeOf f) (isStandard_treeOf hf) = f := by
  funext k
  have hs := forestSpec_treeOf hf
  apply Finpartition.ext
  change HTree.blocksAt n ((n + k : ℕ) : ℝ) (treeOf f) = _
  rw [hs.blocksAt_eq k k.is_le, filter_true_of_mem fun _ _ => subset_univ _]
  simp only [seqAt, min_eq_left k.is_le]

/-! ### Merge trees in standard form -/

/-- Merge trees in standard form with `n + 1` leaves ([CDGHKM] Definition 3.16), up to
isomorphism. -/
def StandardMergeTree (n : ℕ) : Type :=
  {T : MergeTree // ∃ t ht, T = MergeTree.mk t ht ∧ HTree.IsStandard n t}

namespace StandardMergeTree

/-- A representative of a merge tree in standard form. -/
def rep (T : StandardMergeTree n) : HTree := Classical.choose T.2

lemma rep_spec (T : StandardMergeTree n) :
    ∃ ht, T.1 = MergeTree.mk T.rep ht ∧ HTree.IsStandard n T.rep :=
  Classical.choose_spec T.2

lemma isStandard_rep (T : StandardMergeTree n) : HTree.IsStandard n T.rep :=
  T.rep_spec.choose_spec.2

/-- The chain of partitions of a merge tree in standard form. -/
def chain (T : StandardMergeTree n) : Fin (n + 1) → Finpartition (univ : Finset (Fin (n + 1))) :=
  HTree.chain T.rep T.isStandard_rep

lemma chain_eq (T : StandardMergeTree n) {t : HTree} {ht : t.Increasing}
    (hT : T.1 = MergeTree.mk t ht) (hs : HTree.IsStandard n t) : T.chain = HTree.chain t hs := by
  have hiso : HTree.Iso T.rep t :=
    MergeTree.mk_eq_mk.1 (T.rep_spec.choose_spec.1.symm.trans hT)
  funext k
  exact Finpartition.ext hiso.blocksAt_eq

lemma chain_injective : Function.Injective (chain : StandardMergeTree n → _) := by
  intro T T' h
  apply Subtype.ext
  rw [T.rep_spec.choose_spec.1, T'.rep_spec.choose_spec.1]
  exact MergeTree.mk_eq_mk.2 (HTree.iso_of_chain_eq _ _ h)

/-- Merge trees in standard form correspond to saturated chains `⊥ = P_0 ⋖ ⋯ ⋖ P_n = ⊤`. -/
def chainEquiv : StandardMergeTree n ≃
    {f : Fin (n + 1) → Finpartition (univ : Finset (Fin (n + 1))) // IsCoverSeq ⊥ f} :=
  Equiv.ofBijective (fun T => ⟨T.chain, HTree.isCoverSeq_chain _⟩)
    ⟨fun T T' h => chain_injective (congrArg Subtype.val h), fun f => by
      let T : StandardMergeTree n := ⟨MergeTree.mk (treeOf f.1) (isStandard_treeOf f.2).1,
        _, _, rfl, isStandard_treeOf f.2⟩
      exact ⟨T, Subtype.ext ((chain_eq T rfl (isStandard_treeOf f.2)).trans
        (chain_treeOf f.2))⟩⟩

/-- Merge trees in standard form are generic. -/
theorem isGeneric (T : StandardMergeTree n) : T.1.IsGeneric := by
  rw [T.rep_spec.choose_spec.1, MergeTree.isGeneric_mk]
  exact T.isStandard_rep.distinct

end StandardMergeTree

/-- [CDGHKM] Theorem 3.19 (arXiv:2107.11212): merge trees in standard form with `n + 1` leaves
(representatives of the combinatorial equivalence classes) are in bijection with the maximal
chains of the lattice of partitions of `{0, …, n}`. The maximal chain of a tree is the set of its
partitions of the leaves at the heights `n, …, 2n` (`flag_standardMergeTreeEquivFlag`). -/
def standardMergeTreeEquivFlag (n : ℕ) :
    StandardMergeTree n ≃ Flag (Finpartition (univ : Finset (Fin (n + 1)))) :=
  StandardMergeTree.chainEquiv.trans (coverSeqEquivFlag n (isCoverSeq_length n))

lemma flag_standardMergeTreeEquivFlag (T : StandardMergeTree n) :
    (standardMergeTreeEquivFlag n T : Set (Finpartition (univ : Finset (Fin (n + 1))))) =
      Set.range T.chain :=
  rfl

/-- [CDGHKM] Theorem 3.19 (arXiv:2107.11212): there are `(n + 1)! n! / 2^n` merge trees in
standard form with `n + 1` leaves. -/
theorem card_standardMergeTree (n : ℕ) :
    Nat.card (StandardMergeTree n) = (n + 1)! * n ! / 2 ^ n := by
  rw [Nat.card_congr (standardMergeTreeEquivFlag n), (card_flag_finpartition n).2]

/-! ### Combinatorial classes -/

/-- The combinatorial classes of generic merge trees with `n + 1` leaves ([CDGHKM] Definition
2.6, Remark 2.7). -/
def combClasses (n : ℕ) : Set HTree :=
  {c | ∃ t ht, (MergeTree.mk t ht).IsGeneric ∧ Multiset.card t.leaves = n + 1 ∧
    (MergeTree.mk t ht).combType = c}

/-- The ranks in a multiset of distinct reals are `0, 1, …, card - 1`. -/
lemma map_rankIn_eq_range {s : Multiset ℝ} (hs : s.Nodup) :
    s.map (HTree.rankIn s) = (Multiset.range (Multiset.card s)).map (fun i : ℕ => (i : ℝ)) := by
  have hnd : (s.map (HTree.rankIn s)).Nodup :=
    hs.map_on fun x hx y hy h => HTree.injOn_rankIn s hx hy h
  refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnd).2 fun y hy => ?_)
    (by simp)
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
  refine Multiset.mem_map.2 ⟨_, Multiset.mem_range.2 ?_, rfl⟩
  rw [← Multiset.toFinset_card_of_nodup hs]
  refine card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).2 ⟨x, ?_, ?_⟩)
  · exact Multiset.mem_toFinset.2 hx
  · simp

lemma rankIn_nonneg (s : Multiset ℝ) (x : ℝ) : 0 ≤ HTree.rankIn s x :=
  Nat.cast_nonneg _

lemma rankIn_le_card (s : Multiset ℝ) (x : ℝ) :
    HTree.rankIn s x ≤ (Multiset.card s : ℝ) :=
  Nat.cast_le.2 ((card_le_card (filter_subset _ _)).trans (Multiset.toFinset_card_le s))

namespace HTree

/-- The standard form of a tree with `n + 1` distinct leaves and distinct internal nodes:
leaves at their ranks `0, …, n`, internal nodes at `n + 1 + rank`. -/
def toStandard (n : ℕ) (t : HTree) : HTree :=
  t.relabel (rankIn t.leaves) fun x => rankIn t.nodes x + (n + 1)

lemma strictMonoOn_shift (s : Multiset ℝ) :
    StrictMonoOn' (fun x => rankIn s x + (n + 1)) s := fun x hx y _ h => by
  simpa using rankIn_lt_rankIn hx h

lemma isStandard_toStandard {t : HTree} (ht : t.Increasing) (hg : (t.leaves + t.nodes).Nodup)
    (hc : Multiset.card t.leaves = n + 1) : IsStandard n (t.toStandard n) := by
  have hl := (Multiset.nodup_add.1 hg).1
  have hn := (Multiset.nodup_add.1 hg).2.1
  have hcn : Multiset.card t.nodes = n := by
    have := card_nodes_add_one t
    omega
  refine ⟨increasing_relabel t (rankIn_strictMonoOn _).monoOn (strictMonoOn_shift _).monoOn
    (fun p _ => ?_) ht, ?_, ?_⟩
  · have h1 := rankIn_le_card t.leaves p.1
    have h2 := rankIn_nonneg t.nodes p.2
    rw [hc] at h1
    push_cast at h1
    linarith
  · rw [toStandard, leaves_relabel, map_rankIn_eq_range hl, hc]
  · have e : t.nodes.map (fun x => rankIn t.nodes x + (n + 1)) =
        (t.nodes.map (rankIn t.nodes)).map (fun y : ℝ => y + (n + 1)) := by
      rw [Multiset.map_map]
      rfl
    rw [toStandard, nodes_relabel, e, map_rankIn_eq_range hn, hcn, Multiset.map_map]
    congr 1
    funext k
    simp only [Function.comp_apply]
    push_cast
    ring

end HTree

lemma combType_mk_of_nodup {t : HTree} (ht : t.Increasing) (hn : t.leaves.Nodup) :
    (MergeTree.mk t ht).combType = t.canon.combType := by
  show (if t.leaves.Nodup then t.canon.combType else HTree.leaf 0) = _
  simp only [hn, ↓reduceIte]

/-- The combinatorial class of a merge tree in standard form. -/
def StandardMergeTree.toCombClass (T : StandardMergeTree n) : combClasses n :=
  ⟨T.1.combType, T.rep, T.rep_spec.choose, T.rep_spec.choose_spec.1 ▸ T.isGeneric, by
    rw [T.isStandard_rep.2.1, Multiset.card_map, Multiset.card_range],
    by rw [← T.rep_spec.choose_spec.1]⟩

lemma StandardMergeTree.toCombClass_injective :
    Function.Injective (StandardMergeTree.toCombClass (n := n)) := by
  intro T T' h
  have h' : T.1.combType = T'.1.combType := congrArg Subtype.val h
  have hs := T.isStandard_rep
  have hs' := T'.isStandard_rep
  have hT := T.rep_spec.choose_spec.1
  have hT' := T'.rep_spec.choose_spec.1
  rw [hT, hT', combType_mk_of_nodup _ hs.leafLabelled.1,
    combType_mk_of_nodup _ hs'.leafLabelled.1] at h'
  have hl := (HTree.iso_canon T.rep).leaves_eq
  have hn := (HTree.iso_canon T.rep).nodes_eq
  have hl' := (HTree.iso_canon T'.rep).leaves_eq
  have hn' := (HTree.iso_canon T'.rep).nodes_eq
  have hL : T.rep.canon.leaves = T'.rep.canon.leaves := by rw [← hl, ← hl', hs.2.1, hs'.2.1]
  have hN : T.rep.canon.nodes = T'.rep.canon.nodes := by rw [← hn, ← hn', hs.2.2, hs'.2.2]
  rw [HTree.combType, HTree.combType, hL, hN] at h'
  have heq := HTree.eq_of_relabel_eq _ _
    ((HTree.injOn_rankIn _).mono fun x hx => by
      simp only [Set.mem_ofPred_eq, Multiset.mem_add, hL, or_self] at hx ⊢; exact hx)
    ((HTree.injOn_rankIn _).mono fun x hx => by
      simp only [Set.mem_ofPred_eq, Multiset.mem_add, hN, or_self] at hx ⊢; exact hx) h'
  apply Subtype.ext
  rw [hT, hT']
  exact MergeTree.mk_eq_mk.2
    (((HTree.iso_canon T.rep).trans (heq ▸ HTree.Iso.refl _)).trans (HTree.iso_canon T'.rep).symm)

lemma StandardMergeTree.toCombClass_surjective :
    Function.Surjective (StandardMergeTree.toCombClass (n := n)) := by
  rintro ⟨c, t, ht, hg, hc, rfl⟩
  have hgen : (t.leaves + t.nodes).Nodup := hg
  have hl := (Multiset.nodup_add.1 hgen).1
  have hstd := HTree.isStandard_toStandard ht hgen hc
  let T : StandardMergeTree n := ⟨MergeTree.mk _ hstd.1, _, _, rfl, hstd⟩
  refine ⟨T, Subtype.ext ?_⟩
  change (MergeTree.mk _ hstd.1).combType = (MergeTree.mk t ht).combType
  have hcl := (HTree.iso_canon t).leaves_eq
  have hcn := (HTree.iso_canon t).nodes_eq
  rw [combType_mk_of_nodup _ hstd.leafLabelled.1, combType_mk_of_nodup _ hl, HTree.toStandard,
    HTree.canon_relabel _ (HTree.rankIn_strictMonoOn _)]
  exact HTree.combType_relabel _ (hcl ▸ HTree.rankIn_strictMonoOn _)
    (hcn ▸ HTree.strictMonoOn_shift _)

/-- Every combinatorial class of generic merge trees with `n + 1` leaves has exactly one
representative in standard form ([CDGHKM] Definition 3.16, arXiv:2107.11212). -/
def standardEquivCombClasses (n : ℕ) : StandardMergeTree n ≃ combClasses n :=
  Equiv.ofBijective _ ⟨StandardMergeTree.toCombClass_injective,
    StandardMergeTree.toCombClass_surjective⟩

lemma standardEquivCombClasses_apply (T : StandardMergeTree n) :
    (standardEquivCombClasses n T : HTree) = T.1.combType := rfl

/-- [CDGHKM] Theorem 3.19 (arXiv:2107.11212): the combinatorial equivalence classes of merge
trees with `n + 1` leaves are in bijection with the maximal chains of the lattice of partitions
of `{0, …, n}`. A class is sent to the partitions of the leaves of its standard representative
into the components of the sublevel sets at the heights `n, …, 2n`. -/
def combClassesEquivFlag (n : ℕ) :
    combClasses n ≃ Flag (Finpartition (univ : Finset (Fin (n + 1)))) :=
  (standardEquivCombClasses n).symm.trans (standardMergeTreeEquivFlag n)

/-- [CDGHKM] Theorem 3.19 (arXiv:2107.11212): there are `(n + 1)! n! / 2^n` combinatorial classes
of merge trees with `n + 1` leaves. -/
theorem card_combClasses (n : ℕ) : Nat.card (combClasses n) = (n + 1)! * n ! / 2 ^ n := by
  rw [← Nat.card_congr (standardEquivCombClasses n), card_standardMergeTree]

/-- [CDGHKM] Theorem 3.19 (arXiv:2107.11212): the number of combinatorial classes of merge trees
with `n + 1` leaves is the sum of the realization numbers `∑_{σ ∈ S_n} ∏_i l_i(σ)`. -/
theorem card_combClasses_eq_sum (n : ℕ) :
    Nat.card (combClasses n) = ∑ σ : Equiv.Perm (Fin n), permRealization σ := by
  rw [card_combClasses, sum_permRealization]

end TopComb.MergeTrees
