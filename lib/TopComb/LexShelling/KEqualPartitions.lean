module

public import TopComb.Combinatorics.PartitionLattice
public import TopComb.Shelling.PosetLabeling
public import TopComb.LexShelling.RecursiveAtomOrder
public import Mathlib.Order.Prod.Lex.Basic

/-!
# The k-equal partition lattice and its EL-labeling

For `k ≥ 2` the *k-equal partition lattice* `Π_{n,k}` consists of the partitions of a set with `n`
elements in which every block has one element or at least `k` elements. For `k ≥ 3` it is usually
not graded. It is the intersection lattice of the arrangement of the subspaces of `ℝ^n` that are
given by the equality of `k` coordinates.

* `KEqualPartition α k`: the poset, for a finite set `α` with a linear order.
* `KEqualPartition.covBy_iff`: **the covering relations.** One merges `k` singletons to a new block,
  or a singleton with a block that has more than one element, or two such blocks.
* `KEqualPartition.stepLabel`: the labels. If new elements are covered by blocks with more than one
  element, the label is the largest one of them; if two blocks are merged, it is the larger one of
  the two minima. The labels of the first kind are larger than those of the second kind.
* `KEqualPartition.isELLabeling_stepLabel`: **this is an EL-labeling.**

## Implementation

The covering relations are described by the set `T` whose elements are in one block after the step
(`KEqualPartition.IsStep`, `KEqualPartition.glue`). The labels are pairs in
`WithBot α ×ₗ WithBot α`; they are a variant of the labels of Björner and Wachs.

## References

* A. Björner, M. L. Wachs, *Shellable nonpure complexes and posets. I*, Trans. Amer. Math. Soc. 348
  (1996), 1299–1327.
* A. Björner, V. Welker, *The homology of "k-equal" manifolds and related partition lattices*, Adv.
  Math. 110 (1995), 277–313.
-/

@[expose] public section

open Finset

universe u

namespace TopComb.LexShelling

open AcyclicCat ArrowChain

variable {α : Type u} [Fintype α] [LinearOrder α]

/-! ### Singletons, blocks and their minima -/

section Partition

open scoped Classical in
/-- The block of `a` in the partition `r`. -/
noncomputable def partBlock (r : Setoid α) (a : α) : Finset α := univ.filter fun b => r a b

open scoped Classical in
/-- The elements that form a block of one element. -/
noncomputable def singletonPoints (r : Setoid α) : Finset α :=
  univ.filter fun a => ∀ b, r a b → b = a

open scoped Classical in
/-- The least elements of the blocks with more than one element. -/
noncomputable def blockMinima (r : Setoid α) : Finset α :=
  univ.filter fun a => a ∉ singletonPoints r ∧ ∀ b, r a b → a ≤ b

variable {r s : Setoid α} {a b c : α} {T : Finset α}

omit [LinearOrder α] in
@[simp] theorem mem_partBlock : b ∈ partBlock r a ↔ r a b := by simp [partBlock]

theorem mem_singletonPoints : a ∈ singletonPoints r ↔ ∀ b, r a b → b = a := by
  simp [singletonPoints]

theorem mem_blockMinima : a ∈ blockMinima r ↔ a ∉ singletonPoints r ∧ ∀ b, r a b → a ≤ b := by
  simp [blockMinima]

theorem notMem_singletonPoints_iff : a ∉ singletonPoints r ↔ ∃ b, r a b ∧ b ≠ a := by
  rw [mem_singletonPoints]
  push Not
  rfl

theorem notMem_singletonPoints_of_rel (h : r a b) (ha : a ∉ singletonPoints r) :
    b ∉ singletonPoints r := fun hb => ha (by rwa [mem_singletonPoints.mp hb a (r.symm' h)])

/-- Every block with more than one element has a least element. -/
theorem exists_mem_blockMinima (ha : a ∉ singletonPoints r) : ∃ b ∈ blockMinima r, r a b := by
  have hne : (partBlock r a).Nonempty := ⟨a, mem_partBlock.mpr (r.refl' a)⟩
  have h := mem_partBlock.mp (min'_mem _ hne)
  refine ⟨(partBlock r a).min' hne, mem_blockMinima.mpr
    ⟨notMem_singletonPoints_of_rel h ha, fun b hb => ?_⟩, h⟩
  exact min'_le _ _ (mem_partBlock.mpr (r.trans' h hb))

theorem eq_of_mem_blockMinima (hb : b ∈ blockMinima r) (hc : c ∈ blockMinima r) (h : r b c) :
    b = c :=
  ((mem_blockMinima.mp hb).2 c h).antisymm ((mem_blockMinima.mp hc).2 b (r.symm' h))

theorem singletonPoints_anti (h : r ≤ s) : singletonPoints s ⊆ singletonPoints r := fun _ ha =>
  mem_singletonPoints.mpr fun b hb => mem_singletonPoints.mp ha b (h hb)

/-- The set `T` is a union of blocks. -/
def IsBlockUnion (r : Setoid α) (T : Finset α) : Prop := ∀ a ∈ T, ∀ b, r a b → b ∈ T

/-- The partition in which the blocks contained in `T` are merged to one block. -/
def glueBlocks (r : Setoid α) (T : Finset α) (hT : IsBlockUnion r T) : Setoid α where
  r a b := r a b ∨ a ∈ T ∧ b ∈ T
  iseqv := by
    refine ⟨fun a => Or.inl (r.refl' a), fun h => h.imp r.symm' And.symm, ?_⟩
    rintro a b c (h | ⟨h₁, h₂⟩) (h' | ⟨h₃, h₄⟩)
    · exact Or.inl (r.trans' h h')
    · exact Or.inr ⟨hT _ h₃ _ (r.symm' h), h₄⟩
    · exact Or.inr ⟨h₁, hT _ h₂ _ h'⟩
    · exact Or.inr ⟨h₁, h₄⟩

variable {hT : IsBlockUnion r T}

omit [Fintype α] [LinearOrder α] in
theorem glueBlocks_rel : glueBlocks r T hT a b ↔ r a b ∨ a ∈ T ∧ b ∈ T := Iff.rfl

omit [Fintype α] [LinearOrder α] in
theorem le_glueBlocks : r ≤ glueBlocks r T hT := fun _ _ h => Or.inl h

omit [Fintype α] [LinearOrder α] in
theorem glueBlocks_le_iff : glueBlocks r T hT ≤ s ↔ r ≤ s ∧ ∀ a ∈ T, ∀ b ∈ T, s a b :=
  ⟨fun h => ⟨le_glueBlocks.trans h, fun _ ha _ hb => h (Or.inr ⟨ha, hb⟩)⟩,
    fun h _ _ hab => hab.elim (fun h' => h.1 h') fun h' => h.2 _ h'.1 _ h'.2⟩

omit [Fintype α] [LinearOrder α] in
theorem glueBlocks_rel_of_mem (ha : a ∈ T) : glueBlocks r T hT a b ↔ b ∈ T :=
  ⟨fun h => h.elim (hT a ha b) And.right, fun h => Or.inr ⟨ha, h⟩⟩

omit [Fintype α] [LinearOrder α] in
theorem glueBlocks_rel_of_notMem (ha : a ∉ T) : glueBlocks r T hT a b ↔ r a b :=
  or_iff_left fun h => ha h.1

theorem singletonPoints_glueBlocks (h : 1 < T.card) :
    singletonPoints (glueBlocks r T hT) = singletonPoints r \ T := by
  ext a
  rw [mem_sdiff, mem_singletonPoints, mem_singletonPoints]
  by_cases ha : a ∈ T
  · refine iff_of_false (fun h' => ?_) fun h' => h'.2 ha
    obtain ⟨b, hb, hne⟩ := exists_mem_ne h a
    exact hne (h' b ((glueBlocks_rel_of_mem ha).mpr hb))
  · simp only [glueBlocks_rel_of_notMem ha, ha, not_false_eq_true, and_true]

theorem mem_blockMinima_glueBlocks (h : 1 < T.card) : a ∈ blockMinima (glueBlocks r T hT) ↔
    (a ∈ T ∧ ∀ b ∈ T, a ≤ b) ∨ a ∉ T ∧ a ∈ blockMinima r := by
  rw [mem_blockMinima, mem_blockMinima, singletonPoints_glueBlocks h, mem_sdiff]
  by_cases ha : a ∈ T
  · simp only [glueBlocks_rel_of_mem ha, ha]
    tauto
  · simp only [glueBlocks_rel_of_notMem ha, ha]
    tauto

end Partition

/-! ### The poset -/

/-- **The k-equal partition lattice** `Π_{n,k}`: the partitions of a finite set, ordered by
refinement, all of whose blocks have one element or at least `k` elements. -/
def KEqualPartition (α : Type u) [Fintype α] [LinearOrder α] (k : ℕ) : Type u :=
  {r : Setoid α // ∀ a, a ∉ singletonPoints r → k ≤ (partBlock r a).card}

namespace KEqualPartition

variable {k : ℕ}

instance : PartialOrder (KEqualPartition α k) := inferInstanceAs (PartialOrder {_r : Setoid α // _})

instance : Finite (KEqualPartition α k) := inferInstanceAs (Finite {_r : Setoid α // _})

instance : OrderBot (KEqualPartition α k) where
  bot := ⟨⊥, fun _ h => (h (mem_singletonPoints.mpr fun _ hb => (Setoid.bot_def ▸ hb).symm)).elim⟩
  bot_le x := (bot_le : ⊥ ≤ x.1)

variable {x y z : KEqualPartition α k} {T : Finset α} {a b c : α}

/-- The sets `T` whose blocks are merged in a covering relation: `k` singletons, a singleton and a
block with more than one element, or two blocks with more than one element. The blocks are given by
their least elements. -/
inductive IsStep (x : KEqualPartition α k) : Finset α → Prop
  | create {T : Finset α} (hT : T ⊆ singletonPoints x.1) (hk : T.card = k) : IsStep x T
  | add {a b : α} (ha : a ∈ singletonPoints x.1) (hb : b ∈ blockMinima x.1) :
    IsStep x (insert a (partBlock x.1 b))
  | merge {b c : α} (hb : b ∈ blockMinima x.1) (hc : c ∈ blockMinima x.1) (h : b < c) :
    IsStep x (partBlock x.1 b ∪ partBlock x.1 c)

theorem le_card_partBlock (hb : b ∈ blockMinima x.1) : k ≤ (partBlock x.1 b).card :=
  x.2 b (mem_blockMinima.mp hb).1

theorem IsStep.isBlockUnion (h : IsStep x T) : IsBlockUnion x.1 T := by
  intro d hd e hde
  cases h with
  | create hT hk => rwa [mem_singletonPoints.mp (hT hd) e hde]
  | @add a b ha hb =>
    rw [mem_insert, mem_partBlock] at hd ⊢
    rcases hd with rfl | hd
    · exact Or.inl (mem_singletonPoints.mp ha e hde)
    · exact Or.inr (x.1.trans' hd hde)
  | merge hb hc h =>
    rw [mem_union, mem_partBlock, mem_partBlock] at hd ⊢
    exact hd.imp (x.1.trans' · hde) (x.1.trans' · hde)

theorem IsStep.le_card (h : IsStep x T) : k ≤ T.card := by
  cases h with
  | create hT hk => exact hk.ge
  | add ha hb => exact (le_card_partBlock hb).trans (card_le_card (subset_insert _ _))
  | merge hb hc h => exact (le_card_partBlock hb).trans (card_le_card subset_union_left)

/-- The partition that is obtained by a step. -/
def glue (x : KEqualPartition α k) (T : Finset α) (h : IsStep x T) : KEqualPartition α k :=
  ⟨glueBlocks x.1 T h.isBlockUnion, fun a ha => by
    by_cases haT : a ∈ T
    · refine h.le_card.trans (card_le_card fun b hb => ?_)
      exact mem_partBlock.mpr ((glueBlocks_rel_of_mem haT).mpr hb)
    · obtain ⟨b, hb, hne⟩ := notMem_singletonPoints_iff.mp ha
      refine (x.2 a (notMem_singletonPoints_iff.mpr
        ⟨b, (glueBlocks_rel_of_notMem haT).mp hb, hne⟩)).trans (card_le_card fun c hc => ?_)
      exact mem_partBlock.mpr (Or.inl (mem_partBlock.mp hc))⟩

theorem glue_rel (h : IsStep x T) : (x.glue T h).1 a b ↔ x.1 a b ∨ a ∈ T ∧ b ∈ T := Iff.rfl

theorem glue_le_iff (h : IsStep x T) :
    x.glue T h ≤ z ↔ x ≤ z ∧ ∀ a ∈ T, ∀ b ∈ T, z.1 a b :=
  glueBlocks_le_iff (hT := h.isBlockUnion)

/-! ### Steps below a given partition -/

theorem glue_create_le (hxz : x ≤ z) (hT : T ⊆ singletonPoints x.1) (hk : T.card = k)
    (hz : ∀ a ∈ T, ∀ b ∈ T, z.1 a b) : x.glue T (.create hT hk) ≤ z :=
  (glue_le_iff _).mpr ⟨hxz, hz⟩

theorem glue_add_le (hxz : x ≤ z) (ha : a ∈ singletonPoints x.1) (hb : b ∈ blockMinima x.1)
    (hz : z.1 a b) : x.glue _ (.add ha hb) ≤ z := by
  have h : ∀ d ∈ insert a (partBlock x.1 b), z.1 a d := fun d hd => by
    rcases mem_insert.mp hd with rfl | hd
    · exact z.1.refl' _
    · exact z.1.trans' hz (hxz (mem_partBlock.mp hd))
  exact (glue_le_iff _).mpr ⟨hxz, fun d hd e he => z.1.trans' (z.1.symm' (h d hd)) (h e he)⟩

theorem glue_merge_le (hxz : x ≤ z) (hb : b ∈ blockMinima x.1) (hc : c ∈ blockMinima x.1)
    (hbc : b < c) (hz : z.1 b c) : x.glue _ (.merge hb hc hbc) ≤ z := by
  have h : ∀ d ∈ partBlock x.1 b ∪ partBlock x.1 c, z.1 b d := fun d hd => by
    rcases mem_union.mp hd with hd | hd
    · exact hxz (mem_partBlock.mp hd)
    · exact z.1.trans' hz (hxz (mem_partBlock.mp hd))
  exact (glue_le_iff _).mpr ⟨hxz, fun d hd e he => z.1.trans' (z.1.symm' (h d hd)) (h e he)⟩

/-- Two blocks of `x` with more than one element in the same block of `z` give a step. -/
theorem exists_merge_le (hxz : x ≤ z) (hb : b ∉ singletonPoints x.1) (hc : c ∉ singletonPoints x.1)
    (hz : z.1 b c) (hx : ¬ x.1 b c) : ∃ b' c', ∃ (hb : b' ∈ blockMinima x.1)
      (hc : c' ∈ blockMinima x.1) (h : b' < c'), x.glue _ (.merge hb hc h) ≤ z := by
  obtain ⟨b', hb', hbb'⟩ := exists_mem_blockMinima hb
  obtain ⟨c', hc', hcc'⟩ := exists_mem_blockMinima hc
  have hne' : b' ≠ c' := by
    rintro rfl
    exact hx (x.1.trans' hbb' (x.1.symm' hcc'))
  have hz : z.1 b' c' := z.1.trans' (z.1.symm' (hxz hbb')) (z.1.trans' hz (hxz hcc'))
  rcases lt_or_gt_of_ne hne' with h' | h'
  · exact ⟨_, _, hb', hc', h', glue_merge_le hxz hb' hc' h' hz⟩
  · exact ⟨_, _, hc', hb', h', glue_merge_le hxz hc' hb' h' (z.1.symm' hz)⟩

/-- Below every partition that is larger than `x` there is one that is given by a step. -/
theorem exists_isStep (h : x < z) : ∃ T, ∃ hT : IsStep x T, x.glue T hT ≤ z := by
  have hle : x ≤ z := h.le
  obtain ⟨a, b, hab, hab'⟩ : ∃ a b, z.1 a b ∧ ¬ x.1 a b := by
    by_contra hno
    push Not at hno
    exact h.not_ge fun a b => hno a b
  -- a singleton of `x` in a block of `z` with more than one element
  have key : ∀ a ∈ singletonPoints x.1, a ∉ singletonPoints z.1 →
      ∃ T, ∃ hT : IsStep x T, x.glue T hT ≤ z := fun a ha haz => by
    by_cases hex : ∃ b, z.1 a b ∧ b ∉ singletonPoints x.1
    · obtain ⟨b, hb, hbx⟩ := hex
      obtain ⟨c, hc, hbc⟩ := exists_mem_blockMinima hbx
      exact ⟨_, _, glue_add_le hle ha hc (z.1.trans' hb (hle hbc))⟩
    · push Not at hex
      obtain ⟨T, hT, hTk⟩ := exists_subset_card_eq (z.2 a haz)
      have hT' : ∀ d ∈ T, z.1 a d := fun d hd => mem_partBlock.mp (hT hd)
      exact ⟨T, _, glue_create_le hle (fun d hd => hex d (hT' d hd)) hTk
        fun d hd e he => z.1.trans' (z.1.symm' (hT' d hd)) (hT' e he)⟩
  have hne : b ≠ a := by
    rintro rfl
    exact hab' (x.1.refl' _)
  by_cases ha : a ∈ singletonPoints x.1
  · exact key a ha (notMem_singletonPoints_iff.mpr ⟨b, hab, hne⟩)
  by_cases hb : b ∈ singletonPoints x.1
  · exact key b hb (notMem_singletonPoints_iff.mpr ⟨a, z.1.symm' hab, hne.symm⟩)
  obtain ⟨_, _, _, _, _, h⟩ := exists_merge_le hle ha hb hab hab'
  exact ⟨_, _, h⟩

/-! ### Covering relations -/

variable (hk : 2 ≤ k)

include hk

theorem singletonPoints_glue (h : IsStep x T) :
    singletonPoints (x.glue T h).1 = singletonPoints x.1 \ T :=
  singletonPoints_glueBlocks (hT := h.isBlockUnion) (hk.trans h.le_card)

theorem mem_blockMinima_glue (h : IsStep x T) : a ∈ blockMinima (x.glue T h).1 ↔
    (a ∈ T ∧ ∀ b ∈ T, a ≤ b) ∨ a ∉ T ∧ a ∈ blockMinima x.1 :=
  mem_blockMinima_glueBlocks (hT := h.isBlockUnion) (hk.trans h.le_card)

theorem not_rel_of_isStep (h : IsStep x T) : ∃ a ∈ T, ∃ b ∈ T, ¬ x.1 a b := by
  cases h with
  | create hT hk' =>
    obtain ⟨a, ha, b, hb, hne⟩ := one_lt_card.mp (hk.trans hk'.ge)
    exact ⟨a, ha, b, hb, fun h => hne (mem_singletonPoints.mp (hT ha) b h).symm⟩
  | @add a b ha hb =>
    refine ⟨a, mem_insert_self _ _, b, mem_insert_of_mem (mem_partBlock.mpr (x.1.refl' b)),
      fun h => (mem_blockMinima.mp hb).1 ?_⟩
    rwa [mem_singletonPoints.mp ha b h]
  | @merge b c hb hc h =>
    exact ⟨b, mem_union_left _ (mem_partBlock.mpr (x.1.refl' b)), c,
      mem_union_right _ (mem_partBlock.mpr (x.1.refl' c)),
      fun h' => h.ne (eq_of_mem_blockMinima hb hc h')⟩

theorem lt_glue (h : IsStep x T) : x < x.glue T h := by
  refine lt_of_le_of_ne (le_glueBlocks (hT := h.isBlockUnion)) fun e => ?_
  obtain ⟨a, ha, b, hb, hab⟩ := not_rel_of_isStep hk h
  refine hab ?_
  rw [e]
  exact Or.inr ⟨ha, hb⟩

/-- A step inside another step is equal to it. -/
theorem IsStep.eq_of_subset {T' : Finset α} (h : IsStep x T) (h' : IsStep x T') (hs : T' ⊆ T) :
    T' = T := by
  have hdisj : ∀ {b c}, b ∈ blockMinima x.1 → c ∈ singletonPoints x.1 → c ∉ partBlock x.1 b :=
    fun hb hc h => notMem_singletonPoints_of_rel (mem_partBlock.mp h) (mem_blockMinima.mp hb).1 hc
  have hself : ∀ b, b ∈ partBlock x.1 b := fun b => mem_partBlock.mpr (x.1.refl' b)
  have hrel : ∀ {b c}, b ∈ blockMinima x.1 → c ∈ blockMinima x.1 → c ∈ partBlock x.1 b → b = c :=
    fun hb hc h => eq_of_mem_blockMinima hb hc (mem_partBlock.mp h)
  cases h' with
  | create hT' hk' =>
    cases h with
    | create hT hk'' => exact eq_of_subset_of_card_le hs (hk''.trans hk'.symm).le
    | @add a b ha hb =>
      obtain ⟨c, hc, d, hd, hne⟩ := one_lt_card.mp (hk.trans hk'.ge)
      have h₁ := (mem_insert.mp (hs hc)).resolve_right (hdisj hb (hT' hc))
      have h₂ := (mem_insert.mp (hs hd)).resolve_right (hdisj hb (hT' hd))
      exact (hne (h₁.trans h₂.symm)).elim
    | @merge b c hb hc h =>
      obtain ⟨d, hd, -⟩ := one_lt_card.mp (hk.trans hk'.ge)
      exact ((mem_union.mp (hs hd)).elim (hdisj hb (hT' hd)) (hdisj hc (hT' hd))).elim
  | @add a' b' ha' hb' =>
    have h₁ := hs (mem_insert_self _ _)
    have h₂ := hs (mem_insert_of_mem (hself b'))
    cases h with
    | create hT hk'' => exact ((mem_blockMinima.mp hb').1 (hT h₂)).elim
    | @add a b ha hb =>
      have h₃ := (mem_insert.mp h₁).resolve_right (hdisj hb ha')
      have h₄ : b' ≠ a := by
        rintro rfl
        exact (mem_blockMinima.mp hb').1 ha
      rw [h₃, hrel hb hb' ((mem_insert.mp h₂).resolve_left h₄)]
    | @merge b c hb hc h =>
      exact ((mem_union.mp h₁).elim (hdisj hb ha') (hdisj hc ha')).elim
  | @merge b' c' hb' hc' hlt' =>
    have h₁ := hs (mem_union_left _ (hself b'))
    have h₂ := hs (mem_union_right _ (hself c'))
    cases h with
    | create hT hk'' => exact ((mem_blockMinima.mp hb').1 (hT h₁)).elim
    | @add a b ha hb =>
      have h₃ : ∀ {d}, d ∈ blockMinima x.1 → d ∈ insert a (partBlock x.1 b) → b = d :=
        fun {d} hd hd' => hrel hb hd ((mem_insert.mp hd').resolve_left (by
          rintro rfl
          exact (mem_blockMinima.mp hd).1 ha))
      exact (hlt'.ne ((h₃ hb' h₁).symm.trans (h₃ hc' h₂))).elim
    | @merge b c hb hc h =>
      rcases mem_union.mp h₁ with h₁ | h₁ <;> rcases mem_union.mp h₂ with h₂ | h₂
      · exact (hlt'.ne ((hrel hb hb' h₁).symm.trans (hrel hb hc' h₂))).elim
      · rw [hrel hb hb' h₁, hrel hc hc' h₂]
      · rw [hrel hc hb' h₁, hrel hb hc' h₂] at h
        exact (h.not_gt hlt').elim
      · exact (hlt'.ne ((hrel hc hb' h₁).symm.trans (hrel hc hc' h₂))).elim

/-- **The steps are covering relations.** -/
theorem covBy_glue (h : IsStep x T) : x ⋖ x.glue T h := by
  refine ⟨lt_glue hk h, fun y h₁ h₂ => ?_⟩
  obtain ⟨T', hT', hle⟩ := exists_isStep h₁
  have h₃ := ((glue_le_iff hT').mp (hle.trans h₂.le)).2
  obtain ⟨a, ha, b, hb, hab⟩ := not_rel_of_isStep hk hT'
  have haT : a ∈ T := ((h₃ a ha b hb).resolve_left hab).1
  have hs : T' ⊆ T := fun d hd =>
    (glueBlocks_rel_of_mem (r := x.1) (hT := h.isBlockUnion) haT).mp (h₃ a ha d hd)
  obtain rfl := h.eq_of_subset hk hT' hs
  exact (hle.trans_lt h₂).false

/-- **The covering relations of the k-equal partition lattice.** -/
theorem covBy_iff : x ⋖ y ↔ ∃ T, ∃ hT : IsStep x T, y = x.glue T hT := by
  constructor
  · intro h
    obtain ⟨T, hT, hle⟩ := exists_isStep h.lt
    exact ⟨T, hT, ((h.eq_or_eq (lt_glue hk hT).le hle).resolve_left (lt_glue hk hT).ne').symm⟩
  · rintro ⟨T, hT, rfl⟩
    exact covBy_glue hk hT

theorem glue_injective {T' : Finset α} (h : IsStep x T) (h' : IsStep x T')
    (e : x.glue T h = x.glue T' h') : T = T' := by
  obtain ⟨a, ha, b, hb, hab⟩ := not_rel_of_isStep hk h
  have h₁ : (x.glue T' h').1 a b := e ▸ Or.inr ⟨ha, hb⟩
  have haT : a ∈ T' := (h₁.resolve_left hab).1
  refine h'.eq_of_subset hk h fun d hd => (glueBlocks_rel_of_mem (r := x.1) (hT := h'.isBlockUnion)
    haT).mp ?_
  exact (congrArg (fun y => y.1 a d) e).mp (Or.inr ⟨ha, hd⟩)

/-! ### The labeling -/

omit hk in
/-- **The labels of the k-equal partition lattice.** The first component is the largest singleton
of `x` that is not a singleton of `y`, and the second component is the largest element that is a
minimum of a block with more than one element of `x`, but not of `y`. The pairs are ordered
lexicographically, and `⊥` stands for the case that there is no such element. -/
noncomputable def stepLabel (x y : KEqualPartition α k) : WithBot α ×ₗ WithBot α :=
  toLex ((singletonPoints x.1 \ singletonPoints y.1).max, (blockMinima x.1 \ blockMinima y.1).max)

theorem stepLabel_glue_fst (h : IsStep x T) :
    (ofLex (stepLabel x (x.glue T h))).1 = (singletonPoints x.1 ∩ T).max := by
  rw [stepLabel, ofLex_toLex, singletonPoints_glue hk, sdiff_sdiff_right_self]

omit hk in
theorem singletonPoints_inter_partBlock (hb : b ∈ blockMinima x.1) :
    singletonPoints x.1 ∩ partBlock x.1 b = ∅ :=
  eq_empty_of_forall_notMem fun _ hc => notMem_singletonPoints_of_rel
    (mem_partBlock.mp (mem_inter.mp hc).2) (mem_blockMinima.mp hb).1 (mem_inter.mp hc).1

theorem stepLabel_create_fst (hT : T ⊆ singletonPoints x.1) (hk' : T.card = k) :
    (ofLex (stepLabel x (x.glue T (.create hT hk')))).1 = T.max := by
  rw [stepLabel_glue_fst hk, inter_eq_right.mpr hT]

theorem stepLabel_add_fst (ha : a ∈ singletonPoints x.1) (hb : b ∈ blockMinima x.1) :
    (ofLex (stepLabel x (x.glue _ (.add ha hb)))).1 = (a : WithBot α) := by
  rw [stepLabel_glue_fst hk, inter_insert_of_mem ha, singletonPoints_inter_partBlock hb,
    insert_empty_eq, max_singleton]

/-- If two blocks are merged, the larger one of the two minima is no longer a minimum. -/
theorem blockMinima_merge (hb : b ∈ blockMinima x.1) (hc : c ∈ blockMinima x.1) (h : b < c) :
    blockMinima (x.glue _ (.merge hb hc h)).1 = (blockMinima x.1).erase c := by
  ext d
  rw [mem_blockMinima_glue hk, mem_erase]
  have hbT : b ∈ partBlock x.1 b ∪ partBlock x.1 c :=
    mem_union_left _ (mem_partBlock.mpr (x.1.refl' b))
  constructor
  · rintro (⟨hd, hmin⟩ | ⟨hd, hd'⟩)
    · have hdb := hmin b hbT
      rcases mem_union.mp hd with hd | hd
      · obtain rfl := hdb.antisymm ((mem_blockMinima.mp hb).2 d (mem_partBlock.mp hd))
        exact ⟨h.ne, hb⟩
      · exact (((mem_blockMinima.mp hc).2 d (mem_partBlock.mp hd)).trans hdb |>.not_gt h).elim
    · refine ⟨?_, hd'⟩
      rintro rfl
      exact hd (mem_union_right _ (mem_partBlock.mpr (x.1.refl' d)))
  · rintro ⟨hne, hd⟩
    by_cases hdT : d ∈ partBlock x.1 b ∪ partBlock x.1 c
    · refine Or.inl ⟨hdT, fun e he => ?_⟩
      obtain rfl : b = d := by
        rcases mem_union.mp hdT with h' | h'
        · exact eq_of_mem_blockMinima hb hd (mem_partBlock.mp h')
        · exact (hne (eq_of_mem_blockMinima hc hd (mem_partBlock.mp h')).symm).elim
      rcases mem_union.mp he with he | he
      · exact (mem_blockMinima.mp hd).2 e (mem_partBlock.mp he)
      · exact h.le.trans ((mem_blockMinima.mp hc).2 e (mem_partBlock.mp he))
    · exact Or.inr ⟨hdT, hd⟩

theorem singletonPoints_merge (hb : b ∈ blockMinima x.1) (hc : c ∈ blockMinima x.1) (h : b < c) :
    singletonPoints (x.glue _ (.merge hb hc h)).1 = singletonPoints x.1 := by
  rw [singletonPoints_glue hk, Finset.sdiff_eq_self_iff_disjoint, disjoint_iff_inter_eq_empty,
    inter_union_distrib_left, singletonPoints_inter_partBlock hb,
    singletonPoints_inter_partBlock hc, empty_union]

theorem stepLabel_merge (hb : b ∈ blockMinima x.1) (hc : c ∈ blockMinima x.1) (h : b < c) :
    stepLabel x (x.glue _ (.merge hb hc h)) = toLex (⊥, (c : WithBot α)) := by
  rw [stepLabel, singletonPoints_merge hk hb hc h, blockMinima_merge hk hb hc h, sdiff_self,
    sdiff_erase_self hc, max_singleton]
  rfl

/-! ### The labeling is an EL-labeling -/

omit hk [Fintype α] in
theorem lt_of_fst_lt {p q : WithBot α ×ₗ WithBot α} (h : (ofLex p).1 < (ofLex q).1) : p < q :=
  Prod.Lex.lt_iff.mpr (Or.inl h)

omit hk [Fintype α] in
theorem not_lt_of_fst_lt {p q : WithBot α ×ₗ WithBot α} (h : (ofLex q).1 < (ofLex p).1) :
    ¬ p < q := (lt_of_fst_lt h).not_gt

/-- The condition on the first steps for the intervals in which two blocks with more than one
element have to be merged. -/
theorem exists_first_step_merge (hxz : x ≤ z) (hex : ∃ b ∈ blockMinima x.1, ∃ c ∈ blockMinima x.1,
    b < c ∧ z.1 b c) : ∃ a, x ⋖ a ∧ a ≤ z ∧ (∀ b, a ⋖ b → b ≤ z → stepLabel x a < stepLabel a b) ∧
      ∀ b, x ⋖ b → b ≤ z → b ≠ a → stepLabel x a < stepLabel x b ∧
        ∃ w, b ⋖ w ∧ w ≤ z ∧ ¬ stepLabel x b < stepLabel b w := by
  classical
  let E := (blockMinima x.1).filter fun c => ∃ b ∈ blockMinima x.1, b < c ∧ z.1 b c
  have hE : E.Nonempty := by
    obtain ⟨b, hb, c, hc, h⟩ := hex
    exact ⟨c, mem_filter.mpr ⟨hc, b, hb, h⟩⟩
  obtain ⟨hc, b, hb, hbc, hzbc⟩ := mem_filter.mp (E.min'_mem hE)
  have hmin : ∀ b' ∈ blockMinima x.1, ∀ c' ∈ blockMinima x.1, b' < c' → z.1 b' c' →
      E.min' hE ≤ c' := fun b' hb' c' hc' h h' => E.min'_le _ (mem_filter.mpr ⟨hc', b', hb', h, h'⟩)
  generalize E.min' hE = c at hc hbc hzbc hmin
  -- the other block is determined by `c`
  have huniq : ∀ b' ∈ blockMinima x.1, b' < c → z.1 b' c → b' = b := fun b' hb' h h' => by
    have hz : z.1 b b' := z.1.trans' hzbc (z.1.symm' h')
    rcases lt_trichotomy b' b with hlt | rfl | hlt
    · exact ((hmin b' hb' b hb hlt (z.1.symm' hz)).not_gt hbc).elim
    · rfl
    · exact ((hmin b hb b' hb' hlt hz).not_gt h).elim
  refine ⟨_, covBy_glue hk (.merge hb hc hbc), glue_merge_le hxz hb hc hbc hzbc,
    fun w hw hwz => ?_, fun y hy hyz hne => ?_⟩
  · obtain ⟨T', hT', rfl⟩ := (covBy_iff hk).mp hw
    rw [stepLabel_merge hk hb hc hbc]
    have hcons : ∀ e : α, (ofLex (stepLabel (x.glue _ (.merge hb hc hbc))
        ((x.glue _ (.merge hb hc hbc)).glue T' hT'))).1 = e →
        toLex (⊥, (c : WithBot α)) < stepLabel (x.glue _ (.merge hb hc hbc))
        ((x.glue _ (.merge hb hc hbc)).glue T' hT') := fun e he =>
      lt_of_fst_lt (by rw [he]; exact WithBot.bot_lt_coe e)
    cases hT' with
    | create hT hk' =>
      obtain ⟨e, he⟩ := max_of_nonempty (card_pos.mp (by omega : 0 < T'.card))
      exact hcons e ((stepLabel_create_fst hk hT hk').trans he)
    | add ha' hb' => exact hcons _ (stepLabel_add_fst hk ha' hb')
    | @merge b' c' hb' hc' h' =>
      rw [stepLabel_merge hk hb' hc' h']
      have hz : z.1 b' c' := ((glue_le_iff _).mp hwz).2 b'
        (mem_union_left _ (mem_partBlock.mpr (Setoid.refl' _ b'))) c'
        (mem_union_right _ (mem_partBlock.mpr (Setoid.refl' _ c')))
      rw [blockMinima_merge hk hb hc hbc, mem_erase] at hb' hc'
      have hlt : c < c' := lt_of_le_of_ne (hmin b' hb'.2 c' hc'.2 h' hz) hc'.1.symm
      exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, WithBot.coe_lt_coe.mpr hlt⟩)
  · obtain ⟨T, hT, rfl⟩ := (covBy_iff hk).mp hy
    have hT' := ((glue_le_iff hT).mp hyz).2
    have hb' := (mem_blockMinima.mp hb).1
    have hc' := (mem_blockMinima.mp hc).1
    have hself : ∀ b, b ∈ partBlock x.1 b := fun b => mem_partBlock.mpr (x.1.refl' b)
    -- a step in which `b` and `c` are not joined
    have hmerge : ∀ e : α, (ofLex (stepLabel x (x.glue T hT))).1 = e → ¬ (b ∈ T ∧ c ∈ T) →
        toLex (⊥, (c : WithBot α)) < stepLabel x (x.glue T hT) ∧
        ∃ w, x.glue T hT ⋖ w ∧ w ≤ z ∧
          ¬ stepLabel x (x.glue T hT) < stepLabel (x.glue T hT) w := fun e he hbcT => by
      refine ⟨lt_of_fst_lt (by rw [he]; exact WithBot.bot_lt_coe e), ?_⟩
      obtain ⟨b₁, c₁, hb₁, hc₁, h₁, hle⟩ := exists_merge_le hyz (b := b) (c := c)
        (fun h => hb' (singletonPoints_anti (lt_glue hk hT).le h))
        (fun h => hc' (singletonPoints_anti (lt_glue hk hT).le h)) hzbc
        fun h => h.elim (fun h => hbc.ne (eq_of_mem_blockMinima hb hc h)) hbcT
      refine ⟨_, covBy_glue hk _, hle, not_lt_of_fst_lt ?_⟩
      rw [stepLabel_merge hk hb₁ hc₁ h₁, he]
      exact WithBot.bot_lt_coe e
    rw [stepLabel_merge hk hb hc hbc]
    cases hT with
    | create hTs hk' =>
      obtain ⟨e, he⟩ := max_of_nonempty (card_pos.mp (by omega : 0 < T.card))
      exact hmerge e ((stepLabel_create_fst hk hTs hk').trans he) fun h => hb' (hTs h.1)
    | @add a₁ b₁ ha₁ hb₁ =>
      refine hmerge a₁ (stepLabel_add_fst hk ha₁ hb₁) fun h => ?_
      have h₂ : ∀ {d}, d ∈ blockMinima x.1 → d ∈ insert a₁ (partBlock x.1 b₁) → b₁ = d :=
        fun {d} hd hd' => eq_of_mem_blockMinima hb₁ hd (mem_partBlock.mp
          ((mem_insert.mp hd').resolve_left (by
            rintro rfl
            exact (mem_blockMinima.mp hd).1 ha₁)))
      exact hbc.ne ((h₂ hb h.1).symm.trans (h₂ hc h.2))
    | @merge b₁ c₁ hb₁ hc₁ h₁ =>
      have hz₁ : z.1 b₁ c₁ := hT' b₁ (mem_union_left _ (hself b₁)) c₁ (mem_union_right _ (hself c₁))
      have hcc : c < c₁ := by
        refine lt_of_le_of_ne (hmin b₁ hb₁ c₁ hc₁ h₁ hz₁) ?_
        rintro rfl
        obtain rfl := huniq b₁ hb₁ h₁ hz₁
        exact hne rfl
      rw [stepLabel_merge hk hb₁ hc₁ h₁]
      refine ⟨Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, WithBot.coe_lt_coe.mpr hcc⟩), ?_⟩
      have hb₂ : b ∈ blockMinima (x.glue _ (.merge hb₁ hc₁ h₁)).1 := by
        rw [blockMinima_merge hk hb₁ hc₁ h₁]
        exact mem_erase.mpr ⟨(hbc.trans hcc).ne, hb⟩
      have hc₂ : c ∈ blockMinima (x.glue _ (.merge hb₁ hc₁ h₁)).1 := by
        rw [blockMinima_merge hk hb₁ hc₁ h₁]
        exact mem_erase.mpr ⟨hcc.ne, hc⟩
      refine ⟨_, covBy_glue hk (.merge hb₂ hc₂ hbc), glue_merge_le hyz hb₂ hc₂ hbc hzbc, ?_⟩
      rw [stepLabel_merge hk hb₂ hc₂ hbc]
      exact fun h => (Prod.Lex.lt_iff.mp h).elim (lt_irrefl _) fun h =>
        (WithBot.coe_lt_coe.mp h.2).not_gt hcc

/-- A step that adds a singleton to a block of `x` with more than one element. -/
theorem exists_covBy_add (hxz : x ≤ z) (ha : a ∈ singletonPoints x.1)
    (hb : b ∉ singletonPoints x.1) (hz : z.1 a b) :
    ∃ y, x ⋖ y ∧ y ≤ z ∧ (ofLex (stepLabel x y)).1 = (a : WithBot α) := by
  obtain ⟨c, hc, hbc⟩ := exists_mem_blockMinima hb
  exact ⟨_, covBy_glue hk (.add ha hc), glue_add_le hxz ha hc (z.1.trans' hz (hxz hbc)),
    stepLabel_add_fst hk ha hc⟩

/-- The condition on the first steps for the intervals in which no blocks with more than one element
have to be merged. -/
theorem exists_first_step_of_not_merge (hxz : x < z)
    (hno : ∀ b ∉ singletonPoints x.1, ∀ c ∉ singletonPoints x.1, z.1 b c → x.1 b c) :
    ∃ a, x ⋖ a ∧ a ≤ z ∧ (∀ b, a ⋖ b → b ≤ z → stepLabel x a < stepLabel a b) ∧
      ∀ b, x ⋖ b → b ≤ z → b ≠ a → stepLabel x a < stepLabel x b ∧
        ∃ w, b ⋖ w ∧ w ≤ z ∧ ¬ stepLabel x b < stepLabel b w := by
  classical
  have hle : x ≤ z := hxz.le
  -- a step whose label is minimal
  let E : Set (WithBot α) := {e | ∃ T, ∃ hT : IsStep x T, x.glue T hT ≤ z ∧
    (singletonPoints x.1 ∩ T).max = e}
  have hE : E.Nonempty := by
    obtain ⟨T, hT, h⟩ := exists_isStep hxz
    exact ⟨_, T, hT, h, rfl⟩
  obtain ⟨m, ⟨T₀, hT₀, hT₀z, rfl⟩, hmin⟩ := WellFounded.has_min
    (wellFounded_lt (α := WithBot α)) E hE
  have hmin' : ∀ T (hT : IsStep x T), x.glue T hT ≤ z →
      (singletonPoints x.1 ∩ T₀).max ≤ (singletonPoints x.1 ∩ T).max := fun T hT h =>
    not_lt.mp (hmin _ ⟨T, hT, h, rfl⟩)
  have hrel₀ := ((glue_le_iff hT₀).mp hT₀z).2
  -- two different blocks with more than one element are in different blocks of `z`
  have hmerge : ∀ {b c}, b ∈ blockMinima x.1 → c ∈ blockMinima x.1 → b < c → ¬ z.1 b c :=
    fun {b c} hb hc h h' => h.ne (eq_of_mem_blockMinima hb hc
      (hno b (mem_blockMinima.mp hb).1 c (mem_blockMinima.mp hc).1 h'))
  -- the label of the step
  obtain ⟨e, he, heT₀, heS⟩ : ∃ e : α, (singletonPoints x.1 ∩ T₀).max = e ∧ e ∈ T₀ ∧
      e ∈ singletonPoints x.1 := by
    have hne : (singletonPoints x.1 ∩ T₀).Nonempty := by
      cases hT₀ with
      | create hT hk' =>
        rw [inter_eq_right.mpr hT]
        exact card_pos.mp (by omega)
      | add ha hb => exact ⟨_, mem_inter.mpr ⟨ha, mem_insert_self _ _⟩⟩
      | merge hb hc h => exact (hmerge hb hc h (hrel₀ _ (mem_union_left _
          (mem_partBlock.mpr (x.1.refl' _))) _ (mem_union_right _
          (mem_partBlock.mpr (x.1.refl' _))))).elim
    obtain ⟨e, he⟩ := max_of_nonempty hne
    have h := mem_inter.mp (mem_of_max he)
    exact ⟨e, he, h.2, h.1⟩
  rw [he] at hmin'
  have hD : ∀ a ∈ singletonPoints x.1, ∀ b ∉ singletonPoints x.1, z.1 a b → e ≤ a :=
    fun a ha b hb hz => by
      obtain ⟨c, hc, hbc⟩ := exists_mem_blockMinima hb
      have h := hmin' _ (.add ha hc) (glue_add_le hle ha hc (z.1.trans' hz (hle hbc)))
      rw [inter_insert_of_mem ha, singletonPoints_inter_partBlock hc, insert_empty_eq,
        max_singleton] at h
      exact WithBot.coe_le_coe.mp h
  have hC : ∀ T ⊆ singletonPoints x.1, T.card = k → (∀ a ∈ T, ∀ b ∈ T, z.1 a b) →
      ∃ t ∈ T, e ≤ t := fun T hT hk' hz => by
    have h := hmin' _ (.create hT hk') (glue_create_le hle hT hk' hz)
    rw [inter_eq_right.mpr hT] at h
    obtain ⟨t, ht⟩ := max_of_nonempty (card_pos.mp (by omega : 0 < T.card))
    rw [ht] at h
    exact ⟨t, mem_of_max ht, WithBot.coe_le_coe.mp h⟩
  -- the elements of a new block are not related to blocks with more than one element
  have hnew : T₀ ⊆ singletonPoints x.1 → T₀.card = k →
      (∀ t ∈ T₀, t ≤ e) ∧ (∀ t ∈ T₀, ∀ b, z.1 t b → b ∈ singletonPoints x.1) ∧
      ∀ t ∈ singletonPoints x.1, t ∉ T₀ → z.1 e t → e < t := fun hT hk' => by
    have h₁ : ∀ t ∈ T₀, t ≤ e := fun t ht => WithBot.coe_le_coe.mp
      (he ▸ le_max (mem_inter.mpr ⟨hT ht, ht⟩))
    refine ⟨h₁, fun t ht b hb => ?_, fun t ht htT hz => ?_⟩
    · by_contra hbS
      obtain ⟨u, hu, hue⟩ := exists_mem_ne (by omega : 1 < T₀.card) e
      exact hue ((h₁ u hu).antisymm (hD u (hT hu) b hbS (z.1.trans' (hrel₀ u hu t ht) hb)))
    · have hzt : ∀ u ∈ insert t (T₀.erase e), z.1 e u := fun u hu => by
        rcases mem_insert.mp hu with rfl | hu
        · exact hz
        · exact hrel₀ e heT₀ u (mem_of_mem_erase hu)
      obtain ⟨u, hu, heu⟩ := hC (insert t (T₀.erase e))
        (insert_subset ht ((erase_subset _ _).trans hT))
        (by rw [card_insert_of_notMem fun h => htT (mem_of_mem_erase h),
          card_erase_of_mem heT₀]; omega)
        fun u hu v hv => z.1.trans' (z.1.symm' (hzt u hu)) (hzt v hv)
      rcases mem_insert.mp hu with rfl | hu
      · exact lt_of_le_of_ne heu fun h => htT (h ▸ heT₀)
      · exact (ne_of_mem_erase hu ((h₁ u (mem_of_mem_erase hu)).antisymm heu)).elim
  refine ⟨_, covBy_glue hk hT₀, hT₀z, fun w hw hwz => ?_, fun y hy hyz hne => ?_⟩
  · -- the steps after the first one have larger labels
    obtain ⟨T', hT', rfl⟩ := (covBy_iff hk).mp hw
    have hrel := ((glue_le_iff hT').mp hwz).2
    refine lt_of_fst_lt ?_
    rw [stepLabel_glue_fst hk hT₀, he, stepLabel_glue_fst hk hT']
    have hS := singletonPoints_glue hk hT₀
    -- a singleton is not added to the new block with a smaller label
    have hadd : ∀ a' ∈ singletonPoints x.1, a' ∉ T₀ → ∀ b' ∉ singletonPoints (x.glue T₀ hT₀).1,
        z.1 a' b' → e < a' := fun a' ha' haT b' hb' hz => by
      by_cases hbS : b' ∈ singletonPoints x.1
      · have hbT : b' ∈ T₀ := by
          by_contra h
          exact hb' (hS ▸ mem_sdiff.mpr ⟨hbS, h⟩)
        have hz' : z.1 e a' := z.1.trans' (hrel₀ e heT₀ b' hbT) (z.1.symm' hz)
        cases hT₀ with
        | create hT hk' => exact (hnew hT hk').2.2 a' ha' haT hz'
        | @add a b ha hb =>
          refine lt_of_le_of_ne (hD a' ha' b (mem_blockMinima.mp hb).1 (z.1.trans' (z.1.symm' hz')
            (hrel₀ e heT₀ b (mem_insert_of_mem (mem_partBlock.mpr (x.1.refl' b)))))) ?_
          rintro rfl
          exact haT heT₀
        | merge hb hc h => exact (hmerge hb hc h (hrel₀ _ (mem_union_left _
            (mem_partBlock.mpr (x.1.refl' _))) _ (mem_union_right _
            (mem_partBlock.mpr (x.1.refl' _))))).elim
      · refine lt_of_le_of_ne (hD a' ha' b' hbS hz) ?_
        rintro rfl
        exact haT heT₀
    -- after the first step no blocks have to be merged
    have hno' : ∀ p ∈ singletonPoints x.1, p ∈ T₀ → ∀ q ∉ singletonPoints (x.glue T₀ hT₀).1,
        z.1 p q → q ∈ T₀ := fun p hp hpT q hq hz => by
      by_contra hqT
      have hqS : q ∉ singletonPoints x.1 := fun h => hq (hS ▸ mem_sdiff.mpr ⟨h, hqT⟩)
      cases hT₀ with
      | create hT hk' => exact hqS ((hnew hT hk').2.1 p hpT q hz)
      | @add a b ha hb =>
        have hbT : b ∈ insert a (partBlock x.1 b) :=
          mem_insert_of_mem (mem_partBlock.mpr (x.1.refl' b))
        exact hqT (mem_insert_of_mem (mem_partBlock.mpr (hno b (mem_blockMinima.mp hb).1 q hqS
          (z.1.trans' (hrel₀ b hbT p hpT) hz))))
      | merge hb hc h => exact (hmerge hb hc h (hrel₀ _ (mem_union_left _
          (mem_partBlock.mpr (x.1.refl' _))) _ (mem_union_right _
          (mem_partBlock.mpr (x.1.refl' _))))).elim
    cases hT' with
    | create hT hk' =>
      rw [inter_eq_right.mpr hT]
      have hT'S : T' ⊆ singletonPoints x.1 := fun t ht => (mem_sdiff.mp (hS ▸ hT ht)).1
      obtain ⟨t, ht, het⟩ := hC T' hT'S hk' hrel
      refine lt_of_lt_of_le (WithBot.coe_lt_coe.mpr (lt_of_le_of_ne het ?_)) (le_max ht)
      rintro rfl
      exact (mem_sdiff.mp (hS ▸ hT ht)).2 heT₀
    | @add a' b' ha' hb' =>
      rw [inter_insert_of_mem ha', singletonPoints_inter_partBlock hb', insert_empty_eq,
        max_singleton]
      have ha := mem_sdiff.mp (hS ▸ ha')
      exact WithBot.coe_lt_coe.mpr (hadd a' ha.1 ha.2 b' (mem_blockMinima.mp hb').1
        (hrel _ (mem_insert_self _ _) _ (mem_insert_of_mem
          (mem_partBlock.mpr (Setoid.refl' _ b')))))
    | @merge b' c' hb' hc' h' =>
      exfalso
      have hz : z.1 b' c' := hrel b' (mem_union_left _ (mem_partBlock.mpr (Setoid.refl' _ b'))) c'
        (mem_union_right _ (mem_partBlock.mpr (Setoid.refl' _ c')))
      refine h'.ne (eq_of_mem_blockMinima hb' hc' ?_)
      have hb := (mem_blockMinima.mp hb').1
      have hc := (mem_blockMinima.mp hc').1
      have hmem : ∀ {p}, p ∈ singletonPoints x.1 → p ∉ singletonPoints (x.glue T₀ hT₀).1 →
          p ∈ T₀ := fun {p} hp hp' => by
        by_contra h
        exact hp' (hS ▸ mem_sdiff.mpr ⟨hp, h⟩)
      by_cases hbS : b' ∈ singletonPoints x.1
      · exact Or.inr ⟨hmem hbS hb, hno' b' hbS (hmem hbS hb) c' hc hz⟩
      · by_cases hcS : c' ∈ singletonPoints x.1
        · exact Or.inr ⟨hno' c' hcS (hmem hcS hc) b' hb (z.1.symm' hz), hmem hcS hc⟩
        · exact Or.inl (hno b' hbS c' hcS hz)
  · -- the other first steps
    obtain ⟨T, hT, rfl⟩ := (covBy_iff hk).mp hy
    have hrel := ((glue_le_iff hT).mp hyz).2
    have hS := singletonPoints_glue hk hT
    have hTne : T ≠ T₀ := by
      rintro rfl
      exact hne rfl
    -- it is sufficient that the label is larger and that there is a step with a smaller label
    suffices h : ∃ f : α, (singletonPoints x.1 ∩ T).max = f ∧ e < f ∧ ∃ w, x.glue T hT ⋖ w ∧
        w ≤ z ∧ (ofLex (stepLabel (x.glue T hT) w)).1 < (f : WithBot α) by
      obtain ⟨f, hf, hef, w, hw, hwz, h⟩ := h
      refine ⟨lt_of_fst_lt ?_, w, hw, hwz, not_lt_of_fst_lt ?_⟩
      · rw [stepLabel_glue_fst hk, stepLabel_glue_fst hk, he, hf]
        exact WithBot.coe_lt_coe.mpr hef
      · rwa [stepLabel_glue_fst hk, hf]
    -- the first step is still possible if it is disjoint from the other one
    have hcreate : ∀ f : α, T₀ ⊆ singletonPoints x.1 → T₀.card = k → e < f → Disjoint T₀ T →
        ∃ w, x.glue T hT ⋖ w ∧ w ≤ z ∧
          (ofLex (stepLabel (x.glue T hT) w)).1 < (f : WithBot α) := fun f hT₀S hk' hef hd => by
      have hsub : T₀ ⊆ singletonPoints (x.glue T hT).1 := fun t ht =>
        hS ▸ mem_sdiff.mpr ⟨hT₀S ht, disjoint_left.mp hd ht⟩
      refine ⟨_, covBy_glue hk (.create hsub hk'), glue_create_le hyz hsub hk' hrel₀, ?_⟩
      rw [stepLabel_create_fst hk hsub hk']
      rw [inter_eq_right.mpr hT₀S] at he
      rw [he]
      exact WithBot.coe_lt_coe.mpr hef
    have hself : ∀ b, b ∈ partBlock x.1 b := fun b => mem_partBlock.mpr (x.1.refl' b)
    cases hT with
    | create hTS hk₁ =>
      obtain ⟨f, hf⟩ := max_of_nonempty (card_pos.mp (by omega : 0 < T.card))
      have hfT := mem_of_max hf
      refine ⟨f, by rw [inter_eq_right.mpr hTS, hf], ?_⟩
      have hlef : ∀ t ∈ T, t ≤ f := fun t ht => WithBot.coe_le_coe.mp (hf ▸ le_max ht)
      obtain ⟨t, ht, het⟩ := hC T hTS hk₁ hrel
      have hef := het.trans (hlef t ht)
      cases hT₀ with
      | create hT₀S hk₀ =>
        obtain ⟨h₁, h₂, h₃⟩ := hnew hT₀S hk₀
        have hlt : e < f := by
          refine lt_of_le_of_ne hef ?_
          rintro rfl
          obtain ⟨u, hu, huT⟩ := not_subset.mp fun h : T ⊆ T₀ =>
            hTne (eq_of_subset_of_card_le h (hk₀.trans hk₁.symm).le)
          exact ((h₃ u (hTS hu) huT (hrel _ hfT u hu)).not_ge (hlef u hu)).elim
        refine ⟨hlt, ?_⟩
        by_cases hd : Disjoint T₀ T
        · exact hcreate f hT₀S hk₀ hlt hd
        · obtain ⟨p, hp₀, hp⟩ := not_disjoint_iff.mp hd
          obtain ⟨u, hu, huT⟩ := not_subset.mp fun h : T₀ ⊆ T =>
            hTne (eq_of_subset_of_card_le h (hk₁.trans hk₀.symm).le).symm
          obtain ⟨w, hw, hwz, h⟩ := exists_covBy_add hk hyz (a := u) (b := p)
            (hS ▸ mem_sdiff.mpr ⟨hT₀S hu, huT⟩) (fun h => (mem_sdiff.mp (hS ▸ h)).2 hp)
            (hrel₀ u hu p hp₀)
          exact ⟨w, hw, hwz, h ▸ WithBot.coe_lt_coe.mpr ((h₁ u hu).trans_lt hlt)⟩
      | @add a₀ b₀ ha₀ hb₀ =>
        have hbS := (mem_blockMinima.mp hb₀).1
        have hzb : z.1 e b₀ := hrel₀ e heT₀ b₀ (mem_insert_of_mem (hself b₀))
        have hlt : e < f := by
          refine lt_of_le_of_ne hef ?_
          rintro rfl
          obtain ⟨u, hu, hue⟩ := exists_mem_ne (by omega : 1 < T.card) e
          exact hue ((hlef u hu).antisymm (hD u (hTS hu) b₀ hbS
            (z.1.trans' (hrel u hu _ hfT) hzb)))
        refine ⟨hlt, ?_⟩
        have hb' : b₀ ∉ singletonPoints (x.glue T (.create hTS hk₁)).1 := fun h =>
          hbS (mem_sdiff.mp (hS ▸ h)).1
        by_cases heT : e ∈ T
        · obtain ⟨b₁, c₁, hb₁, hc₁, h₁, hle₁⟩ := exists_merge_le hyz (b := e) (c := b₀)
            (fun h => (mem_sdiff.mp (hS ▸ h)).2 heT) hb' hzb
            fun h => h.elim (fun h => hbS (mem_singletonPoints.mp heS b₀ h ▸ heS))
              fun h => hbS (hTS h.2)
          refine ⟨_, covBy_glue hk _, hle₁, ?_⟩
          rw [stepLabel_merge hk hb₁ hc₁ h₁]
          exact WithBot.bot_lt_coe f
        · obtain ⟨w, hw, hwz, h⟩ := exists_covBy_add hk hyz (a := e) (b := b₀)
            (hS ▸ mem_sdiff.mpr ⟨heS, heT⟩) hb' hzb
          exact ⟨w, hw, hwz, h ▸ WithBot.coe_lt_coe.mpr hlt⟩
      | merge hb hc h => exact (hmerge hb hc h (hrel₀ _ (mem_union_left _ (hself _)) _
          (mem_union_right _ (hself _)))).elim
    | @add a b ha hb =>
      have hbS := (mem_blockMinima.mp hb).1
      have hzab : z.1 a b := hrel a (mem_insert_self _ _) b (mem_insert_of_mem (hself b))
      have hea : e ≤ a := hD a ha b hbS hzab
      refine ⟨a, by rw [inter_insert_of_mem ha, singletonPoints_inter_partBlock hb,
        insert_empty_eq, max_singleton], ?_⟩
      cases hT₀ with
      | create hT₀S hk₀ =>
        obtain ⟨h₁, h₂, -⟩ := hnew hT₀S hk₀
        have haT₀ : a ∉ T₀ := fun h => hbS (h₂ a h b hzab)
        have hlt : e < a := lt_of_le_of_ne hea (by
          rintro rfl
          exact haT₀ heT₀)
        refine ⟨hlt, hcreate a hT₀S hk₀ hlt (disjoint_left.mpr fun t ht ht' => ?_)⟩
        rcases mem_insert.mp ht' with rfl | ht'
        · exact haT₀ ht
        · exact notMem_singletonPoints_of_rel (mem_partBlock.mp ht') hbS (hT₀S ht)
      | @add a₀ b₀ ha₀ hb₀ =>
        have hea₀ : e = a₀ := by
          rw [inter_insert_of_mem ha₀, singletonPoints_inter_partBlock hb₀, insert_empty_eq,
            max_singleton] at he
          exact (WithBot.coe_injective he).symm
        subst hea₀
        have hzb : z.1 e b₀ := hrel₀ e heT₀ b₀ (mem_insert_of_mem (hself b₀))
        have hlt : e < a := by
          refine lt_of_le_of_ne hea ?_
          rintro rfl
          rw [eq_of_mem_blockMinima hb hb₀ (hno b hbS b₀ (mem_blockMinima.mp hb₀).1
            (z.1.trans' (z.1.symm' hzab) hzb))] at hTne
          exact hTne rfl
        refine ⟨hlt, ?_⟩
        have heT : e ∉ insert a (partBlock x.1 b) := fun h => by
          rcases mem_insert.mp h with h | h
          · exact hlt.ne h
          · exact notMem_singletonPoints_of_rel (mem_partBlock.mp h) hbS heS
        obtain ⟨w, hw, hwz, h⟩ := exists_covBy_add hk hyz (a := e) (b := b₀)
          (hS ▸ mem_sdiff.mpr ⟨heS, heT⟩)
          (fun h => (mem_blockMinima.mp hb₀).1 (mem_sdiff.mp (hS ▸ h)).1) hzb
        exact ⟨w, hw, hwz, h ▸ WithBot.coe_lt_coe.mpr hlt⟩
      | merge hb hc h => exact (hmerge hb hc h (hrel₀ _ (mem_union_left _ (hself _)) _
          (mem_union_right _ (hself _)))).elim
    | merge hb hc h => exact (hmerge hb hc h (hrel _ (mem_union_left _ (hself _)) _
        (mem_union_right _ (hself _)))).elim

/-- **The k-equal partition lattice is EL-shellable** (Björner and Wachs), for all `k ≥ 2`. The
labels are given by `stepLabel`. -/
theorem isELLabeling_stepLabel :
    IsELLabeling (edgeLabeling (stepLabel : KEqualPartition α k → KEqualPartition α k → _)) := by
  classical
  have h : ∀ x : KEqualPartition α k,
      IsCLLabeling (ofArrowLabeling x (edgeLabeling stepLabel)) := by
    intro x
    induction x using WellFoundedGT.induction with
    | ind x ih =>
      refine isCLLabeling_of_first_step (fun a ha => ih a ha.lt) fun z hxz => ?_
      have hstep : ∃ a, x ⋖ a ∧ a ≤ z ∧ (∀ b, a ⋖ b → b ≤ z → stepLabel x a < stepLabel a b) ∧
          ∀ b, x ⋖ b → b ≤ z → b ≠ a → stepLabel x a < stepLabel x b ∧
            ∃ w, b ⋖ w ∧ w ≤ z ∧ ¬ stepLabel x b < stepLabel b w := by
        by_cases hex : ∃ b ∈ blockMinima x.1, ∃ c ∈ blockMinima x.1, b < c ∧ z.1 b c
        · exact exists_first_step_merge hk hxz.le hex
        · refine exists_first_step_of_not_merge hk hxz fun b hb c hc hz => ?_
          by_contra hbc
          obtain ⟨b', c', hb', hc', h, hle⟩ := exists_merge_le hxz.le hb hc hz hbc
          exact hex ⟨b', hb', c', hc', h, ((glue_le_iff _).mp hle).2 b' (mem_union_left _
            (mem_partBlock.mpr (x.1.refl' b'))) c' (mem_union_right _
            (mem_partBlock.mpr (x.1.refl' c')))⟩
      obtain ⟨a, ha, haz, h₁, h₂⟩ := hstep
      refine ⟨a, ha, haz, fun b hb hbz => h₁ b hb hbz, fun b hb hbz hne => ?_⟩
      obtain ⟨h₃, w, hw, hwz, h₄⟩ := h₂ b hb hbz hne
      exact ⟨h₃, w, hw, hwz, h₄⟩
  exact (isCLLabeling_ofArrowLabeling_iff (s := (⊥ : KEqualPartition α k)) fun x =>
    let ⟨r, hr, _⟩ := exists_isSaturated (CategoryTheory.homOfLE (bot_le : ⊥ ≤ x))
    ⟨r, hr⟩).mp (h ⊥)

end KEqualPartition

end TopComb.LexShelling
