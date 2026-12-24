module

public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Grade
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Order.Setoid.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The partition lattice

The lattice of the partitions of a set `V`, ordered by refinement, is the lattice `Setoid V` of
equivalence relations: `r ≤ s` means that every block of `r` is contained in a block of `s`. The
least element `⊥` is the partition into one-element blocks, and the greatest element `⊤` is the
partition with one block.

* `TopComb.finpartitionOrderIso`: for finite `V`, this is the lattice of the finite partitions
  `Finpartition Finset.univ`.
* `TopComb.numBlocks`, `TopComb.partitionRank`: the number of blocks, and the rank, which is the
  number of elements of `V` minus the number of blocks. The partition lattice of a finite set is
  graded by the rank (`TopComb.partitionGradeOrder`).
* `TopComb.mergeBlocks r a b`: the partition in which the blocks of `a` and `b` are merged. The
  partitions that cover `r` are the partitions obtained by merging two blocks
  (`TopComb.covBy_iff_exists_mergeBlocks`), and the atoms are the partitions with one block of two
  elements and one-element blocks (`TopComb.isAtom_iff_exists_blockSetoid`).
* `TopComb.setoidCongr`: a bijection of the points gives an isomorphism of the partition lattices,
  and a group that acts on `V` acts on the partition lattice (`TopComb.setoidMulAction`).
* `TopComb.ProperPartition V`: the partitions different from `⊥` and `⊤`, with the action of the
  group (`TopComb.properPartitionMulAction`).
* `TopComb.iciSetoidOrderIso`, `TopComb.nonempty_iciAtomOrderIso`: the interval above a partition is
  the partition lattice of its set of blocks; above an atom of the partition lattice of `n + 1`
  points, it is the partition lattice of `n` points.
* `TopComb.blockSetoid B`: the partition whose only block with more than one element is `B`;
  `TopComb.splitSetoid B`: the partition into `B` and its complement.
* `TopComb.wordSetoid w A`: the partition of the letters of a word `w` into intervals, where two
  neighbouring letters are in the same block if their gap is in the set `A`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 9.1, p. 131, and
  Theorem 11.18, pp. 195–197.
-/

@[expose] public section

open Set

namespace TopComb

variable {V W : Type*}

instance finite_setoid [Finite V] : Finite (Setoid V) :=
  .of_injective (fun r : Setoid V => (r : V → V → Prop)) fun _ _ h => Setoid.eq_iff_rel_eq.2 h

/-! ### Partitions with one block, and partitions into two blocks -/

/-- The partition whose only block with more than one element is `B`; the other blocks have one
element. -/
def blockSetoid (B : Set V) : Setoid V where
  r x y := x = y ∨ x ∈ B ∧ y ∈ B
  iseqv := ⟨fun _ => .inl rfl, fun h => h.imp Eq.symm And.symm, by
    rintro x y z (rfl | h) (rfl | h')
    exacts [.inl rfl, .inr h', .inr h, .inr ⟨h.1, h'.2⟩]⟩

theorem blockSetoid_apply {B : Set V} {x y : V} :
    blockSetoid B x y ↔ x = y ∨ x ∈ B ∧ y ∈ B := Iff.rfl

/-- The partition into `B` and the complement of `B`. -/
def splitSetoid (B : Set V) : Setoid V where
  r x y := x ∈ B ↔ y ∈ B
  iseqv := ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩

theorem splitSetoid_apply {B : Set V} {x y : V} : splitSetoid B x y ↔ (x ∈ B ↔ y ∈ B) := Iff.rfl

/-- The partition with the block `B` refines `r` if and only if the elements of `B` are in one block
of `r`. -/
theorem blockSetoid_le_iff {B : Set V} {r : Setoid V} :
    blockSetoid B ≤ r ↔ ∀ x ∈ B, ∀ y ∈ B, r x y :=
  ⟨fun h _ hx _ hy => h (.inr ⟨hx, hy⟩), fun h _ _ hxy =>
    hxy.elim (fun e => e ▸ r.refl' _) fun hxy => h _ hxy.1 _ hxy.2⟩

theorem blockSetoid_mono {B C : Set V} (h : B ⊆ C) : blockSetoid B ≤ blockSetoid C :=
  blockSetoid_le_iff.2 fun _ hx _ hy => .inr ⟨h hx, h hy⟩

theorem blockSetoid_le_splitSetoid (B : Set V) : blockSetoid B ≤ splitSetoid B :=
  blockSetoid_le_iff.2 fun _ hx _ hy => iff_of_true hx hy

@[simp] theorem blockSetoid_singleton (v : V) : blockSetoid {v} = ⊥ :=
  le_bot_iff.1 (blockSetoid_le_iff.2 fun _ hx _ hy => hx.trans hy.symm)

@[simp] theorem blockSetoid_univ : blockSetoid (univ : Set V) = ⊤ :=
  top_le_iff.1 fun _ _ _ => .inr ⟨mem_univ _, mem_univ _⟩

/-- If `v ∈ B`, the block of `v` in the partition with the block `B` is `B`. -/
theorem blockSetoid_apply_of_mem {B : Set V} {v x : V} (hv : v ∈ B) : blockSetoid B v x ↔ x ∈ B :=
  ⟨fun h => h.elim (fun h => h ▸ hv) And.right, fun h => .inr ⟨hv, h⟩⟩

/-- For sets that contain `v` the block is determined by the partition. -/
theorem blockSetoid_injOn (v : V) : InjOn blockSetoid {B : Set V | v ∈ B} := fun B hB C hC h =>
  Set.ext fun x => by
    rw [← blockSetoid_apply_of_mem (v := v) (x := x) hB,
      ← blockSetoid_apply_of_mem (v := v) (x := x) hC, h]

/-- For sets that contain `v` the partitions with one block are ordered by inclusion of the
blocks. -/
theorem blockSetoid_le_blockSetoid_iff {v : V} {B C : Set V} (hB : v ∈ B) (hC : v ∈ C) :
    blockSetoid B ≤ blockSetoid C ↔ B ⊆ C :=
  ⟨fun h _ hx => (blockSetoid_apply_of_mem hC).1 (h ((blockSetoid_apply_of_mem hB).2 hx)),
    blockSetoid_mono⟩

/-! ### The number of blocks and the rank -/

/-- The number of blocks of a partition. -/
noncomputable def numBlocks (r : Setoid V) : ℕ := Nat.card (Quotient r)

/-- The rank of a partition of a finite set: the number of elements minus the number of blocks. -/
noncomputable def partitionRank (r : Setoid V) : ℕ := Nat.card V - numBlocks r

/-- The partition that is obtained from `r` by merging the blocks of `a` and of `b`. -/
def mergeBlocks (r : Setoid V) (a b : V) : Setoid V where
  r x y := r x y ∨ (r a x ∨ r b x) ∧ (r a y ∨ r b y)
  iseqv := ⟨fun x => .inl (r.refl' x), fun h => h.imp r.symm' And.symm, by
    rintro x y z (h | h) (h' | h')
    · exact .inl (r.trans' h h')
    · exact .inr ⟨h'.1.imp (r.trans' · (r.symm' h)) (r.trans' · (r.symm' h)), h'.2⟩
    · exact .inr ⟨h.1, h.2.imp (r.trans' · h') (r.trans' · h')⟩
    · exact .inr ⟨h.1, h'.2⟩⟩

theorem mergeBlocks_apply {r : Setoid V} {a b x y : V} :
    mergeBlocks r a b x y ↔ r x y ∨ (r a x ∨ r b x) ∧ (r a y ∨ r b y) := Iff.rfl

theorem le_mergeBlocks (r : Setoid V) (a b : V) : r ≤ mergeBlocks r a b := fun _ _ => .inl

theorem mergeBlocks_rel (r : Setoid V) (a b : V) : mergeBlocks r a b a b :=
  .inr ⟨.inl (r.refl' a), .inr (r.refl' b)⟩

/-- The partition `mergeBlocks r a b` is the finest one that is coarser than `r` and has `a` and `b`
in one block. -/
theorem mergeBlocks_le_iff {r s : Setoid V} {a b : V} :
    mergeBlocks r a b ≤ s ↔ r ≤ s ∧ s a b := by
  refine ⟨fun h => ⟨(le_mergeBlocks r a b).trans h, h (mergeBlocks_rel r a b)⟩, ?_⟩
  rintro ⟨h, hab⟩ x y (hxy | ⟨hx, hy⟩)
  · exact h hxy
  · have key : ∀ z, r a z ∨ r b z → s a z := fun z hz =>
      hz.elim (fun hz => h hz) fun hz => s.trans' hab (h hz)
    exact s.trans' (s.symm' (key x hx)) (key y hy)

@[simp] theorem mergeBlocks_bot (a b : V) :
    mergeBlocks (⊥ : Setoid V) a b = blockSetoid {a, b} := by
  ext x y
  refine or_congr Iff.rfl (and_congr ?_ ?_)
  · exact or_congr eq_comm eq_comm
  · exact or_congr eq_comm eq_comm

theorem lt_mergeBlocks {r : Setoid V} {a b : V} (h : ¬ r a b) : r < mergeBlocks r a b :=
  lt_of_le_of_ne (le_mergeBlocks r a b) fun e => h (e ▸ mergeBlocks_rel r a b)

theorem covBy_mergeBlocks {r : Setoid V} {a b : V} (h : ¬ r a b) : r ⋖ mergeBlocks r a b := by
  refine ⟨lt_mergeBlocks h, fun t ht ht' => ht'.not_ge (mergeBlocks_le_iff.2 ⟨ht.le, ?_⟩)⟩
  obtain ⟨x, y, hxy, hxy'⟩ : ∃ x y, t x y ∧ ¬ r x y := by
    by_contra! H
    exact ht.not_ge fun x y => H x y
  obtain ⟨hx, hy⟩ := (ht'.le hxy).resolve_left hxy'
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact absurd (r.trans' (r.symm' hx) hy) hxy'
  · exact t.trans' (ht.le hx) (t.trans' hxy (t.symm' (ht.le hy)))
  · exact t.trans' (ht.le hy) (t.trans' (t.symm' hxy) (t.symm' (ht.le hx)))
  · exact absurd (r.trans' (r.symm' hx) hy) hxy'

/-- **Coverings in the partition lattice**: `s` covers `r` if and only if `s` is obtained from `r`
by merging two different blocks. -/
theorem covBy_iff_exists_mergeBlocks {r s : Setoid V} :
    r ⋖ s ↔ ∃ a b, ¬ r a b ∧ s = mergeBlocks r a b := by
  constructor
  · intro h
    obtain ⟨a, b, hab, hab'⟩ : ∃ a b, s a b ∧ ¬ r a b := by
      by_contra! H
      exact h.lt.not_ge fun x y => H x y
    have hle : mergeBlocks r a b ≤ s := mergeBlocks_le_iff.2 ⟨h.le, hab⟩
    exact ⟨a, b, hab', (hle.eq_of_not_lt fun hlt => h.2 (lt_mergeBlocks hab') hlt).symm⟩
  · rintro ⟨a, b, hab, rfl⟩
    exact covBy_mergeBlocks hab

/-- **Atoms of the partition lattice**: the partitions with one block of two elements and all other
blocks with one element. -/
theorem isAtom_iff_exists_blockSetoid {r : Setoid V} :
    IsAtom r ↔ ∃ a b, a ≠ b ∧ r = blockSetoid {a, b} := by
  rw [← bot_covBy_iff, covBy_iff_exists_mergeBlocks]
  simp only [mergeBlocks_bot]
  rfl

theorem numBlocks_mergeBlocks [Finite V] {r : Setoid V} {a b : V} (h : ¬ r a b) :
    numBlocks (mergeBlocks r a b) + 1 = numBlocks r := by
  classical
  let f : {q : Quotient r // q ≠ Quotient.mk r b} → Quotient (mergeBlocks r a b) :=
    fun q => Setoid.map_of_le (le_mergeBlocks r a b) q.1
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      induction x using Quotient.inductionOn with | _ x
      induction y using Quotient.inductionOn with | _ y
      have hx : ¬ r b x := fun h => hx (Quotient.sound (r.symm' h))
      have hy : ¬ r b y := fun h => hy (Quotient.sound (r.symm' h))
      have hxy : mergeBlocks r a b x y := Quotient.exact hxy
      refine Subtype.ext (Quotient.sound (hxy.elim id fun hxy => ?_))
      exact r.trans' (r.symm' (hxy.1.resolve_right hx)) (hxy.2.resolve_right hy)
    · intro x
      induction x using Quotient.inductionOn with | _ x
      by_cases hx : r b x
      · refine ⟨⟨Quotient.mk r a, fun e => h (Quotient.exact e)⟩, Quotient.sound ?_⟩
        exact .inr ⟨.inl (r.refl' a), .inr hx⟩
      · exact ⟨⟨Quotient.mk r x, fun e => hx (r.symm' (Quotient.exact e))⟩, rfl⟩
  rw [numBlocks, ← Nat.card_congr (Equiv.ofBijective f hf), ← Finite.card_option, numBlocks]
  exact Nat.card_congr (Equiv.optionSubtypeNe _)

theorem numBlocks_anti [Finite V] {r s : Setoid V} (h : r ≤ s) : numBlocks s ≤ numBlocks r :=
  Nat.card_le_card_of_surjective (Setoid.map_of_le h) fun q =>
    Quotient.inductionOn q fun x => ⟨Quotient.mk r x, rfl⟩

theorem numBlocks_strictAnti [Finite V] : StrictAnti (numBlocks : Setoid V → ℕ) := by
  intro r s h
  obtain ⟨a, b, hab, hab'⟩ : ∃ a b, s a b ∧ ¬ r a b := by
    by_contra! H
    exact h.not_ge fun x y => H x y
  have := numBlocks_mergeBlocks hab'
  have := numBlocks_anti (mergeBlocks_le_iff.2 ⟨h.le, hab⟩)
  omega

@[simp] theorem numBlocks_bot : numBlocks (⊥ : Setoid V) = Nat.card V :=
  Nat.card_congr Setoid.quotientBotEquiv

theorem numBlocks_top [Nonempty V] : numBlocks (⊤ : Setoid V) = 1 := by
  have : Subsingleton (Quotient (⊤ : Setoid V)) := Quotient.subsingleton_iff.2 rfl
  exact Nat.card_of_subsingleton (Quotient.mk _ (Classical.arbitrary V))

theorem numBlocks_le [Finite V] (r : Setoid V) : numBlocks r ≤ Nat.card V :=
  numBlocks_bot (V := V) ▸ numBlocks_anti bot_le

theorem partitionRank_add_numBlocks [Finite V] (r : Setoid V) :
    partitionRank r + numBlocks r = Nat.card V := Nat.sub_add_cancel (numBlocks_le r)

@[simp] theorem partitionRank_bot : partitionRank (⊥ : Setoid V) = 0 := by
  rw [partitionRank, numBlocks_bot, Nat.sub_self]

theorem partitionRank_top [Nonempty V] : partitionRank (⊤ : Setoid V) = Nat.card V - 1 := by
  rw [partitionRank, numBlocks_top]

theorem partitionRank_strictMono [Finite V] : StrictMono (partitionRank : Setoid V → ℕ) := by
  intro r s h
  have := numBlocks_strictAnti h
  have := partitionRank_add_numBlocks r
  have := partitionRank_add_numBlocks s
  omega

theorem partitionRank_mergeBlocks [Finite V] {r : Setoid V} {a b : V} (h : ¬ r a b) :
    partitionRank (mergeBlocks r a b) = partitionRank r + 1 := by
  have := numBlocks_mergeBlocks h
  have := partitionRank_add_numBlocks r
  have := partitionRank_add_numBlocks (mergeBlocks r a b)
  omega

/-- In the partition lattice of a finite set, `s` covers `r` if and only if `r ≤ s` and the rank of
`s` is the rank of `r` plus one. -/
theorem covBy_iff_partitionRank [Finite V] {r s : Setoid V} :
    r ⋖ s ↔ r ≤ s ∧ partitionRank s = partitionRank r + 1 := by
  constructor
  · intro h
    obtain ⟨a, b, hab, e⟩ := covBy_iff_exists_mergeBlocks.1 h
    exact ⟨h.le, e ▸ partitionRank_mergeBlocks hab⟩
  · rintro ⟨h, h'⟩
    refine ⟨lt_of_le_of_ne h fun e => by subst e; omega, fun t ht ht' => ?_⟩
    have := partitionRank_strictMono ht
    have := partitionRank_strictMono ht'
    omega

/-- The partition lattice of a finite set is graded by the rank, which is `0` for `⊥`. -/
@[instance_reducible]
noncomputable def partitionGradeOrder (V : Type*) [Finite V] : GradeMinOrder ℕ (Setoid V) where
  grade := partitionRank
  grade_strictMono := partitionRank_strictMono
  covBy_grade _ _ h := Nat.covBy_iff_add_one_eq.2 (covBy_iff_partitionRank.1 h).2.symm
  isMin_grade _ h := by
    rw [isMin_iff_eq_bot.1 h, partitionRank_bot]
    exact isMin_bot

/-! ### Setoids and finite partitions -/

section Finpartition

open Classical in
/-- **The bridge to finite partitions**: for a finite set `V`, equivalence relations on `V` and
partitions of `Finset.univ` in the sense of `Finpartition` are the same, with refinement as the
order. -/
noncomputable def finpartitionOrderIso (V : Type*) [Fintype V] :
    Setoid V ≃o Finpartition (Finset.univ : Finset V) where
  toFun r := Finpartition.ofSetoid r
  invFun P := Setoid.ker P.part
  left_inv r := by
    ext x y
    rw [Setoid.ker_def, ← Finpartition.mem_part_ofSetoid_iff_rel,
      Finpartition.mem_part_iff_part_eq_part _ (Finset.mem_univ _) (Finset.mem_univ _)]
    exact eq_comm
  right_inv P := by
    refine Finpartition.ext (Finset.ext fun b => ?_)
    have key : ∀ a, (Finset.univ.filter fun x => Setoid.ker P.part a x) = P.part a := fun a => by
      ext x
      rw [Finset.mem_filter, Setoid.ker_def, P.mem_part_iff_part_eq_part (Finset.mem_univ _)
        (Finset.mem_univ _)]
      exact ⟨fun h => h.2.symm, fun h => ⟨Finset.mem_univ _, h.symm⟩⟩
    have hparts : (Finpartition.ofSetoid (Setoid.ker P.part)).parts =
        Finset.univ.image fun a => Finset.univ.filter fun x => Setoid.ker P.part a x := by
      rfl
    rw [hparts, Finset.mem_image]
    constructor
    · rintro ⟨a, -, rfl⟩
      rw [key]
      exact P.part_mem.2 (Finset.mem_univ a)
    · intro hb
      obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hb
      exact ⟨a, Finset.mem_univ a, (key a).trans (P.part_eq_of_mem hb ha)⟩
  map_rel_iff' {r s} := by
    constructor
    · intro h x y hxy
      obtain ⟨c, hc, hxc⟩ := h ((Finpartition.ofSetoid r).part_mem.2 (Finset.mem_univ x))
      have hx := hxc (((Finpartition.ofSetoid r).mem_part_self).2 (Finset.mem_univ x))
      have hy := hxc (Finpartition.mem_part_ofSetoid_iff_rel.2 hxy)
      rw [← (Finpartition.ofSetoid s).part_eq_of_mem hc hx] at hy
      exact Finpartition.mem_part_ofSetoid_iff_rel.1 hy
    · intro h b hb
      obtain ⟨a, ha⟩ := (Finpartition.ofSetoid r).nonempty_of_mem_parts hb
      refine ⟨_, (Finpartition.ofSetoid s).part_mem.2 (Finset.mem_univ a), fun x hx => ?_⟩
      rw [← (Finpartition.ofSetoid r).part_eq_of_mem hb ha] at hx
      exact Finpartition.mem_part_ofSetoid_iff_rel.2
        (h (Finpartition.mem_part_ofSetoid_iff_rel.1 hx))

/-- Two elements are in the same block of the finite partition if and only if they are related. -/
theorem mem_part_finpartitionOrderIso [Fintype V] {r : Setoid V} {x y : V} :
    letI := Classical.decEq V
    y ∈ (finpartitionOrderIso V r).part x ↔ r x y := by
  classical
  exact Finpartition.mem_part_ofSetoid_iff_rel

end Finpartition

/-! ### Bijections of the points, and group actions -/

/-- A bijection of the points gives an isomorphism of the partition lattices. -/
def setoidCongr (e : V ≃ W) : Setoid V ≃o Setoid W where
  toFun r := r.comap e.symm
  invFun s := s.comap e
  left_inv r := Setoid.ext fun x y => by
    rw [Setoid.comap_rel, Setoid.comap_rel, e.symm_apply_apply, e.symm_apply_apply]
  right_inv s := Setoid.ext fun x y => by
    rw [Setoid.comap_rel, Setoid.comap_rel, e.apply_symm_apply, e.apply_symm_apply]
  map_rel_iff' {r s} := by
    refine ⟨fun h x y hxy => ?_, fun h x y hxy => h hxy⟩
    have := @h (e x) (e y)
    change r (e.symm (e x)) (e.symm (e y)) → s (e.symm (e x)) (e.symm (e y)) at this
    rw [e.symm_apply_apply, e.symm_apply_apply] at this
    exact this hxy

theorem setoidCongr_apply {e : V ≃ W} {r : Setoid V} {x y : W} :
    setoidCongr e r x y ↔ r (e.symm x) (e.symm y) := Iff.rfl

theorem setoidCongr_apply_apply {e : V ≃ W} {r : Setoid V} {x y : V} :
    setoidCongr e r (e x) (e y) ↔ r x y := by
  rw [setoidCongr_apply, e.symm_apply_apply, e.symm_apply_apply]

theorem numBlocks_setoidCongr (e : V ≃ W) (r : Setoid V) :
    numBlocks (setoidCongr e r) = numBlocks r :=
  (Nat.card_congr (Quotient.congr e fun _ _ => setoidCongr_apply_apply.symm)).symm

theorem setoidCongr_blockSetoid (e : V ≃ W) (B : Set V) :
    setoidCongr e (blockSetoid B) = blockSetoid (e '' B) := by
  ext x y
  rw [setoidCongr_apply, blockSetoid_apply, blockSetoid_apply, e.symm.injective.eq_iff,
    e.image_eq_preimage_symm]
  rfl

/-- The partitions of `V` different from the partition into points `⊥` and the partition with one
block `⊤`. -/
abbrev ProperPartition (V : Type*) : Type _ := {r : Setoid V // r ≠ ⊥ ∧ r ≠ ⊤}

/-- A bijection of the points gives an isomorphism of the proper parts of the partition lattices. -/
def properPartitionCongr (e : V ≃ W) : ProperPartition V ≃o ProperPartition W where
  toFun r := ⟨setoidCongr e r.1, fun h => r.2.1 ((map_eq_bot_iff (setoidCongr e)).1 h),
    fun h => r.2.2 ((map_eq_top_iff (setoidCongr e)).1 h)⟩
  invFun r := ⟨(setoidCongr e).symm r.1, fun h => r.2.1 ((map_eq_bot_iff (setoidCongr e).symm).1 h),
    fun h => r.2.2 ((map_eq_top_iff (setoidCongr e).symm).1 h)⟩
  left_inv r := Subtype.ext ((setoidCongr e).symm_apply_apply r.1)
  right_inv r := Subtype.ext ((setoidCongr e).apply_symm_apply r.1)
  map_rel_iff' := (setoidCongr e).map_rel_iff

@[simp] theorem coe_properPartitionCongr (e : V ≃ W) (r : ProperPartition V) :
    (properPartitionCongr e r : Setoid W) = setoidCongr e r.1 := rfl

section Action

variable (G : Type*) [Group G] (V : Type*) [MulAction G V]

/-- A group that acts on `V` acts on the partitions of `V`: the points `g x` and `g y` are in one
block of `g r` if and only if `x` and `y` are in one block of `r`. For `G = Equiv.Perm V` this is
the action of the symmetric group on the partition lattice. -/
@[instance_reducible]
def setoidMulAction : MulAction G (Setoid V) where
  smul g r := setoidCongr (MulAction.toPerm g) r
  one_smul r := by
    refine Setoid.ext fun x y => ?_
    change r ((1 : G)⁻¹ • x) ((1 : G)⁻¹ • y) ↔ r x y
    rw [inv_one, one_smul, one_smul]
  mul_smul g h r := by
    refine Setoid.ext fun x y => ?_
    change r ((g * h)⁻¹ • x) ((g * h)⁻¹ • y) ↔ r (h⁻¹ • g⁻¹ • x) (h⁻¹ • g⁻¹ • y)
    rw [mul_inv_rev, mul_smul, mul_smul]

/-- The action of a group on the partitions of `V` that are different from `⊥` and `⊤`. -/
@[instance_reducible]
def properPartitionMulAction : MulAction G (ProperPartition V) where
  smul g r := properPartitionCongr (MulAction.toPerm g) r
  one_smul r := Subtype.ext ((setoidMulAction G V).one_smul r.1)
  mul_smul g h r := Subtype.ext ((setoidMulAction G V).mul_smul g h r.1)

end Action

/-! ### Upper intervals -/

/-- **The interval above a partition** is the partition lattice of the set of its blocks. -/
def iciSetoidOrderIso (r : Setoid V) : Ici r ≃o Setoid (Quotient r) := Setoid.correspondence r

theorem iciSetoidOrderIso_mk {r : Setoid V} {s : Ici r} {x y : V} :
    iciSetoidOrderIso r s (Quotient.mk r x) (Quotient.mk r y) ↔ s.1 x y := Iff.rfl

/-- **The interval above an atom** of the partition lattice of `n + 1` points is isomorphic to the
partition lattice of `n` points. -/
theorem nonempty_iciAtomOrderIso [Finite V] {n : ℕ} (hV : Nat.card V = n + 1) {r : Setoid V}
    (hr : IsAtom r) : Nonempty (Ici r ≃o Setoid (Fin n)) := by
  have h := (covBy_iff_partitionRank.1 (bot_covBy_iff.2 hr)).2
  have h' := partitionRank_add_numBlocks r
  rw [partitionRank_bot] at h
  have h'' : Nat.card (Quotient r) = n := by
    change numBlocks r = n
    omega
  exact ⟨(iciSetoidOrderIso r).trans (setoidCongr (Finite.equivFinOfCardEq h''))⟩

/-- The partitions strictly above `r` and different from `⊤` are the proper part of the partition
lattice of the set of blocks of `r`. -/
def ioiSetoidOrderIso (r : Setoid V) :
    {s : Setoid V // r < s ∧ s ≠ ⊤} ≃o ProperPartition (Quotient r) where
  toFun s := ⟨iciSetoidOrderIso r ⟨s.1, s.2.1.le⟩, fun h => s.2.1.ne'
      (congrArg Subtype.val ((map_eq_bot_iff (iciSetoidOrderIso r)).1 h)),
    fun h => s.2.2 (congrArg Subtype.val ((map_eq_top_iff (iciSetoidOrderIso r)).1 h))⟩
  invFun s := ⟨((iciSetoidOrderIso r).symm s.1).1, lt_of_le_of_ne
      ((iciSetoidOrderIso r).symm s.1).2 fun h => s.2.1
        ((map_eq_bot_iff (iciSetoidOrderIso r).symm).1 (Subtype.ext h.symm)),
    fun h => s.2.2 ((map_eq_top_iff (iciSetoidOrderIso r).symm).1 (Subtype.ext h))⟩
  left_inv s := Subtype.ext
    (congrArg (fun t : Ici r => t.1) ((iciSetoidOrderIso r).symm_apply_apply ⟨s.1, s.2.1.le⟩))
  right_inv s := Subtype.ext ((iciSetoidOrderIso r).apply_symm_apply s.1)
  map_rel_iff' := (iciSetoidOrderIso r).map_rel_iff

/-! ### Small sets of points -/

/-- There are partitions different from `⊥` and `⊤` if and only if there are at least three
points. -/
theorem nonempty_properPartition_iff [Finite V] :
    Nonempty (ProperPartition V) ↔ 3 ≤ Nat.card V := by
  constructor
  · rintro ⟨r, h, h'⟩
    have h₁ := numBlocks_strictAnti (bot_lt_iff_ne_bot.2 h)
    have h₂ := numBlocks_strictAnti (lt_top_iff_ne_top.2 h')
    rw [numBlocks_bot] at h₁
    have : Nonempty V := by
      by_contra hV
      rw [not_nonempty_iff] at hV
      exact h (Setoid.ext fun x => isEmptyElim x)
    rw [numBlocks_top] at h₂
    omega
  · intro h
    have : Nontrivial V := (Finite.one_lt_card_iff_nontrivial).1 (by omega)
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    refine ⟨blockSetoid {a, b}, (isAtom_iff_exists_blockSetoid.2 ⟨a, b, hab, rfl⟩).1, fun h' => ?_⟩
    have := (covBy_iff_partitionRank.1 (bot_covBy_iff.2
      (isAtom_iff_exists_blockSetoid.2 ⟨a, b, hab, rfl⟩))).2
    rw [h', partitionRank_top, partitionRank_bot] at this
    omega

/-- For at most two points all partitions are `⊥` or `⊤`. -/
theorem isEmpty_properPartition_iff [Finite V] :
    IsEmpty (ProperPartition V) ↔ Nat.card V ≤ 2 := by
  rw [← not_nonempty_iff, nonempty_properPartition_iff]
  omega

/-! ### Partitions of a word into intervals -/

section Word

variable {N : ℕ} (w : Fin N ≃ V)

/-- The partition of the letters of a word `w` into intervals of the word: the letters at the places
`i < j` are in one block if all gaps `i, …, j - 1` are in `A`, where the gap `k` is between the
places `k` and `k + 1`. -/
def wordSetoid (A : Set ℕ) : Setoid V where
  r x y := ∀ k, ((w.symm x : ℕ) ≤ k ∧ k < w.symm y ∨ (w.symm y : ℕ) ≤ k ∧ k < w.symm x) → k ∈ A
  iseqv := ⟨fun x k h => by omega, fun h k hk => h k hk.symm, fun {x y z} h h' k hk => by
    by_cases hy : k < w.symm y
    · by_cases hx : k < w.symm x
      · exact h' k (by omega)
      · exact h k (by omega)
    · by_cases hx : k < w.symm x
      · exact h k (by omega)
      · exact h' k (by omega)⟩

variable {w}

theorem wordSetoid_apply {A : Set ℕ} {x y : V} : wordSetoid w A x y ↔ ∀ k,
    ((w.symm x : ℕ) ≤ k ∧ k < w.symm y ∨ (w.symm y : ℕ) ≤ k ∧ k < w.symm x) → k ∈ A := Iff.rfl

theorem wordSetoid_mono {A B : Set ℕ} (h : A ⊆ B) : wordSetoid w A ≤ wordSetoid w B :=
  fun _ _ hxy k hk => h (hxy k hk)

/-- Neighbouring letters are in one block if and only if their gap is in `A`. -/
theorem wordSetoid_succ_iff {A : Set ℕ} {k : ℕ} (hk : k + 1 < N) :
    wordSetoid w A (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩) ↔ k ∈ A := by
  rw [wordSetoid_apply]
  simp only [Equiv.symm_apply_apply]
  exact ⟨fun h => h k (by omega), fun h l hl => by
    obtain rfl : l = k := by omega
    exact h⟩

theorem wordSetoid_le_iff {A B : Set ℕ} (hA : ∀ k ∈ A, k + 1 < N) :
    wordSetoid w A ≤ wordSetoid w B ↔ A ⊆ B :=
  ⟨fun h k hk => (wordSetoid_succ_iff (hA k hk)).1 (h ((wordSetoid_succ_iff (hA k hk)).2 hk)),
    wordSetoid_mono⟩

/-- The gaps `0, …, j - 1` give the partition whose only block with more than one element consists
of the first `j + 1` letters. -/
theorem wordSetoid_Iio (j : ℕ) :
    wordSetoid w (Iio j) = blockSetoid (w '' {i | (i : ℕ) ≤ j}) := by
  ext x y
  have hmem : ∀ z, z ∈ w '' {i : Fin N | (i : ℕ) ≤ j} ↔ (w.symm z : ℕ) ≤ j := fun z => by
    rw [w.image_eq_preimage_symm]
    rfl
  rw [wordSetoid_apply, blockSetoid_apply, hmem, hmem, ← w.symm.injective.eq_iff, Fin.ext_iff]
  constructor
  · intro h
    by_contra! H
    rcases lt_or_gt_of_ne H.1 with hxy | hxy
    · by_cases hx : (w.symm x : ℕ) ≤ j
      · have := h (max j (w.symm x)) (by have := H.2 hx; omega)
        simp only [mem_Iio] at this
        omega
      · have := h (w.symm x) (by omega)
        simp only [mem_Iio] at this
        omega
    · by_cases hy : (w.symm y : ℕ) ≤ j
      · have := h (max j (w.symm y)) (by
          have : ¬ (w.symm x : ℕ) ≤ j := fun hx => (H.2 hx).not_ge hy
          omega)
        simp only [mem_Iio] at this
        omega
      · have := h (w.symm y) (by omega)
        simp only [mem_Iio] at this
        omega
  · rintro (h | h) k hk
    · omega
    · simp only [mem_Iio]
      omega

end Word

end TopComb
