module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Fin
public import TopComb.Combinatorics.PartitionLattice
public import TopComb.Morse.LatticeComplex
public import TopComb.Morse.LinkDeletion

/-!
# The order complex of the partition lattice

Let `V` be a finite set with `n ≥ 3` elements and let `ProperPartition V` be the poset of the
partitions of `V` different from the partition `⊥` into points and the partition `⊤` with one block.
This file has an explicit acyclic matching on the chains of this poset. Its critical chains are one
vertex and `(n - 1)!` chains with `n - 2` elements. Hence the order complex is homotopy equivalent
to a wedge of `(n - 1)!` spheres of dimension `n - 3`.

Fix a point `v`. For a chain `C` of partitions:

* the *stem* of `C` (`TopComb.partitionStem`) is the largest set `S` that is reached from `{v}` by
  adding one point at a time, such that for all sets `B ≠ {v}` on the way the partition
  `blockSetoid B`, whose only block with more than one element is `B`, is in `C`;
* the *pivot* of `C` (`TopComb.partitionPivot`) is `π ⊓ splitSetoid S`, where `splitSetoid S` is the
  partition into the stem `S` and its complement, and `π` is the smallest element of `C ∪ {⊤}` that
  does not refine `splitSetoid S`.

If at least two points are not in the stem, the matching adds the pivot to the chain or removes it
from the chain (`TopComb.partitionChainMatching`).

* `TopComb.isAcyclic_partitionChainMatching`: the matching is acyclic.
* `TopComb.flagChain w`: for a word `w = (w₀, w₁, …, wₙ₋₁)` that contains every point once, the
  chain of the partitions with the blocks `{w₀, …, wⱼ}` for `1 ≤ j ≤ n - 2` and one-element blocks.
* `TopComb.mem_critical_partitionChainMatching`: the critical chains are the vertex
  `splitSetoid {v}` and the chains `flagChain w` for the words `w` that begin with `v`.
* `TopComb.natCard_pointedWords`: there are `(n - 1)!` words that begin with `v`.
* `TopComb.nonempty_homotopyEquiv_sphereBouquet_properPartition`: the homotopy type.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 11.18, pp. 195–197.
-/

@[expose] public section

noncomputable section

open Set TauCeti.SetLike TauCeti.AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped ContinuousMap Nat

namespace TopComb

variable {V : Type*}

/-! ### The stem of a set of partitions -/

/-- The sets that are reached from `{v}` by adding one point at a time, such that for all sets
`B ≠ {v}` on the way the partition with the block `B` is in `C`. -/
inductive IsPartitionStem (v : V) (C : Set (Setoid V)) : Set V → Prop
  | singleton : IsPartitionStem v C {v}
  | insert {B : Set V} {x : V} : IsPartitionStem v C B → x ∉ B → blockSetoid (insert x B) ∈ C →
      IsPartitionStem v C (insert x B)

variable {v : V} {C D : Set (Setoid V)} {B B' : Set V}

theorem IsPartitionStem.mem (h : IsPartitionStem v C B) : v ∈ B := by
  induction h with
  | singleton => exact mem_singleton v
  | insert _ _ _ ih => exact mem_insert_of_mem _ ih

theorem IsPartitionStem.mono (hCD : C ⊆ D) (h : IsPartitionStem v C B) : IsPartitionStem v D B := by
  induction h with
  | singleton => exact .singleton
  | insert _ hx hB ih => exact .insert ih hx (hCD hB)

theorem IsPartitionStem.eq_or_mem (h : IsPartitionStem v C B) : B = {v} ∨ blockSetoid B ∈ C := by
  cases h with
  | singleton => exact .inl rfl
  | insert _ _ hB => exact .inr hB

theorem IsPartitionStem.subset_or_subset (hC : IsChain (· ≤ ·) C) (h : IsPartitionStem v C B)
    (h' : IsPartitionStem v C B') : B ⊆ B' ∨ B' ⊆ B := by
  rcases h.eq_or_mem with rfl | hB
  · exact .inl (singleton_subset_iff.2 h'.mem)
  rcases h'.eq_or_mem with rfl | hB'
  · exact .inr (singleton_subset_iff.2 h.mem)
  exact (hC.total hB hB').imp (blockSetoid_le_blockSetoid_iff h.mem h'.mem).1
    (blockSetoid_le_blockSetoid_iff h'.mem h.mem).1

/-- The stem of a set of partitions: the union of the sets that are reached from `{v}` by adding one
point at a time, such that the partitions with these blocks are in `C`. For a chain it is the
largest of these sets, see `TopComb.isPartitionStem_partitionStem`. -/
def partitionStem (v : V) (C : Set (Setoid V)) : Set V := ⋃₀ {B | IsPartitionStem v C B}

theorem IsPartitionStem.subset (h : IsPartitionStem v C B) : B ⊆ partitionStem v C :=
  subset_sUnion_of_mem h

theorem mem_partitionStem : v ∈ partitionStem v C :=
  IsPartitionStem.singleton.subset (mem_singleton v)

theorem partitionStem_mono (h : C ⊆ D) : partitionStem v C ⊆ partitionStem v D :=
  sUnion_subset_sUnion fun _ hB => hB.mono h

theorem isPartitionStem_partitionStem [Finite V] (hC : IsChain (· ≤ ·) C) :
    IsPartitionStem v C (partitionStem v C) := by
  obtain ⟨B, hB, hmax⟩ := (toFinite {B | IsPartitionStem v C B}).exists_maximal
    ⟨_, .singleton⟩
  have : partitionStem v C = B := subset_antisymm (sUnion_subset fun B' hB' =>
    (IsPartitionStem.subset_or_subset hC hB' hB).elim id fun h => hmax hB' h) hB.subset
  exact this ▸ hB

theorem blockSetoid_partitionStem_eq_or_mem [Finite V] (hC : IsChain (· ≤ ·) C) :
    partitionStem v C = {v} ∨ blockSetoid (partitionStem v C) ∈ C :=
  (isPartitionStem_partitionStem hC).eq_or_mem

/-! ### The pivot of a set of partitions -/

/-- The elements of `C ∪ {⊤}` that do not refine the partition into the stem and its complement. -/
def abovePartitions (v : V) (C : Set (Setoid V)) : Set (Setoid V) :=
  {r | (r ∈ C ∨ r = ⊤) ∧ ¬ r ≤ splitSetoid (partitionStem v C)}

/-- The pivot of a set of partitions: the meet of the partition into the stem and its complement
with all elements of `C ∪ {⊤}` that do not refine it. -/
def partitionPivot (v : V) (C : Set (Setoid V)) : Setoid V :=
  sInf (abovePartitions v C) ⊓ splitSetoid (partitionStem v C)

theorem partitionPivot_le_splitSetoid : partitionPivot v C ≤ splitSetoid (partitionStem v C) :=
  inf_le_right

/-- The pivot of a chain is comparable to all elements of the chain. -/
theorem partitionPivot_comparable (hC : IsChain (· ≤ ·) C) {s : Setoid V} (hs : s ∈ C) :
    s ≤ partitionPivot v C ∨ partitionPivot v C ≤ s := by
  by_cases h : s ≤ splitSetoid (partitionStem v C)
  · refine .inl (le_inf (le_sInf fun r hr => ?_) h)
    rcases hr.1 with hr' | rfl
    · exact (hC.total hs hr').resolve_right fun hle => hr.2 (hle.trans h)
    · exact le_top
  · exact .inr (inf_le_left.trans (sInf_le ⟨.inl hs, h⟩))

theorem blockSetoid_le_of_mem_abovePartitions [Finite V] (hC : IsChain (· ≤ ·) C) {r : Setoid V}
    (hr : r ∈ abovePartitions v C) : blockSetoid (partitionStem v C) ≤ r := by
  rcases hr.1 with hr' | rfl
  · rcases blockSetoid_partitionStem_eq_or_mem (v := v) hC with h | h
    · rw [h, blockSetoid_singleton]
      exact bot_le
    · exact (hC.total h hr').resolve_right fun hle =>
        hr.2 (hle.trans (blockSetoid_le_splitSetoid _))
  · exact le_top

theorem blockSetoid_le_partitionPivot [Finite V] (hC : IsChain (· ≤ ·) C) :
    blockSetoid (partitionStem v C) ≤ partitionPivot v C :=
  le_inf (le_sInf fun _ hr => blockSetoid_le_of_mem_abovePartitions hC hr)
    (blockSetoid_le_splitSetoid _)

theorem exists_isLeast_abovePartitions [Finite V] (hC : IsChain (· ≤ ·) C)
    (hS : (partitionStem v C)ᶜ.Nonempty) : ∃ r, IsLeast (abovePartitions v C) r := by
  obtain ⟨x, hx⟩ := hS
  have hne : (abovePartitions v C).Nonempty :=
    ⟨⊤, .inr rfl, fun h => hx (((h trivial : splitSetoid _ v x)).1 mem_partitionStem)⟩
  obtain ⟨r, hr, hmin⟩ := (toFinite (abovePartitions v C)).exists_minimal hne
  refine ⟨r, hr, fun s hs => ?_⟩
  have htot : r ≤ s ∨ s ≤ r := by
    rcases hr.1 with hr' | rfl
    · rcases hs.1 with hs' | rfl
      · exact hC.total hr' hs'
      · exact .inl le_top
    · exact .inr le_top
  exact htot.elim id fun h => hmin hs h

/-- If at least two points are not in the stem of a chain, the pivot is not the partition whose only
block with more than one element is the stem. -/
theorem partitionPivot_ne [Finite V] (hC : IsChain (· ≤ ·) C)
    (hS : (partitionStem v C)ᶜ.Nontrivial) :
    partitionPivot v C ≠ blockSetoid (partitionStem v C) := by
  intro h
  obtain ⟨π, hπ⟩ := exists_isLeast_abovePartitions hC hS.nonempty
  have hle := blockSetoid_le_of_mem_abovePartitions hC hπ.1
  rw [partitionPivot, hπ.isGLB.sInf_eq] at h
  -- the relation `π ⊓ splitSetoid S` is trivial outside of the stem `S`
  have key : ∀ x y, π x y → x ∉ partitionStem v C → y ∉ partitionStem v C → x = y := by
    intro x y hxy hx hy
    have : (π ⊓ splitSetoid (partitionStem v C)) x y := ⟨hxy, iff_of_false hx hy⟩
    rw [h] at this
    exact this.resolve_right fun h => hx h.1
  rcases hπ.1.1 with hmem | rfl
  · -- the stem can be continued with `π`
    obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, π a b ∧ a ∈ partitionStem v C ∧ b ∉ partitionStem v C := by
      by_contra! H
      exact hπ.1.2 fun x y hxy => ⟨H x y hxy, H y x (π.symm' hxy)⟩
    have hb' : ∀ x ∈ partitionStem v C, π b x := fun x hx =>
      π.trans' (π.symm' hab) (hle (.inr ⟨ha, hx⟩))
    have e : π = blockSetoid (insert b (partitionStem v C)) := by
      refine le_antisymm (fun x y hxy => ?_) (blockSetoid_le_iff.2 ?_)
      · by_cases hx : x ∈ partitionStem v C <;> by_cases hy : y ∈ partitionStem v C
        · exact .inr ⟨.inr hx, .inr hy⟩
        · exact .inr ⟨.inr hx, .inl (key _ _ (π.trans' (hb' x hx) hxy) hb hy).symm⟩
        · exact .inr ⟨.inl (key _ _ (π.trans' (hb' y hy) (π.symm' hxy)) hb hx).symm, .inr hy⟩
        · exact .inl (key x y hxy hx hy)
      · have : ∀ x ∈ insert b (partitionStem v C), π b x := by
          rintro x (rfl | hx)
          exacts [π.refl' _, hb' x hx]
        exact fun x hx y hy => π.trans' (π.symm' (this x hx)) (this y hy)
    exact hb ((IsPartitionStem.insert (isPartitionStem_partitionStem hC) hb (e ▸ hmem)).subset
      (mem_insert _ _))
  · obtain ⟨x, hx, y, hy, hxy⟩ := hS
    exact hxy (key x y trivial hx hy)

/-- Adding the pivot to a chain, or removing it, does not change the stem. -/
theorem partitionStem_eq_of_forall [Finite V] (hC : IsChain (· ≤ ·) C)
    (hS : (partitionStem v C)ᶜ.Nontrivial) (hD : ∀ s ≠ partitionPivot v C, s ∈ D ↔ s ∈ C) :
    partitionStem v D = partitionStem v C := by
  have hne := partitionPivot_ne hC hS
  have hle := blockSetoid_le_partitionPivot (v := v) hC
  refine subset_antisymm (sUnion_subset fun B hB => ?_) (sUnion_subset fun B hB => ?_)
  · refine IsPartitionStem.subset ?_
    induction hB with
    | singleton => exact .singleton
    | @insert B x _ hx hB ih =>
      refine .insert ih hx ((hD _ fun e => hne (le_antisymm ?_ hle)).1 hB)
      rw [← e]
      refine blockSetoid_mono (insert_subset ?_ ih.subset)
      have h : splitSetoid (partitionStem v C) v x := partitionPivot_le_splitSetoid
        (e ▸ (.inr ⟨mem_insert_of_mem _ ih.mem, mem_insert _ _⟩ : blockSetoid (insert x B) v x))
      exact h.1 mem_partitionStem
  · refine IsPartitionStem.subset ?_
    induction hB with
    | singleton => exact .singleton
    | @insert B x hB₀ hx hB ih =>
      refine .insert ih hx ((hD _ fun e => hne (le_antisymm ?_ hle)).2 hB)
      rw [← e]
      exact blockSetoid_mono (hB₀.insert hx hB).subset

/-- Adding the pivot to a chain, or removing it, does not change the pivot. -/
theorem partitionPivot_eq_of_forall [Finite V] (hC : IsChain (· ≤ ·) C)
    (hS : (partitionStem v C)ᶜ.Nontrivial) (hD : ∀ s ≠ partitionPivot v C, s ∈ D ↔ s ∈ C) :
    partitionPivot v D = partitionPivot v C := by
  have h := partitionStem_eq_of_forall hC hS hD
  have h' : abovePartitions v D = abovePartitions v C := by
    ext r
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [h]
    refine and_congr_left fun hr => or_congr_left (hD r fun e => hr ?_)
    exact e ▸ partitionPivot_le_splitSetoid
  rw [partitionPivot, partitionPivot, h, h']

theorem partitionPivot_ne_bot [Finite V] (hC : IsChain (· ≤ ·) C)
    (hS : (partitionStem v C)ᶜ.Nontrivial) : partitionPivot v C ≠ ⊥ := fun h =>
  partitionPivot_ne hC hS (le_antisymm (h ▸ bot_le) (blockSetoid_le_partitionPivot hC))

theorem partitionPivot_ne_top (hS : (partitionStem v C)ᶜ.Nonempty) : partitionPivot v C ≠ ⊤ :=
  fun h => by
    obtain ⟨x, hx⟩ := hS
    have : splitSetoid (partitionStem v C) v x := partitionPivot_le_splitSetoid (h ▸ trivial)
    exact hx (this.1 mem_partitionStem)

/-! ### The matching on the chains -/

/-- The partitions in a finite set of proper partitions. -/
def partitionSet (σ : Finset (ProperPartition V)) : Set (Setoid V) :=
  Subtype.val '' (σ : Set (ProperPartition V))

theorem mem_partitionSet {σ : Finset (ProperPartition V)} {r : ProperPartition V} :
    r.1 ∈ partitionSet σ ↔ r ∈ σ :=
  Subtype.val_injective.mem_set_image.trans Finset.mem_coe

theorem partitionSet_mono {σ τ : Finset (ProperPartition V)} (h : σ ⊆ τ) :
    partitionSet σ ⊆ partitionSet τ := image_mono (Finset.coe_subset.2 h)

theorem isChain_partitionSet {σ : Finset (ProperPartition V)}
    (h : IsChain (· ≤ ·) (σ : Set (ProperPartition V))) : IsChain (· ≤ ·) (partitionSet σ) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  exact h ha hb fun e => hab (congrArg Subtype.val e)

/-- `IsPartitionToggle v σ x` means that `σ` is a chain, that at least two points are not in its
stem, and that `x` is its pivot. -/
def IsPartitionToggle (v : V) (σ : Finset (ProperPartition V)) (x : ProperPartition V) : Prop :=
  IsChain (· ≤ ·) (σ : Set (ProperPartition V)) ∧ (partitionStem v (partitionSet σ))ᶜ.Nontrivial ∧
    x.1 = partitionPivot v (partitionSet σ)

theorem IsPartitionToggle.unique {σ : Finset (ProperPartition V)} {x y : ProperPartition V}
    (hx : IsPartitionToggle v σ x) (hy : IsPartitionToggle v σ y) : x = y :=
  Subtype.ext (hx.2.2.trans hy.2.2.symm)

section Matching

variable [Finite V]

theorem exists_isPartitionToggle {σ : Finset (ProperPartition V)}
    (hσ : IsChain (· ≤ ·) (σ : Set (ProperPartition V)))
    (hS : (partitionStem v (partitionSet σ))ᶜ.Nontrivial) : ∃ x, IsPartitionToggle v σ x :=
  ⟨⟨_, partitionPivot_ne_bot (isChain_partitionSet hσ) hS, partitionPivot_ne_top hS.nonempty⟩,
    hσ, hS, rfl⟩

variable [DecidableEq (ProperPartition V)]

/-- Adding the pivot does not change the stem and the pivot. -/
theorem IsPartitionToggle.insert_eq {σ : Finset (ProperPartition V)} {x : ProperPartition V}
    (h : IsPartitionToggle v σ x) :
    partitionStem v (partitionSet (insert x σ)) = partitionStem v (partitionSet σ) ∧
      partitionPivot v (partitionSet (insert x σ)) = partitionPivot v (partitionSet σ) := by
  have hD : ∀ s ≠ partitionPivot v (partitionSet σ),
      s ∈ partitionSet (insert x σ) ↔ s ∈ partitionSet σ := by
    intro s hs
    rw [partitionSet, Finset.coe_insert, image_insert_eq, mem_insert_iff, h.2.2]
    exact or_iff_right hs
  exact ⟨partitionStem_eq_of_forall (isChain_partitionSet h.1) h.2.1 hD,
    partitionPivot_eq_of_forall (isChain_partitionSet h.1) h.2.1 hD⟩

/-- Removing the pivot does not change the stem and the pivot. -/
theorem IsPartitionToggle.erase {σ : Finset (ProperPartition V)} {x : ProperPartition V}
    (h : IsPartitionToggle v σ x) : IsPartitionToggle v (σ.erase x) x := by
  have hD : ∀ s ≠ partitionPivot v (partitionSet σ),
      s ∈ partitionSet (σ.erase x) ↔ s ∈ partitionSet σ := by
    intro s hs
    refine ⟨fun hs' => partitionSet_mono (Finset.erase_subset _ _) hs', ?_⟩
    rintro ⟨s, hs', rfl⟩
    exact mem_partitionSet.2 (Finset.mem_erase.2 ⟨fun e => hs (e ▸ h.2.2), hs'⟩)
  refine ⟨h.1.mono (Finset.coe_subset.2 (Finset.erase_subset _ _)), ?_, ?_⟩
  · rw [partitionStem_eq_of_forall (isChain_partitionSet h.1) h.2.1 hD]
    exact h.2.1
  · rw [partitionPivot_eq_of_forall (isChain_partitionSet h.1) h.2.1 hD]
    exact h.2.2

omit [Finite V] in
/-- The union of a chain and its pivot is a chain. -/
theorem IsPartitionToggle.isChain_insert {σ : Finset (ProperPartition V)} {x : ProperPartition V}
    (h : IsPartitionToggle v σ x) :
    IsChain (· ≤ ·) ((insert x σ : Finset (ProperPartition V)) : Set (ProperPartition V)) := by
  rw [Finset.coe_insert]
  refine h.1.insert fun s hs _ => ?_
  have := partitionPivot_comparable (v := v) (isChain_partitionSet h.1) (mem_partitionSet.2 hs)
  rw [← h.2.2] at this
  exact this.symm

theorem IsPartitionToggle.insert {σ : Finset (ProperPartition V)} {x : ProperPartition V}
    (h : IsPartitionToggle v σ x) : IsPartitionToggle v (insert x σ) x := by
  refine ⟨h.isChain_insert, ?_, ?_⟩
  · rw [h.insert_eq.1]
    exact h.2.1
  · rw [h.insert_eq.2]
    exact h.2.2

/-- **The matching on the chains of the partition lattice.** The complex is the order complex of the
partitions of `V` different from `⊥` and `⊤`, and `v` is a point of `V`. A chain with at least two
points outside of its stem that does not contain its pivot `x` is matched with the union of the
chain and `{x}`. -/
def partitionChainMatching (v : V) :
    PosetMatching (Face (orderComplex (ProperPartition V)).toPreAbstractSimplicialComplex) :=
  PosetMatching.toggleMatching
    (· ∈ (orderComplex (ProperPartition V)).toPreAbstractSimplicialComplex)
    (IsPartitionToggle v) (fun _ _ _ => IsPartitionToggle.unique)
    fun _ _ => IsPartitionToggle.insert

theorem mem_lower_partitionChainMatching
    {σ : Face (orderComplex (ProperPartition V)).toPreAbstractSimplicialComplex} :
    σ ∈ (partitionChainMatching v).lower ↔ ∃ x, IsPartitionToggle v σ.1 x ∧ x ∉ σ.1 := by
  refine PosetMatching.mem_lower_toggleMatching.trans (exists_congr fun x =>
    and_congr_right fun h => and_iff_left ?_)
  exact mem_orderComplex_iff.2 ⟨Finset.insert_nonempty _ _, h.isChain_insert⟩

theorem coe_up_partitionChainMatching
    {σ : Face (orderComplex (ProperPartition V)).toPreAbstractSimplicialComplex}
    {x : ProperPartition V} (hx : IsPartitionToggle v σ.1 x) (hxσ : x ∉ σ.1) :
    ((partitionChainMatching v).up σ).1 = insert x σ.1 :=
  PosetMatching.coe_up_toggleMatching hx hxσ
    (mem_orderComplex_iff.2 ⟨Finset.insert_nonempty _ _, hx.isChain_insert⟩)

omit [DecidableEq (ProperPartition V)] in
/-- If `σ ⊆ τ` are chains, then the stem of `σ` is smaller than that of `τ`, or the stems are equal
and the pivot of `τ` is at most the pivot of `σ`. -/
theorem partitionStem_lt_or_pivot_le {σ τ : Finset (ProperPartition V)} (h : σ ⊆ τ) :
    toLex ((partitionStem v (partitionSet σ)).ncard,
        OrderDual.toDual (partitionPivot v (partitionSet σ))) ≤
      toLex ((partitionStem v (partitionSet τ)).ncard,
        OrderDual.toDual (partitionPivot v (partitionSet τ))) := by
  have hsub := partitionStem_mono (v := v) (partitionSet_mono h)
  rw [Prod.Lex.toLex_le_toLex]
  refine (ncard_le_ncard hsub).lt_or_eq.imp id fun e => ⟨e, ?_⟩
  have e := eq_of_subset_of_ncard_le hsub e.ge
  refine OrderDual.toDual_le_toDual.2 ?_
  rw [partitionPivot, partitionPivot, abovePartitions, abovePartitions, ← e]
  exact inf_le_inf_right _ (sInf_le_sInf fun r hr =>
    ⟨hr.1.imp (fun h' => partitionSet_mono h h') id, hr.2⟩)

/-- **The matching on the chains of the partition lattice is acyclic.** -/
theorem isAcyclic_partitionChainMatching (v : V) : (partitionChainMatching v).IsAcyclic := by
  refine PosetMatching.isAcyclic_of_strictMono_step (Q := (ℕ ×ₗ (Setoid V)ᵒᵈ) ×ₗ ℕ)
    (fun σ => toLex (toLex ((partitionStem v (partitionSet σ.1)).ncard,
        OrderDual.toDual (partitionPivot v (partitionSet σ.1))), σ.1.card)) ?_
  rintro σ' σ ⟨hσ', hσ, hne, hlt⟩
  obtain ⟨x, hx, hxσ⟩ := mem_lower_partitionChainMatching.mp hσ
  obtain ⟨x', hx', hxσ'⟩ := mem_lower_partitionChainMatching.mp hσ'
  have hsub : σ'.1 ⊆ insert x σ.1 := coe_up_partitionChainMatching hx hxσ ▸ hlt.le
  have hle := partitionStem_lt_or_pivot_le (v := v) hsub
  rw [hx.insert_eq.1, hx.insert_eq.2] at hle
  rw [Prod.Lex.toLex_lt_toLex]
  refine hle.lt_or_eq.imp id fun e => ⟨e, Finset.card_lt_card (lt_of_le_of_ne ?_ fun h =>
    hne (Subtype.ext h))⟩
  have e : partitionPivot v (partitionSet σ'.1) = partitionPivot v (partitionSet σ.1) :=
    OrderDual.toDual.injective (Prod.mk.inj (toLex.injective e)).2
  obtain rfl : x' = x := Subtype.ext (hx'.2.2.trans (e.trans hx.2.2.symm))
  exact (Finset.subset_insert_iff_of_notMem hxσ').mp hsub

end Matching

/-! ### Words and flags of partitions -/

section Words

variable {N : ℕ}

/-- The set of the first `j + 1` letters of a word `w`. -/
def wordBlock (w : Fin N ≃ V) (j : ℕ) : Set V := w '' {i | (i : ℕ) ≤ j}

theorem mem_wordBlock {w : Fin N ≃ V} {j : ℕ} {x : V} :
    x ∈ wordBlock w j ↔ (w.symm x : ℕ) ≤ j := by
  rw [wordBlock, w.image_eq_preimage_symm]
  rfl

theorem apply_mem_wordBlock {w : Fin N ≃ V} {j : ℕ} {i : Fin N} :
    w i ∈ wordBlock w j ↔ (i : ℕ) ≤ j := by
  rw [mem_wordBlock, w.symm_apply_apply]

theorem wordBlock_zero [NeZero N] (w : Fin N ≃ V) : wordBlock w 0 = {w 0} := by
  ext x
  rw [mem_wordBlock, Nat.le_zero, mem_singleton_iff, ← w.symm_apply_eq, Fin.ext_iff, Fin.val_zero]

theorem wordBlock_succ (w : Fin N ≃ V) {j : ℕ} (hj : j + 1 < N) :
    wordBlock w (j + 1) = insert (w ⟨j + 1, hj⟩) (wordBlock w j) := by
  ext x
  rw [mem_insert_iff, mem_wordBlock, mem_wordBlock, ← w.symm_apply_eq, Fin.ext_iff]
  change _ ↔ (w.symm x : ℕ) = j + 1 ∨ _
  omega

theorem ncard_wordBlock (w : Fin N ≃ V) {j : ℕ} (hj : j < N) : (wordBlock w j).ncard = j + 1 := by
  rw [wordBlock, ncard_image_of_injective _ w.injective]
  have : {i : Fin N | (i : ℕ) ≤ j} = ((Finset.Iic (⟨j, hj⟩ : Fin N) : Finset (Fin N)) : Set _) := by
    ext i
    rw [Finset.mem_coe, Finset.mem_Iic]
    rfl
  rw [this, ncard_coe_finset, Fin.card_Iic]

theorem wordBlock_subset_iff (w : Fin N ≃ V) {j k : ℕ} (hj : j < N) :
    wordBlock w j ⊆ wordBlock w k ↔ j ≤ k :=
  ⟨fun h => apply_mem_wordBlock.1 (h (apply_mem_wordBlock.2 (le_refl ((⟨j, hj⟩ : Fin N) : ℕ)))),
    fun h _ hx => mem_wordBlock.2 ((mem_wordBlock.1 hx).trans h)⟩

/-- Adding a point to the block of `v`. -/
theorem blockSetoid_insert {x : V} (hv : v ∈ B) :
    blockSetoid (insert x B) = mergeBlocks (blockSetoid B) v x := by
  refine le_antisymm (blockSetoid_le_iff.2 fun y hy z hz => ?_)
    (mergeBlocks_le_iff.2 ⟨blockSetoid_mono (subset_insert _ _),
      .inr ⟨mem_insert_of_mem _ hv, mem_insert _ _⟩⟩)
  have : ∀ y ∈ insert x B, blockSetoid B v y ∨ blockSetoid B x y := by
    rintro y (rfl | hy)
    exacts [.inr (.inl rfl), .inl (.inr ⟨hv, hy⟩)]
  exact .inr ⟨this y hy, this z hz⟩

theorem blockSetoid_covBy_insert {x : V} (hv : v ∈ B) (hx : x ∉ B) :
    blockSetoid B ⋖ blockSetoid (insert x B) := by
  rw [blockSetoid_insert hv]
  exact covBy_mergeBlocks fun h => hx ((blockSetoid_apply_of_mem hv).1 h)

/-- Every set that is reached from `{v}` consists of the first letters of a word, such that the
partitions that belong to the shorter beginnings of the word are in `C`. -/
theorem exists_word_of_isPartitionStem [Finite V] [NeZero N] (hV : Nat.card V = N)
    (h : IsPartitionStem v C B) :
    ∀ k, B.ncard = k + 1 → ∃ w : Fin N ≃ V, w 0 = v ∧ wordBlock w k = B ∧
      ∀ j, 1 ≤ j → j ≤ k → blockSetoid (wordBlock w j) ∈ C := by
  classical
  induction h with
  | singleton =>
    intro k hk
    obtain rfl : k = 0 := by
      rw [ncard_singleton] at hk
      omega
    let e := (Finite.equivFinOfCardEq hV).symm
    have hw : (e.trans (Equiv.swap (e 0) v)) 0 = v := Equiv.swap_apply_left _ _
    exact ⟨e.trans (Equiv.swap (e 0) v), hw, (wordBlock_zero _).trans (by rw [hw]),
      fun j hj hj' => by omega⟩
  | @insert B x hB hx hC ih =>
    intro k hk
    rw [ncard_insert_of_notMem hx] at hk
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by
      have := (ncard_pos (toFinite B)).2 ⟨v, hB.mem⟩
      omega⟩
    obtain ⟨w, hw, hwB, hwC⟩ := ih k (by omega)
    have hkN : k + 1 < N := by
      have := ncard_le_card (insert x B)
      rw [ncard_insert_of_notMem hx, hV] at this
      omega
    have hxk : k < (w.symm x : ℕ) := by
      rw [← hwB, mem_wordBlock] at hx
      omega
    let w' := (Equiv.swap ⟨k + 1, hkN⟩ (w.symm x)).trans w
    have hfix : ∀ i : Fin N, (i : ℕ) ≤ k → w' i = w i := fun i hi => by
      refine congrArg w (Equiv.swap_apply_of_ne_of_ne (fun e => ?_) fun e => ?_)
      · have := congrArg Fin.val e
        simp only at this
        omega
      · have := congrArg Fin.val e
        omega
    have hblock : ∀ j ≤ k, wordBlock w' j = wordBlock w j := fun j hj =>
      image_congr fun i hi => hfix i (le_trans hi hj)
    have hblock' : wordBlock w' (k + 1) = insert x B := by
      rw [wordBlock_succ _ hkN, hblock k le_rfl, hwB]
      congr 1
      change w (Equiv.swap _ _ _) = x
      rw [Equiv.swap_apply_left, w.apply_symm_apply]
    refine ⟨w', (hfix 0 (Nat.zero_le k)).trans hw, hblock', fun j hj hj' => ?_⟩
    rcases hj'.lt_or_eq with hj' | rfl
    · rw [hblock j (by omega)]
      exact hwC j hj (by omega)
    · exact hblock' ▸ hC

variable {m : ℕ}

theorem wordBlock_ne (w : Fin (m + 3) ≃ V) (j : Fin (m + 1)) :
    blockSetoid (wordBlock w (j + 1)) ≠ ⊥ ∧ blockSetoid (wordBlock w (j + 1)) ≠ ⊤ := by
  have h₀ : w 0 ∈ wordBlock w (j + 1) := apply_mem_wordBlock.2 (Nat.zero_le _)
  constructor <;> intro h
  · have : blockSetoid (wordBlock w (j + 1)) (w 0) (w 1) :=
      .inr ⟨h₀, apply_mem_wordBlock.2 (by simp)⟩
    rw [h] at this
    exact absurd (w.injective this) (by simp)
  · have : blockSetoid (wordBlock w (j + 1)) (w 0) (w (Fin.last _)) := h ▸ trivial
    have := apply_mem_wordBlock.1 ((blockSetoid_apply_of_mem h₀).1 this)
    rw [Fin.val_last] at this
    omega

/-- For a word `w = (w₀, …, wₙ₋₁)` with `n = m + 3` letters, the partition with the block
`{w₀, …, wⱼ₊₁}` and one-element blocks, for `0 ≤ j ≤ m`. -/
def flagPartition (w : Fin (m + 3) ≃ V) (j : Fin (m + 1)) : ProperPartition V :=
  ⟨blockSetoid (wordBlock w (j + 1)), wordBlock_ne w j⟩

theorem flagPartition_le_iff {w : Fin (m + 3) ≃ V} {i j : Fin (m + 1)} :
    flagPartition w i ≤ flagPartition w j ↔ i ≤ j := by
  have h₀ : ∀ j, w 0 ∈ wordBlock w j := fun j => apply_mem_wordBlock.2 (Nat.zero_le _)
  refine (blockSetoid_le_blockSetoid_iff (h₀ _) (h₀ _)).trans
    ((wordBlock_subset_iff w (by omega)).trans ?_)
  rw [Fin.le_def]
  omega

/-- The partitions `flagPartition w j` as an order embedding. -/
def flagEmbedding (w : Fin (m + 3) ≃ V) : Fin (m + 1) ↪o ProperPartition V :=
  OrderEmbedding.ofMapLEIff (flagPartition w) fun _ _ => flagPartition_le_iff

/-- **The critical chains of maximal dimension.** The chain of the partitions with the blocks
`{w₀, w₁} ⊂ {w₀, w₁, w₂} ⊂ ⋯ ⊂ {w₀, …, wₘ₊₁}` and one-element blocks, for a word `w` with `m + 3`
letters. -/
def flagChain (w : Fin (m + 3) ≃ V) : Finset (ProperPartition V) :=
  Finset.univ.map (flagEmbedding w).toEmbedding

theorem mem_flagChain {w : Fin (m + 3) ≃ V} {r : ProperPartition V} :
    r ∈ flagChain w ↔ ∃ j, flagPartition w j = r := by
  rw [flagChain, Finset.mem_map]
  exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, Finset.mem_univ j, h⟩⟩

theorem card_flagChain (w : Fin (m + 3) ≃ V) : (flagChain w).card = m + 1 := by
  rw [flagChain, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem isChain_flagChain (w : Fin (m + 3) ≃ V) :
    IsChain (· ≤ ·) (flagChain w : Set (ProperPartition V)) := by
  rintro r hr s hs -
  obtain ⟨i, rfl⟩ := mem_flagChain.1 (Finset.mem_coe.1 hr)
  obtain ⟨j, rfl⟩ := mem_flagChain.1 (Finset.mem_coe.1 hs)
  exact (le_total i j).imp flagPartition_le_iff.2 flagPartition_le_iff.2

theorem flagChain_mem_orderComplex (w : Fin (m + 3) ≃ V) :
    flagChain w ∈ orderComplex (ProperPartition V) :=
  mem_orderComplex_iff.2 ⟨Finset.card_pos.1 (by rw [card_flagChain]; omega), isChain_flagChain w⟩

/-- Different words with the same first letter have different chains. -/
theorem flagChain_injective {w w' : Fin (m + 3) ≃ V} (h₀ : w 0 = w' 0)
    (h : flagChain w = flagChain w') : w = w' := by
  -- the beginnings of the words are equal
  have hle : ∀ (w w' : Fin (m + 3) ≃ V), w 0 = w' 0 → flagChain w = flagChain w' →
      ∀ j ≤ m + 1, wordBlock w j = wordBlock w' j := by
    intro w w' h₀ h j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · rw [wordBlock_zero, wordBlock_zero, h₀]
    obtain ⟨j, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    obtain ⟨i, hi⟩ := mem_flagChain.1 (h ▸ mem_flagChain.2 ⟨⟨j, by omega⟩, rfl⟩ :
      flagPartition w ⟨j, by omega⟩ ∈ flagChain w')
    have hi : wordBlock w' (i + 1) = wordBlock w (j + 1) := blockSetoid_injOn (w 0)
      (h₀ ▸ apply_mem_wordBlock.2 (Nat.zero_le _) : w 0 ∈ wordBlock w' _)
      (apply_mem_wordBlock.2 (Nat.zero_le _)) (congrArg Subtype.val hi)
    have hc := congrArg ncard hi
    rw [ncard_wordBlock _ (by omega), ncard_wordBlock _ (by omega)] at hc
    rw [← hi, Nat.add_right_cancel hc]
  have key := hle w w' h₀ h
  -- hence the positions of all letters are equal
  have hpos : ∀ x, (w.symm x : ℕ) = w'.symm x := by
    have aux : ∀ x, ∀ j ≤ m + 1, (w.symm x : ℕ) ≤ j ↔ (w'.symm x : ℕ) ≤ j := fun x j hj => by
      rw [← mem_wordBlock, ← mem_wordBlock, key j hj]
    intro x
    have h₁ := (w.symm x).2
    have h₂ := (w'.symm x).2
    by_cases hx : (w.symm x : ℕ) ≤ m + 1
    · have h₃ := (aux x _ hx).1 le_rfl
      have h₄ := (aux x _ (h₃.trans hx)).2 le_rfl
      omega
    · have : ¬ (w'.symm x : ℕ) ≤ m + 1 := fun h => hx ((aux x _ le_rfl).2 h)
      omega
  have : w.symm = w'.symm := Equiv.ext fun x => Fin.ext (hpos x)
  rw [← w.symm_symm, this, w'.symm_symm]

/-- The beginnings of `w` are reached from its first letter by partitions in `flagChain w`. -/
theorem isPartitionStem_wordBlock (w : Fin (m + 3) ≃ V) : ∀ j ≤ m + 1,
    IsPartitionStem (w 0) (partitionSet (flagChain w)) (wordBlock w j) := by
  intro j
  induction j with
  | zero => exact fun _ => wordBlock_zero w ▸ .singleton
  | succ j ih =>
    intro hj
    rw [wordBlock_succ w (by omega)]
    refine .insert (ih (by omega)) (fun h => ?_) ?_
    · have := apply_mem_wordBlock.1 h
      simp only at this
      omega
    · rw [← wordBlock_succ w (by omega)]
      exact mem_partitionSet.2 (mem_flagChain.2 ⟨⟨j, by omega⟩, rfl⟩ :
        flagPartition w ⟨j, by omega⟩ ∈ flagChain w)

/-- At most one point is not in the stem of the chain `flagChain w`. -/
theorem subsingleton_compl_partitionStem_flagChain (w : Fin (m + 3) ≃ V) :
    (partitionStem (w 0) (partitionSet (flagChain w)))ᶜ.Subsingleton := by
  have key : ∀ x ∈ (partitionStem (w 0) (partitionSet (flagChain w)))ᶜ, x = w (Fin.last _) := by
    intro x hx
    have : x ∉ wordBlock w (m + 1) := fun h =>
      hx ((isPartitionStem_wordBlock w _ le_rfl).subset h)
    rw [mem_wordBlock] at this
    rw [← w.symm_apply_eq, Fin.ext_iff, Fin.val_last]
    omega
  exact fun x hx y hy => (key x hx).trans (key y hy).symm

/-- The stem of a set of proper partitions is not the whole set. -/
theorem nonempty_compl_partitionStem [Finite V] (hV : Nat.card V = m + 3)
    {σ : Finset (ProperPartition V)} (hσ : IsChain (· ≤ ·) (σ : Set (ProperPartition V))) :
    (partitionStem v (partitionSet σ))ᶜ.Nonempty := by
  rw [nonempty_compl]
  intro h
  rcases blockSetoid_partitionStem_eq_or_mem (v := v) (isChain_partitionSet hσ) with h' | h'
  · have := congrArg ncard (h'.symm.trans h)
    rw [ncard_singleton, ncard_univ, hV] at this
    omega
  · rw [h, blockSetoid_univ] at h'
    obtain ⟨r, -, hr⟩ := h'
    exact r.2.2 hr

/-- A chain with only one point outside of its stem is one of the chains `flagChain w`. -/
theorem exists_eq_flagChain [Finite V] (hV : Nat.card V = m + 3) {σ : Finset (ProperPartition V)}
    (hσ : IsChain (· ≤ ·) (σ : Set (ProperPartition V)))
    (hS : (partitionStem v (partitionSet σ))ᶜ.Subsingleton) :
    ∃ w : Fin (m + 3) ≃ V, w 0 = v ∧ flagChain w = σ := by
  have hcard : (partitionStem v (partitionSet σ)).ncard = m + 1 + 1 := by
    have h₁ := ncard_add_ncard_compl (partitionStem v (partitionSet σ))
    have h₂ := ncard_le_one_iff_subsingleton.2 hS
    have h₃ := (ncard_pos (toFinite _)).2 (nonempty_compl_partitionStem (v := v) hV hσ)
    omega
  obtain ⟨w, hw, -, hwσ⟩ := exists_word_of_isPartitionStem hV
    (isPartitionStem_partitionStem (isChain_partitionSet hσ)) _ hcard
  have hsub : flagChain w ⊆ σ := fun r hr => by
    obtain ⟨j, rfl⟩ := mem_flagChain.1 hr
    exact mem_partitionSet.1 (hwσ (j + 1) (by omega) (by omega))
  refine ⟨w, hw, hsub.antisymm fun s hs => ?_⟩
  have h₀ : ∀ j, w 0 ∈ wordBlock w j := fun j => apply_mem_wordBlock.2 (Nat.zero_le _)
  have hcov : ∀ j ≤ m + 1, blockSetoid (wordBlock w j) ⋖ blockSetoid (wordBlock w (j + 1)) := by
    intro j hj
    rw [wordBlock_succ w (by omega)]
    refine blockSetoid_covBy_insert (h₀ j) fun h => ?_
    have := apply_mem_wordBlock.1 h
    simp only at this
    omega
  -- an element between two neighbours of the chain is one of them
  by_contra hs'
  have hne : ∀ j ≤ m + 1, blockSetoid (wordBlock w j) ≠ s.1 := by
    intro j hj h
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · rw [wordBlock_zero, blockSetoid_singleton] at h
      exact s.2.1 h.symm
    · refine hs' (mem_flagChain.2 ⟨⟨j - 1, by omega⟩, Subtype.ext ?_⟩)
      change blockSetoid (wordBlock w (j - 1 + 1)) = s.1
      rwa [Nat.sub_add_cancel hj']
  have key : ∀ j ≤ m + 1, blockSetoid (wordBlock w j) < s.1 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [wordBlock_zero, blockSetoid_singleton]
      exact bot_lt_iff_ne_bot.2 s.2.1
    | succ j ih =>
      intro hj
      refine lt_of_le_of_ne ?_ (hne _ hj)
      refine ((isChain_partitionSet hσ).total (hwσ (j + 1) (by omega) hj)
        (mem_partitionSet.2 hs)).resolve_right fun h => ?_
      exact (hcov j (by omega)).2 (ih (by omega)) (lt_of_le_of_ne h (hne _ hj).symm)
  have htop : blockSetoid (wordBlock w (m + 1 + 1)) = ⊤ := by
    rw [← blockSetoid_univ]
    congr 1
    refine eq_univ_of_forall fun x => mem_wordBlock.2 ?_
    omega
  exact (htop ▸ hcov (m + 1) le_rfl).2 (key _ le_rfl) (lt_top_iff_ne_top.2 s.2.2)

/-! ### The critical chains -/

/-- A chain of partitions different from `⊥` and `⊤` has at most `n - 2` elements. -/
theorem card_le_of_isChain_properPartition [Finite V] (hV : Nat.card V = m + 3)
    {σ : Finset (ProperPartition V)} (hσ : IsChain (· ≤ ·) (σ : Set (ProperPartition V))) :
    σ.card ≤ m + 1 := by
  have : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  have hinj : Set.InjOn (fun r : ProperPartition V => partitionRank r.1) σ := by
    intro r hr s hs h
    by_contra hne
    rcases hσ hr hs hne with h' | h'
    · exact (partitionRank_strictMono (lt_of_le_of_ne h' fun e => hne (Subtype.ext e))).ne h
    · exact (partitionRank_strictMono (lt_of_le_of_ne h' fun e =>
        hne (Subtype.ext e.symm))).ne h.symm
  have hmaps : Set.MapsTo (fun r : ProperPartition V => partitionRank r.1) σ
      (Finset.Icc 1 (m + 1) : Finset ℕ) := by
    intro r _
    have h₁ := partitionRank_strictMono (bot_lt_iff_ne_bot.2 r.2.1)
    have h₂ := partitionRank_strictMono (lt_top_iff_ne_top.2 r.2.2)
    rw [partitionRank_bot] at h₁
    rw [partitionRank_top, hV] at h₂
    exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨h₁, Nat.lt_succ_iff.1 h₂⟩)
  simpa using Finset.card_le_card_of_injOn _ hmaps hinj

/-- For at least three points, the partition into `{v}` and its complement is different from `⊥` and
`⊤`. -/
theorem splitSetoid_singleton_ne [Finite V] (hV : Nat.card V = m + 3) (v : V) :
    splitSetoid ({v} : Set V) ≠ ⊥ ∧ splitSetoid ({v} : Set V) ≠ ⊤ := by
  obtain ⟨x, hx, y, hy, hxy⟩ : ({v}ᶜ : Set V).Nontrivial := by
    rw [← one_lt_ncard_iff_nontrivial]
    have := ncard_add_ncard_compl ({v} : Set V)
    rw [ncard_singleton] at this
    omega
  constructor <;> intro h
  · have : splitSetoid ({v} : Set V) x y := iff_of_false hx hy
    rw [h] at this
    exact hxy this
  · have : splitSetoid ({v} : Set V) v x := h ▸ trivial
    exact hx (this.1 rfl)

/-- The critical vertex: the partition into `{v}` and its complement. -/
def splitVertex [Finite V] (hV : Nat.card V = m + 3) (v : V) : ProperPartition V :=
  ⟨splitSetoid {v}, splitSetoid_singleton_ne hV v⟩

theorem partitionStem_splitVertex [Finite V] (hV : Nat.card V = m + 3) (v : V) :
    partitionStem v (partitionSet {splitVertex hV v}) = {v} := by
  have hc : IsChain (· ≤ ·) (({splitVertex hV v} : Finset (ProperPartition V)) :
      Set (ProperPartition V)) := by
    rw [Finset.coe_singleton]
    exact Set.subsingleton_singleton.isChain
  refine (blockSetoid_partitionStem_eq_or_mem (v := v) (isChain_partitionSet hc)).elim id
    fun h => ?_
  obtain ⟨r, hr, hr'⟩ := h
  obtain rfl := Finset.mem_singleton.1 (Finset.mem_coe.1 hr)
  have hr' : splitSetoid {v} =
    blockSetoid (partitionStem v (partitionSet {splitVertex hV v})) := hr'
  refine subset_antisymm (fun x hx => ?_) (singleton_subset_iff.2 mem_partitionStem)
  have : splitSetoid ({v} : Set V) v x := hr' ▸ .inr ⟨mem_partitionStem, hx⟩
  exact this.1 rfl

/-- A vertex that is its own pivot is the partition into `{v}` and its complement. -/
theorem isPartitionToggle_singleton_iff [Finite V] (hV : Nat.card V = m + 3)
    {x : ProperPartition V} : IsPartitionToggle v {x} x ↔ x = splitVertex hV v := by
  have hpiv : ∀ x : ProperPartition V, partitionStem v (partitionSet {x}) = {v} →
      x.1 ≤ splitSetoid {v} → partitionPivot v (partitionSet {x}) = splitSetoid {v} := by
    intro x hx hle
    have : sInf (abovePartitions v (partitionSet {x})) = ⊤ := by
      rw [sInf_eq_top]
      rintro r ⟨⟨r, hr, rfl⟩ | hr, hr'⟩
      · obtain rfl := Finset.mem_singleton.1 (Finset.mem_coe.1 hr)
        exact absurd (hx ▸ hle) hr'
      · exact hr
    rw [partitionPivot, this, top_inf_eq, hx]
  constructor
  · intro h
    have hc := isChain_partitionSet h.1
    have hx : partitionStem v (partitionSet {x}) = {v} := by
      refine (blockSetoid_partitionStem_eq_or_mem (v := v) hc).elim id fun h' => ?_
      obtain ⟨r, hr, hr'⟩ := h'
      obtain rfl := Finset.mem_singleton.1 (Finset.mem_coe.1 hr)
      exact absurd (h.2.2.symm.trans hr') (partitionPivot_ne hc h.2.1)
    refine Subtype.ext (h.2.2.trans (hpiv x hx ?_))
    exact h.2.2.le.trans (hx ▸ partitionPivot_le_splitSetoid)
  · rintro rfl
    have hst := partitionStem_splitVertex hV v
    refine ⟨?_, ?_, (hpiv _ hst le_rfl).symm⟩
    · rw [Finset.coe_singleton]
      exact Set.subsingleton_singleton.isChain
    · rw [hst, ← one_lt_ncard_iff_nontrivial]
      have := ncard_add_ncard_compl ({v} : Set V)
      rw [ncard_singleton] at this
      omega

/-- **The critical chains**: the vertex given by the partition into `{v}` and its complement, and
the chains `flagChain w` for the words `w` that begin with `v`. -/
theorem mem_critical_partitionChainMatching [Finite V] [DecidableEq (ProperPartition V)]
    (hV : Nat.card V = m + 3)
    {σ : Face (orderComplex (ProperPartition V)).toPreAbstractSimplicialComplex} :
    σ ∈ (partitionChainMatching v).critical ↔
      σ.1 = {splitVertex hV v} ∨ ∃ w : Fin (m + 3) ≃ V, w 0 = v ∧ flagChain w = σ.1 := by
  have hσ : IsChain (· ≤ ·) (σ.1 : Set (ProperPartition V)) := (mem_orderComplex_iff.1 σ.2).2
  constructor
  · intro h
    by_cases hS : (partitionStem v (partitionSet σ.1))ᶜ.Nontrivial
    · refine .inl ?_
      obtain ⟨x, hx⟩ := exists_isPartitionToggle hσ hS
      have hxσ : x ∈ σ.1 := by
        by_contra hxσ
        exact h.1 (mem_lower_partitionChainMatching.2 ⟨x, hx, hxσ⟩)
      have hempty : σ.1.erase x = ∅ := by
        by_contra hne
        exact h.2 (PosetMatching.mem_upper_toggleMatching.2 ⟨x, hxσ, hx.erase,
          mem_orderComplex_iff.2 ⟨Finset.nonempty_iff_ne_empty.2 hne, hx.erase.1⟩⟩)
      have hσx : σ.1 = {x} := by rw [← Finset.insert_erase hxσ, hempty, insert_empty_eq]
      rw [hσx] at hx ⊢
      rw [(isPartitionToggle_singleton_iff hV).1 hx]
    · exact .inr (exists_eq_flagChain hV hσ (not_nontrivial_iff.1 hS))
  · rintro (h | ⟨w, rfl, h⟩)
    · have htog := (isPartitionToggle_singleton_iff hV (v := v)).2 rfl
      rw [← h] at htog
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · obtain ⟨x, hx, hxσ⟩ := mem_lower_partitionChainMatching.1 h'
        obtain rfl := hx.unique htog
        exact hxσ (h ▸ Finset.mem_singleton_self _)
      · obtain ⟨x, hxσ, -, hne⟩ := PosetMatching.mem_upper_toggleMatching.1 h'
        rw [h] at hxσ hne
        obtain rfl := Finset.mem_singleton.1 hxσ
        rw [Finset.erase_singleton] at hne
        exact Finset.not_nonempty_empty (mem_orderComplex_iff.1 hne).1
    · have hS := subsingleton_compl_partitionStem_flagChain w
      rw [h] at hS
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · obtain ⟨x, hx, -⟩ := mem_lower_partitionChainMatching.1 h'
        exact not_nontrivial_iff.2 hS hx.2.1
      · obtain ⟨x, hxσ, hx, -⟩ := PosetMatching.mem_upper_toggleMatching.1 h'
        have := hx.insert
        rw [Finset.insert_erase hxσ] at this
        exact not_nontrivial_iff.2 hS this.2.1

theorem flagChain_ne_splitVertex [Finite V] (hV : Nat.card V = m + 3) (w : Fin (m + 3) ≃ V) :
    flagChain w ≠ {splitVertex hV (w 0)} := fun h => by
  have h₁ := subsingleton_compl_partitionStem_flagChain w
  rw [h] at h₁
  exact not_nontrivial_iff.2 h₁ ((isPartitionToggle_singleton_iff hV (v := w 0)).2 rfl).2.1

/-- The words with `m + 3` letters that contain every point of `V` once and begin with `v`. -/
abbrev PointedWord (V : Type*) (m : ℕ) (v : V) : Type _ := {w : Fin (m + 3) ≃ V // w 0 = v}

/-- There are `(n - 1)!` words with `n` different letters that begin with a given letter. -/
theorem natCard_pointedWords [Finite V] (hV : Nat.card V = m + 3) (v : V) :
    Nat.card (PointedWord V m v) = (m + 2)! := by
  classical
  let e := (Finite.equivFinOfCardEq hV).symm
  let e₀ : Fin (m + 3) ≃ V := e.trans (Equiv.swap (e 0) v)
  have he₀ : e₀ 0 = v := Equiv.swap_apply_left _ _
  let f : PointedWord V m v ≃ {p : Fin (m + 3) × Equiv.Perm (Fin (m + 2)) // p.1 = 0} :=
    ((Equiv.equivCongr (.refl _) e₀.symm).trans Equiv.Perm.decomposeFin).subtypeEquiv fun w => by
      change w 0 = v ↔ (Equiv.Perm.decomposeFin (w.trans e₀.symm)).1 = 0
      have : (Equiv.Perm.decomposeFin (w.trans e₀.symm)).1 = (w.trans e₀.symm) 0 := by
        conv_rhs => rw [← Equiv.Perm.decomposeFin.symm_apply_apply (w.trans e₀.symm)]
        exact (Equiv.Perm.decomposeFin_symm_apply_zero _ _).symm
      rw [this, Equiv.trans_apply, e₀.symm_apply_eq, he₀]
  let g : {p : Fin (m + 3) × Equiv.Perm (Fin (m + 2)) // p.1 = 0} ≃ Equiv.Perm (Fin (m + 2)) :=
    { toFun := fun p => p.1.2
      invFun := fun σ => ⟨(0, σ), rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext p.2.symm rfl)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr (f.trans g), Nat.card_perm, Nat.card_fin]

/-- The words with the letters `0, …, m + 2` that begin with `0` correspond to the permutations of
the other letters: the word of `σ` is `0, σ 0 + 1, …, σ (m + 1) + 1`. -/
def permWordEquiv (m : ℕ) : Equiv.Perm (Fin (m + 2)) ≃ PointedWord (Fin (m + 3)) m 0 where
  toFun σ := ⟨Equiv.Perm.decomposeFin.symm (0, σ), Equiv.Perm.decomposeFin_symm_apply_zero 0 σ⟩
  invFun w := (Equiv.Perm.decomposeFin w.1).2
  left_inv σ := congrArg Prod.snd (Equiv.Perm.decomposeFin.apply_symm_apply (0, σ))
  right_inv w := by
    refine Subtype.ext ((Equiv.symm_apply_eq _).2 (Prod.ext ?_ rfl))
    have h := Equiv.Perm.decomposeFin_symm_apply_zero (Equiv.Perm.decomposeFin w.1).1
      (Equiv.Perm.decomposeFin w.1).2
    rw [Prod.mk.eta, Equiv.symm_apply_apply] at h
    exact w.2.symm.trans h

theorem permWordEquiv_zero (σ : Equiv.Perm (Fin (m + 2))) : (permWordEquiv m σ).1 0 = 0 :=
  (permWordEquiv m σ).2

theorem permWordEquiv_succ (σ : Equiv.Perm (Fin (m + 2))) (i : Fin (m + 2)) :
    (permWordEquiv m σ).1 i.succ = (σ i).succ := by
  refine (Equiv.Perm.decomposeFin_symm_apply_succ σ 0 i).trans ?_
  rw [Equiv.swap_self, Equiv.refl_apply]

/-- The first letters of the word of a permutation. -/
theorem wordBlock_permWordEquiv (σ : Equiv.Perm (Fin (m + 2))) (j : ℕ) :
    wordBlock (permWordEquiv m σ).1 (j + 1) =
      insert 0 ((fun i => (σ i).succ) '' {i | (i : ℕ) ≤ j}) := by
  ext x
  rw [wordBlock, mem_insert_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    induction i using Fin.cases with
    | zero => exact .inl (permWordEquiv_zero σ)
    | succ i =>
      exact .inr ⟨i, Nat.succ_le_succ_iff.1 ((Fin.val_succ i).ge.trans hi),
        (permWordEquiv_succ σ i).symm⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨0, Nat.zero_le _, permWordEquiv_zero σ⟩
    · exact ⟨i.succ, (Fin.val_succ i).le.trans (Nat.succ_le_succ hi), permWordEquiv_succ σ i⟩

/-- The critical chains different from the critical vertex correspond to the words that begin with
`v`. -/
def criticalChainEquiv [Finite V] [DecidableEq (ProperPartition V)]
    (hV : Nat.card V = m + 3) (v : V)
    {v₀ : Face (orderComplex (ProperPartition V)).toPreAbstractSimplicialComplex}
    (hv₀ : v₀.1 = {splitVertex hV v}) :
    PointedWord V m v ≃ {σ // σ ∈ (partitionChainMatching v).critical ∧ σ ≠ v₀} :=
  Equiv.ofBijective
    (fun w => ⟨⟨flagChain w.1, flagChain_mem_orderComplex w.1⟩,
      (mem_critical_partitionChainMatching hV).2 (.inr ⟨w.1, w.2, rfl⟩), fun h =>
        flagChain_ne_splitVertex hV w.1 ((congrArg Subtype.val h).trans (by rw [hv₀, w.2]))⟩)
    ⟨fun w w' h => Subtype.ext (flagChain_injective (w.2.trans w'.2.symm)
      (congrArg (fun σ => σ.1.1) h)), fun σ => by
        obtain h | ⟨w, hw, h⟩ := (mem_critical_partitionChainMatching hV).1 σ.2.1
        · exact absurd (Subtype.ext (h.trans hv₀.symm)) σ.2.2
        · exact ⟨⟨w, hw⟩, Subtype.ext (Subtype.ext h)⟩⟩

end Words

/-! ### The homotopy type -/

section HomotopyType

variable {m : ℕ}

/-- **The order complex of the partition lattice.** For a set `V` with `n = m + 3` points, the order
complex of the poset of the partitions of `V` different from `⊥` and `⊤` is homotopy equivalent to a
wedge of `(n - 1)!` spheres of dimension `n - 3 = m`. -/
theorem nonempty_homotopyEquiv_sphereBouquet_properPartition_aux {V : Type} [Finite V]
    (hV : Nat.card V = m + 3) :
    Nonempty ((orderComplex (ProperPartition V)).Realization ≃ₕ
      TopCat.sphereBouquet (m + 2)! m) := by
  classical
  obtain ⟨v⟩ : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  let v₀ : Face (orderComplex (ProperPartition V)).toPreAbstractSimplicialComplex :=
    ⟨{splitVertex hV v}, mem_orderComplex_iff.2 ⟨Finset.singleton_nonempty _, by
      rw [Finset.coe_singleton]
      exact Set.subsingleton_singleton.isChain⟩⟩
  have hv₀ : v₀ ∈ (partitionChainMatching v).critical :=
    (mem_critical_partitionChainMatching hV).2 (.inl rfl)
  let e := criticalChainEquiv hV v (v₀ := v₀) rfl
  have hfin : Finite {σ // σ ∈ (partitionChainMatching v).critical ∧ σ ≠ v₀} := .of_equiv _ e
  obtain ⟨f⟩ := (isAcyclic_partitionChainMatching v).nonempty_homotopyEquiv_sphereWedge_poly
    (toFinite _) hv₀ (Finset.card_singleton _) m fun σ hσ hne => by
      obtain ⟨w, hw⟩ := e.surjective ⟨σ, hσ, hne⟩
      have : flagChain w.1 = σ.1 := congrArg (fun σ => σ.1.1) hw
      rw [← this, card_flagChain]
  obtain ⟨g⟩ := nonempty_homeomorph_sphereBouquet
    {σ // σ ∈ (partitionChainMatching v).critical ∧ σ ≠ v₀} m
  rw [← Nat.card_congr e, natCard_pointedWords hV] at g
  exact ⟨(Nerve.realizationHomeomorph _).toHomotopyEquiv.trans (f.trans g.toHomotopyEquiv)⟩

/-- **The order complex of the partition lattice.** For a set `V` with `n ≥ 3` points, the order
complex of the poset of the partitions of `V` different from `⊥` and `⊤` is homotopy equivalent to a
wedge of `(n - 1)!` spheres of dimension `n - 3`. For `n = 3` these are three points. -/
theorem nonempty_homotopyEquiv_sphereBouquet_properPartition {V : Type} [Finite V]
    (hV : 3 ≤ Nat.card V) :
    Nonempty ((orderComplex (ProperPartition V)).Realization ≃ₕ
      TopCat.sphereBouquet (Nat.card V - 1)! (Nat.card V - 3)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hV
  rw [hm]
  exact nonempty_homotopyEquiv_sphereBouquet_properPartition_aux hm

/-- For a set with at most two points there are no partitions different from `⊥` and `⊤`, and the
realization of the order complex is empty. -/
theorem isEmpty_realization_properPartition {V : Type*} [Finite V] (hV : Nat.card V ≤ 2) :
    IsEmpty (orderComplex (ProperPartition V)).Realization :=
  have := isEmpty_properPartition_iff.2 hV
  ⟨fun x => by
    have h := AbstractSimplicialComplex.Realization.sum_eq_one _ x
    rw [Subsingleton.elim x.1 0] at h
    simp at h⟩

end HomotopyType

end TopComb
