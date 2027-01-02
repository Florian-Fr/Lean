module

public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith

/-!
# Rooted trees as orders, and the parts given by a set of edges

A finite rooted tree is described by its ancestor order: `x ≤ y` if `y` lies on the path from `x`
to the root. The elements above an element form a chain (`IsTreeOrder`). Every vertex `f` other
than the root stands for the edge from `f` to its parent; this edge lies on the path from `x` to
the root if `x ≤ f` and `f` is not the root.

Deleting the edges of a set `F` divides the tree into parts. The part of `x` is determined by its
top `partTop F t x`: the least element of `F` above `x`, or the root `t` if there is none.

* `IsSubtree s U`: the set `U` is a subtree with the top `s`.
* `IsTreeOrder.isSubtree_part`: the parts given by a set of edges are subtrees.
* `IsTreeOrder.sum_le_sum_part`: if a function has nonpositive sums on the branches `{x ≤ f}`
  below a part, then its sum on the part is at least its sum on the part together with all
  branches.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace TopComb.TreePartitions

variable {V : Type*} [PartialOrder V] {F : Finset V} {r s t x y z f : V}

/-- **The ancestor order of a rooted tree**: the elements above every element form a chain. -/
def IsTreeOrder (V : Type*) [PartialOrder V] : Prop :=
  ∀ ⦃x y z : V⦄, x ≤ y → x ≤ z → y ≤ z ∨ z ≤ y

/-- A subset of a tree order is a tree order. -/
theorem IsTreeOrder.subtype (hV : IsTreeOrder V) (p : V → Prop) : IsTreeOrder (Subtype p) :=
  fun _ _ _ h h' => hV (Subtype.coe_le_coe.2 h) (Subtype.coe_le_coe.2 h')

/-- **A subtree with the top `s`**: a set that contains `s`, whose elements are below `s`, and that
contains all elements between its elements and `s`. -/
structure IsSubtree (s : V) (U : Finset V) : Prop where
  /-- The top is an element. -/
  top_mem : s ∈ U
  /-- All elements are below the top. -/
  le_top : ∀ x ∈ U, x ≤ s
  /-- The elements between an element and the top belong to the set. -/
  mem_of_le : ∀ x ∈ U, ∀ y, x ≤ y → y ≤ s → y ∈ U

theorem isSubtree_singleton (x : V) : IsSubtree x {x} where
  top_mem := mem_singleton_self x
  le_top _ hy := (mem_singleton.1 hy).le
  mem_of_le _ hy _ h h' := mem_singleton.2 (h'.antisymm ((mem_singleton.1 hy).symm.le.trans h))

theorem IsSubtree.top_unique {U : Finset V} (h : IsSubtree s U) (h' : IsSubtree t U) : s = t :=
  (h'.le_top s h.top_mem).antisymm (h.le_top t h'.top_mem)

/-- A nonempty finite set of elements above `x` has a least element. -/
theorem IsTreeOrder.exists_least (hV : IsTreeOrder V) (h : ∃ f ∈ F, x ≤ f) :
    ∃ f ∈ F, x ≤ f ∧ ∀ g ∈ F, x ≤ g → f ≤ g := by
  obtain ⟨f, hf, hmin⟩ := (F.filter (x ≤ ·)).exists_minimal
    (by obtain ⟨f, hf, h⟩ := h; exact ⟨f, mem_filter.2 ⟨hf, h⟩⟩)
  rw [mem_filter] at hf
  refine ⟨f, hf.1, hf.2, fun g hg hxg => ?_⟩
  exact (hV hf.2 hxg).elim id fun h => hmin (mem_filter.2 ⟨hg, hxg⟩) h

/-- **The top of the part of `x`** for a set `F` of edges: the least element of `F` above `x`, and
the root `t` if there is none. -/
def partTop (F : Finset V) (t x : V) : V :=
  if h : ∃ f ∈ F, x ≤ f ∧ ∀ g ∈ F, x ≤ g → f ≤ g then h.choose else t

theorem partTop_eq_of_least (hf : f ∈ F) (hxf : x ≤ f) (h : ∀ g ∈ F, x ≤ g → f ≤ g) :
    partTop F t x = f := by
  have hex : ∃ f ∈ F, x ≤ f ∧ ∀ g ∈ F, x ≤ g → f ≤ g := ⟨f, hf, hxf, h⟩
  rw [partTop, dite_eq_left hex]
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec
  exact (h3 f hf hxf).antisymm (h _ h1 h2)

theorem partTop_eq_root (h : ∀ f ∈ F, ¬ x ≤ f) : partTop F t x = t :=
  dite_eq_right fun ⟨f, hf, hxf, _⟩ => h f hf hxf

/-- The two cases for the top of a part. -/
theorem IsTreeOrder.partTop_cases (hV : IsTreeOrder V) (F : Finset V) (t x : V) :
    (partTop F t x ∈ F ∧ x ≤ partTop F t x ∧ ∀ g ∈ F, x ≤ g → partTop F t x ≤ g) ∨
      ((∀ f ∈ F, ¬ x ≤ f) ∧ partTop F t x = t) := by
  by_cases h : ∃ f ∈ F, x ≤ f
  · obtain ⟨f, hf, hxf, hmin⟩ := hV.exists_least h
    rw [partTop_eq_of_least hf hxf hmin]
    exact .inl ⟨hf, hxf, hmin⟩
  · push Not at h
    exact .inr ⟨h, partTop_eq_root h⟩

theorem IsTreeOrder.partTop_mem_insert (hV : IsTreeOrder V) : partTop F t x ∈ insert t F := by
  rcases hV.partTop_cases F t x with h | h
  · exact mem_insert_of_mem h.1
  · rw [h.2]
    exact mem_insert_self _ _

theorem IsTreeOrder.le_partTop (hV : IsTreeOrder V) (hx : x ≤ t) : x ≤ partTop F t x := by
  rcases hV.partTop_cases F t x with h | h
  exacts [h.2.1, h.2.symm ▸ hx]

/-- For the edges `f` of `F`, the elements `x` and `partTop F t x` are on the same side of `f`. -/
theorem IsTreeOrder.partTop_le_iff (hV : IsTreeOrder V) (hx : x ≤ t) (hf : f ∈ F) :
    partTop F t x ≤ f ↔ x ≤ f := by
  refine ⟨(hV.le_partTop hx).trans, fun h => ?_⟩
  rcases hV.partTop_cases F t x with h' | h'
  exacts [h'.2.2 f hf h, absurd h (h'.1 f hf)]

theorem IsTreeOrder.partTop_self (hV : IsTreeOrder V) (hF : ∀ f ∈ F, f ≤ t) (hs : s ∈ insert t F) :
    partTop F t s = s := by
  rcases mem_insert.1 hs with rfl | hs
  · rcases hV.partTop_cases F s s with h | h
    exacts [(hF _ h.1).antisymm h.2.1, h.2]
  · exact partTop_eq_of_least hs le_rfl fun g _ h => h

/-- Two elements on the same side of every edge of `F` belong to the same part. -/
theorem IsTreeOrder.partTop_congr (hV : IsTreeOrder V) (h : ∀ f ∈ F, x ≤ f ↔ y ≤ f) :
    partTop F t x = partTop F t y := by
  rcases hV.partTop_cases F t y with h' | h'
  · exact partTop_eq_of_least h'.1 ((h _ h'.1).2 h'.2.1)
      fun g hg hxg => h'.2.2 g hg ((h g hg).1 hxg)
  · rw [h'.2]
    exact partTop_eq_root fun f hf hxf => h'.1 f hf ((h f hf).1 hxf)

/-- The elements between an element and the top of its part belong to this part. -/
theorem IsTreeOrder.partTop_eq_of_between (hV : IsTreeOrder V) (hx : x ≤ t) (hxy : x ≤ y)
    (hy : y ≤ partTop F t x) : partTop F t y = partTop F t x :=
  hV.partTop_congr fun _ hf =>
    ⟨hxy.trans, fun h => hy.trans ((hV.partTop_le_iff hx hf).2 h)⟩

/-- **The parts given by a set of edges are subtrees.** -/
theorem IsTreeOrder.isSubtree_part (hV : IsTreeOrder V) {U : Finset V} (hU : IsSubtree t U)
    (hF : F ⊆ U) (hs : s ∈ insert t F) : IsSubtree s (U.filter fun x => partTop F t x = s) := by
  have hFt : ∀ f ∈ F, f ≤ t := fun f hf => hU.le_top f (hF hf)
  refine ⟨mem_filter.2 ⟨?_, hV.partTop_self hFt hs⟩, fun x hx => ?_, fun x hx y hxy hy => ?_⟩
  · rcases mem_insert.1 hs with rfl | hs
    exacts [hU.top_mem, hF hs]
  · rw [mem_filter] at hx
    exact hx.2 ▸ hV.le_partTop (hU.le_top x hx.1)
  · rw [mem_filter] at hx ⊢
    have hst : s ≤ t := by
      rcases mem_insert.1 hs with rfl | hs
      exacts [le_rfl, hFt s hs]
    refine ⟨hU.mem_of_le x hx.1 y hxy (hy.trans hst), ?_⟩
    rw [hV.partTop_eq_of_between (hU.le_top x hx.1) hxy (hx.2.symm ▸ hy), hx.2]

/-- **The edges below a part**: the elements `f` of `F` below `s` such that `s` is the next element
of `F ∪ {t}` above `f`. -/
def branches (F : Finset V) (s : V) : Finset V :=
  F.filter fun f => f < s ∧ ∀ g ∈ F, f < g → s ≤ g

theorem mem_branches : f ∈ branches F s ↔ f ∈ F ∧ f < s ∧ ∀ g ∈ F, f < g → s ≤ g := by
  rw [branches, mem_filter]

/-- An element below the top `s` of a part that does not belong to the part lies below exactly one
of the edges below the part. -/
theorem IsTreeOrder.exists_branch (hV : IsTreeOrder V) (hFt : ∀ f ∈ F, f ≤ t)
    (hs : s ∈ insert t F) (hxs : x ≤ s) (hx : partTop F t x ≠ s) :
    ∃ f ∈ branches F s, x ≤ f := by
  -- the greatest element of `F` above `x` and strictly below `s`
  have hne : (F.filter fun f => x ≤ f ∧ f < s).Nonempty := by
    rcases hV.partTop_cases F t x with h | h
    · refine ⟨_, mem_filter.2 ⟨h.1, h.2.1, lt_of_le_of_ne ?_ hx⟩⟩
      rcases mem_insert.1 hs with rfl | hs
      exacts [hFt _ h.1, h.2.2 s hs hxs]
    · rcases mem_insert.1 hs with rfl | hs
      exacts [absurd h.2 hx, absurd hxs (h.1 s hs)]
  obtain ⟨f, hf, hmax⟩ := Finset.exists_maximal hne
  rw [mem_filter] at hf
  refine ⟨f, mem_branches.2 ⟨hf.1, hf.2.2, fun g hg hfg => ?_⟩, hf.2.1⟩
  rcases hV (hf.2.1.trans hfg.le) hxs with h | h
  · rcases h.eq_or_lt with h | h
    · exact h.ge
    · exact absurd (hmax (mem_filter.2 ⟨hg, hf.2.1.trans hfg.le, h⟩) hfg.le) hfg.not_ge
  · exact h

/-- **Sums on parts.** If the sums of `μ` on the branches below the part with the top `s` are
nonpositive, then the sum of `μ` on the elements below `s` is at most its sum on the part. -/
theorem IsTreeOrder.sum_le_sum_part {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] (hV : IsTreeOrder V) {U : Finset V} (hU : IsSubtree t U) (hF : F ⊆ U)
    (hs : s ∈ insert t F) (μ : V → M)
    (hμ : ∀ f ∈ branches F s, ∑ x ∈ U with x ≤ f, μ x ≤ 0) :
    ∑ x ∈ U with x ≤ s, μ x ≤ ∑ x ∈ U with partTop F t x = s, μ x := by
  have hFt : ∀ f ∈ F, f ≤ t := fun f hf => hU.le_top f (hF hf)
  have h1 : U.filter (· ≤ s) = (U.filter fun x => partTop F t x = s) ∪
      (branches F s).biUnion fun f => U.filter (· ≤ f) := by
    ext x
    simp only [mem_filter, mem_union, mem_biUnion]
    constructor
    · rintro ⟨hx, hxs⟩
      by_cases h : partTop F t x = s
      · exact .inl ⟨hx, h⟩
      · obtain ⟨f, hf, hxf⟩ := hV.exists_branch hFt hs hxs h
        exact .inr ⟨f, hf, hx, hxf⟩
    · rintro (⟨hx, h⟩ | ⟨f, hf, hx, hxf⟩)
      · exact ⟨hx, h ▸ hV.le_partTop (hU.le_top x hx)⟩
      · exact ⟨hx, hxf.trans (mem_branches.1 hf).2.1.le⟩
  have h2 : Disjoint (U.filter fun x => partTop F t x = s)
      ((branches F s).biUnion fun f => U.filter (· ≤ f)) := by
    rw [disjoint_left]
    intro x hx hx'
    rw [mem_filter] at hx
    obtain ⟨f, hf, hxf⟩ := mem_biUnion.1 hx'
    rw [mem_filter] at hxf
    obtain ⟨hf, hfs, -⟩ := mem_branches.1 hf
    exact hfs.not_ge (hx.2 ▸ (hV.partTop_le_iff (hU.le_top x hx.1) hf).2 hxf.2)
  have h3 : ((branches F s : Finset V) : Set V).PairwiseDisjoint fun f => U.filter (· ≤ f) := by
    intro f hf g hg hfg
    rw [Function.onFun, disjoint_left]
    intro x hx hx'
    rw [mem_filter] at hx hx'
    obtain ⟨hf1, hf2, hf3⟩ := mem_branches.1 hf
    obtain ⟨hg1, hg2, hg3⟩ := mem_branches.1 hg
    rcases hV hx.2 hx'.2 with h | h
    · exact hg2.not_ge (hf3 g hg1 (lt_of_le_of_ne h hfg))
    · exact hf2.not_ge (hg3 f hf1 (lt_of_le_of_ne h hfg.symm))
  rw [h1, sum_union h2, sum_biUnion h3]
  exact add_le_of_le_of_nonpos le_rfl (sum_nonpos hμ)

end TopComb.TreePartitions
