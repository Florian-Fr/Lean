module

public import TopComb.TreePartitions.RootedOrder
public import TopComb.Combinatorics.LabeledTrees
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# The order of a rooted tree, connected sets and connected partitions

Let `T` be a finite tree with a root `r`. The order `treeOrder hT r` on its vertices is given by
`x ≤ y` if `y` is an ancestor of `x`, that is, if `y` lies on the path from `x` to `r`.

* `isTreeOrder_treeOrder`: the vertices above a vertex form a chain.
* `connected_induce_iff`: a set of vertices induces a connected subgraph if and only if it is a
  subtree (`IsSubtree`) for some top.
* `lowerEnds`: the edges of a set `E` correspond to their endpoints that are farther from the root.
* `exists_partTop_of_connected_parts`: a partition into `q` connected sets is the partition given
  by a set of `q - 1` edges (`partTop`).
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.TreePartitions

variable {V : Type*} {T : SimpleGraph V}

/-- **The order of a rooted tree**: `x ≤ y` if `y` is an ancestor of `x`. -/
@[instance_reducible]
def treeOrder (hT : T.IsTree) (r : V) : PartialOrder V where
  le x y := IsAncestor T r y x
  le_refl x := .refl x
  le_trans _ _ _ h h' := h'.trans h
  le_antisymm _ _ h h' := h'.antisymm hT.connected h

section Order

variable (hT : T.IsTree) (r : V)

theorem isTreeOrder_treeOrder : letI := treeOrder hT r; IsTreeOrder V :=
  fun _ _ _ h h' => (IsAncestor.total hT h h').symm

theorem le_root_treeOrder (x : V) : letI := treeOrder hT r; x ≤ r := IsAncestor.root x

/-- Every vertex other than the root has a neighbour, its parent, that is the least vertex above
it. -/
theorem exists_parent_treeOrder {x : V} (hx : x ≠ r) : letI := treeOrder hT r
    ∃ y, T.Adj x y ∧ x < y ∧ ∀ u, x < u → y ≤ u := by
  let _ := treeOrder hT r
  obtain ⟨y, hyx, h, hn⟩ := IsAncestor.exists_parent hT hx
  refine ⟨y, hyx.symm, lt_of_le_of_ne ((h y).2 (.inr (.refl y))) hyx.ne', fun u hu => ?_⟩
  exact ((h u).1 hu.le).resolve_left hu.ne'

/-- One of two adjacent vertices is above the other one. -/
theorem lt_or_lt_of_adj {x y : V} (h : T.Adj x y) : letI := treeOrder hT r; x < y ∨ y < x := by
  let _ := treeOrder hT r
  rcases IsAncestor.or_of_adj (r := r) hT h with h' | h'
  · exact .inr (lt_of_le_of_ne h' h.ne')
  · exact .inl (lt_of_le_of_ne h' h.ne)

/-- The neighbour `y` above `x` is the parent of `x`. -/
theorem le_of_adj_of_lt {x y u : V} (h : T.Adj x y) : letI := treeOrder hT r
    x < y → x < u → y ≤ u := by
  let _ := treeOrder hT r
  intro hxy hxu
  have hxr : x ≠ r := fun h' => (h' ▸ hxy).not_ge (le_root_treeOrder hT r y)
  obtain ⟨p, hp, hxp, hmin⟩ := exists_parent_treeOrder hT r hxr
  have : y = p := IsAncestor.eq_of_adj (r := r) hT h.symm hp.symm hxy.le hxp.le
  exact this ▸ hmin u hxu

/-- Subtrees induce connected subgraphs. -/
theorem IsSubtree.connected_induce {s : V} {U : Finset V} :
    letI := treeOrder hT r; IsSubtree s U → (T.induce (U : Set V)).Connected := by
  let _ := treeOrder hT r
  intro hU
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨s, hU.top_mem⟩, fun ⟨x, hx⟩ => ?_⟩
  revert hx
  refine IsAncestor.induction (r := r) hT (P := fun x => ∀ hx : x ∈ (U : Set V),
    (T.induce (U : Set V)).Reachable ⟨s, hU.top_mem⟩ ⟨x, hx⟩) (fun hx => ?_)
    (fun x y hyx h hn ih hx => ?_) x
  · have : r = s := (hU.le_top r hx).antisymm (le_root_treeOrder hT r s)
    subst this
    exact .rfl
  · rcases (h s).1 (hU.le_top x hx) with rfl | h'
    · exact .rfl
    · have hy : y ∈ U := hU.mem_of_le x hx y ((h y).2 (.inr (.refl y))) h'
      exact (ih hy).trans (Adj.reachable (by simpa using hyx))

/-- A finite set that induces a connected subgraph is a subtree. -/
theorem exists_isSubtree {U : Finset V} (h : (T.induce (U : Set V)).Connected) :
    letI := treeOrder hT r; ∃ s, IsSubtree s U := by
  let _ := treeOrder hT r
  obtain ⟨⟨u, hu⟩⟩ := h.nonempty
  obtain ⟨s, hs, hmax⟩ := U.exists_maximal ⟨u, hu⟩
  have key : ∀ z : (U : Set V), z.1 ≤ s ∧ ∀ y, z.1 ≤ y → y ≤ s → y ∈ U := by
    intro z
    have hz := (reachable_iff_reflTransGen _ _).1 (h.preconnected ⟨s, hs⟩ z)
    induction hz with
    | refl => exact ⟨le_rfl, fun y hy hy' => hy'.antisymm hy ▸ hs⟩
    | @tail z w _ hzw ih =>
      have hadj : T.Adj z.1 w.1 := by simpa using hzw
      rcases lt_or_lt_of_adj hT r hadj with h1 | h1
      · have hzs : z.1 ≠ s := fun h' => (h' ▸ h1).not_ge (hmax w.2 (h' ▸ h1).le)
        exact ⟨le_of_adj_of_lt hT r hadj h1 (lt_of_le_of_ne ih.1 hzs),
          fun y hy hy' => ih.2 y (h1.le.trans hy) hy'⟩
      · refine ⟨h1.le.trans ih.1, fun y hy hy' => ?_⟩
        rcases hy.eq_or_lt with h2 | h2
        · exact h2 ▸ w.2
        · exact ih.2 y (le_of_adj_of_lt hT r hadj.symm h1 h2) hy'
  exact ⟨s, hs, fun x hx => (key ⟨x, hx⟩).1, fun x hx => (key ⟨x, hx⟩).2⟩

/-- **Connected sets of vertices of a tree are its subtrees.** -/
theorem connected_induce_iff {U : Finset V} : letI := treeOrder hT r
    (T.induce (U : Set V)).Connected ↔ ∃ s, IsSubtree s U := by
  let _ := treeOrder hT r
  exact ⟨exists_isSubtree hT r, fun ⟨_, hs⟩ => hs.connected_induce hT r⟩

end Order

/-! ### Edges and their lower ends -/

section LowerEnds

variable [Fintype V] (hT : T.IsTree) (r : V)

/-- The endpoints farther from the root of the edges of `T` that belong to `E`. -/
def lowerEnds (E : Finset (Sym2 V)) : Finset V :=
  letI := treeOrder hT r
  univ.filter fun x => ∃ y, T.Adj x y ∧ x < y ∧ s(x, y) ∈ E

theorem mem_lowerEnds {E : Finset (Sym2 V)} {x : V} : letI := treeOrder hT r
    x ∈ lowerEnds hT r E ↔ ∃ y, T.Adj x y ∧ x < y ∧ s(x, y) ∈ E := by
  simp [lowerEnds]

theorem card_lowerEnds_le (E : Finset (Sym2 V)) : #(lowerEnds hT r E) ≤ #E := by
  let _ := treeOrder hT r
  have h : ∀ x ∈ lowerEnds hT r E, ∃ y, T.Adj x y ∧ x < y ∧ s(x, y) ∈ E := fun x hx =>
    (mem_lowerEnds hT r).1 hx
  choose! p hp hlt hE using h
  refine card_le_card_of_injOn (fun x => s(x, p x)) hE fun x hx y hy hxy => ?_
  rcases Sym2.eq_iff.1 hxy with h | ⟨h1, h2⟩
  · exact h.1
  · exact absurd ((h2 ▸ hlt x hx).trans (h1 ▸ hlt y hy)) (lt_irrefl _)

/-- A subtree in which only the top may be the lower end of an edge of `E` contains no edge
of `E`. -/
theorem notMem_of_isSubtree {E : Finset (Sym2 V)} {s : V} {U : Finset V} :
    letI := treeOrder hT r
    IsSubtree s U → (∀ x ∈ U, x ∈ lowerEnds hT r E → x = s) →
      ∀ u ∈ U, ∀ v ∈ U, T.Adj u v → s(u, v) ∉ E := by
  let _ := treeOrder hT r
  intro hU h
  have key : ∀ u ∈ U, ∀ v ∈ U, T.Adj u v → u < v → s(u, v) ∉ E := fun u hu v hv huv hlt hE =>
    ((h u hu ((mem_lowerEnds hT r).2 ⟨v, huv, hlt, hE⟩)) ▸ hlt).not_ge (hU.le_top v hv)
  intro u hu v hv huv
  rcases lt_or_lt_of_adj hT r huv with h' | h'
  · exact key u hu v hv huv h'
  · rw [Sym2.eq_swap]
    exact key v hv u hu huv.symm h'

end LowerEnds

/-! ### Connected partitions -/

section Partitions

variable [Fintype V] (hT : T.IsTree) (r : V)

/-- **A partition of a tree into connected sets is given by a set of edges.** If there are `q` sets,
then `q - 1` edges join different sets; they are represented by their lower ends. -/
theorem exists_partTop_of_connected_parts (P : Finpartition (univ : Finset V))
    (hP : ∀ S ∈ P.parts, (T.induce (S : Set V)).Connected) : letI := treeOrder hT r
    ∃ F : Finset V, r ∉ F ∧ #F + 1 = #P.parts ∧
      ∀ S ∈ P.parts, ∃ s ∈ insert r F, IsSubtree s S ∧ ∀ x, x ∈ S ↔ partTop F r x = s := by
  let _ := treeOrder hT r
  have hr := le_root_treeOrder hT r
  have : Nonempty V := ⟨r⟩
  choose! top htop using fun S hS => exists_isSubtree hT r (hP S hS)
  have hinj : Set.InjOn top P.parts := fun S hS Q hQ h => by
    by_contra hne
    exact (disjoint_left.1 (P.disjoint hS hQ hne)) (htop S hS).top_mem (h ▸ (htop Q hQ).top_mem)
  obtain ⟨R, hR, hrR⟩ := P.exists_mem (mem_univ r)
  have hRtop : top R = r := (hr _).antisymm ((htop R hR).le_top r hrR)
  have hrmem : r ∈ P.parts.image top := mem_image.2 ⟨R, hR, hRtop⟩
  have htop_eq : ∀ S ∈ P.parts, ∀ x ∈ S,
      partTop ((P.parts.image top).erase r) r x = top S := fun S hS x hx => by
    have hleast : ∀ g ∈ (P.parts.image top).erase r, x ≤ g → top S ≤ g := fun g hg hxg => by
      obtain ⟨-, hg⟩ := mem_erase.1 hg
      obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hg
      rcases isTreeOrder_treeOrder hT r ((htop S hS).le_top x hx) hxg with h | h
      · exact h
      · have h1 : top Q ∈ S := (htop S hS).mem_of_le x hx _ hxg h
        have h2 : S = Q := by
          by_contra hne
          exact disjoint_left.1 (P.disjoint hS hQ hne) h1 (htop Q hQ).top_mem
        rw [h2]
    by_cases hSr : top S = r
    · rw [hSr]
      refine partTop_eq_root fun g hg hxg => (mem_erase.1 hg).1 ?_
      exact (hr g).antisymm (hSr ▸ hleast g hg hxg)
    · exact partTop_eq_of_least (mem_erase.2 ⟨hSr, mem_image_of_mem top hS⟩)
        ((htop S hS).le_top x hx) hleast
  refine ⟨(P.parts.image top).erase r, notMem_erase r _, ?_, fun S hS => ⟨top S, ?_, htop S hS,
    fun x => ⟨htop_eq S hS x, fun h => ?_⟩⟩⟩
  · rw [card_erase_add_one hrmem, card_image_of_injOn hinj]
  · rw [insert_erase hrmem]
    exact mem_image_of_mem top hS
  · obtain ⟨Q, hQ, hxQ⟩ := P.exists_mem (mem_univ x)
    rw [htop_eq Q hQ x hxQ] at h
    exact hinj hQ hS h ▸ hxQ

end Partitions

end TopComb.TreePartitions
