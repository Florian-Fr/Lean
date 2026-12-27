module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Card

/-!
# Sets of vertices that are critical for colorings

Let `G` be a graph and `k` a number. A finite set `C` of vertices is `k`-critical if the subgraph
induced on `C` has no proper coloring with `k` colors, but every proper subset of `C` has one. Every
vertex of a `k`-critical set `C` has at least `k` neighbours in `C`. So if all degrees are at most
`k`, then no edge of `G` leaves `C`, and different `k`-critical sets are disjoint. By Brooks'
theorem the critical sets are then the components that are complete graphs with `k + 1` vertices,
and for `k = 2` also the odd cycles; this is not used here.

* `TopComb.BoundedIndependence.IsColorableOn G k C`: the subgraph induced on `C` is `k`-colorable;
* `TopComb.BoundedIndependence.IsCriticalSet G k C`: the set `C` is `k`-critical;
* `TopComb.BoundedIndependence.IsCriticalSet.mem_of_adj`: no edge leaves a critical set;
* `TopComb.BoundedIndependence.IsCriticalSet.eq_of_mem`: different critical sets are disjoint.
-/

@[expose] public section

open Finset

namespace TopComb.BoundedIndependence

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

variable (G k) in
/-- The vertices in `C` have a proper coloring with `k` colors. -/
def IsColorableOn (C : Finset V) : Prop :=
  ∃ c : V → ℕ, (∀ x ∈ C, c x < k) ∧ ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → c x ≠ c y

theorem isColorableOn_iff_colorable_induce {C : Finset V} :
    IsColorableOn G k C ↔ (G.induce (C : Set V)).Colorable k := by
  classical
  constructor
  · rintro ⟨c, hc, hc'⟩
    refine ⟨SimpleGraph.Coloring.mk (fun x => ⟨c x, hc x x.2⟩) fun {x y} hxy h => ?_⟩
    exact hc' x x.2 y y.2 hxy (congrArg Fin.val h)
  · rintro ⟨c⟩
    refine ⟨fun x => if hx : x ∈ (C : Set V) then c ⟨x, hx⟩ else 0, fun x hx => ?_,
      fun x hx y hy hxy => ?_⟩
    · simp only [mem_coe.2 hx, dite_true]
      exact (c _).2
    · simp only [mem_coe.2 hx, mem_coe.2 hy, dite_true]
      exact fun h => c.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hxy (Fin.ext h)

theorem isColorableOn_of_colorable (h : G.Colorable k) (C : Finset V) : IsColorableOn G k C := by
  obtain ⟨c⟩ := h
  exact ⟨fun x => c x, fun x _ => (c x).2, fun x _ y _ hxy h => c.valid hxy (Fin.ext h)⟩

theorem IsColorableOn.mono {C C' : Finset V} (h : IsColorableOn G k C) (hC : C' ⊆ C) :
    IsColorableOn G k C' := by
  obtain ⟨c, hc, hc'⟩ := h
  exact ⟨c, fun x hx => hc x (hC hx), fun x hx y hy => hc' x (hC hx) y (hC hy)⟩

variable (G k) in
/-- A finite set `C` of vertices is **`k`-critical** if the subgraph induced on `C` is not
`k`-colorable, but the subgraphs induced on the proper subsets of `C` are. -/
def IsCriticalSet (C : Finset V) : Prop :=
  ¬ IsColorableOn G k C ∧ ∀ C' ⊂ C, IsColorableOn G k C'

/-- Every set that is not `k`-colorable contains a `k`-critical set. -/
theorem exists_isCriticalSet_subset {W : Finset V} (hW : ¬ IsColorableOn G k W) :
    ∃ C ⊆ W, IsCriticalSet G k C := by
  induction W using Finset.strongInduction with
  | H W ih =>
  by_cases h : ∀ C ⊂ W, IsColorableOn G k C
  · exact ⟨W, Subset.rfl, hW, h⟩
  · push Not at h
    obtain ⟨C, hCW, hC⟩ := h
    obtain ⟨D, hD, hD'⟩ := ih C hCW hC
    exact ⟨D, hD.trans hCW.subset, hD'⟩

theorem IsCriticalSet.nonempty {C : Finset V} (hC : IsCriticalSet G k C) : C.Nonempty := by
  rw [nonempty_iff_ne_empty]
  rintro rfl
  exact hC.1 ⟨fun _ => 0, by simp, by simp⟩

/-- Every vertex of a `k`-critical set `C` has at least `k` neighbours in `C`. -/
theorem IsCriticalSet.le_card_filter_adj [DecidableRel G.Adj] {C : Finset V}
    (hC : IsCriticalSet G k C) {v : V} (hv : v ∈ C) : k ≤ #{x ∈ C | G.Adj v x} := by
  classical
  by_contra! hlt
  obtain ⟨c, hc, hc'⟩ := hC.2 _ (erase_ssubset hv)
  obtain ⟨j, hj, hj'⟩ : ∃ j ∈ range k, j ∉ image c {x ∈ C | G.Adj v x} :=
    exists_mem_notMem_of_card_lt_card (by
      rw [card_range]
      exact card_image_le.trans_lt hlt)
  refine hC.1 ⟨Function.update c v j, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · by_cases hxv : x = v
    · subst hxv
      rw [Function.update_self]
      exact mem_range.1 hj
    · rw [Function.update_of_ne hxv]
      exact hc x (mem_erase.2 ⟨hxv, hx⟩)
  · by_cases hxv : x = v
    · subst hxv
      rw [Function.update_self, Function.update_of_ne hxy.ne']
      exact fun h => hj' (h ▸ mem_image_of_mem c (mem_filter.2 ⟨hy, hxy⟩))
    · by_cases hyv : y = v
      · subst hyv
        rw [Function.update_self, Function.update_of_ne hxv]
        exact fun h => hj' (h ▸ mem_image_of_mem c (mem_filter.2 ⟨hx, hxy.symm⟩))
      · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
        exact hc' x (mem_erase.2 ⟨hxv, hx⟩) y (mem_erase.2 ⟨hyv, hy⟩) hxy

section Degree

variable [Fintype V] [DecidableRel G.Adj]

theorem IsCriticalSet.le_degree {C : Finset V} (hC : IsCriticalSet G k C) {v : V} (hv : v ∈ C) :
    k ≤ G.degree v := by
  refine (hC.le_card_filter_adj hv).trans (card_le_card fun x hx => ?_)
  exact (G.mem_neighborFinset v x).2 (mem_filter.1 hx).2

/-- In a graph with all degrees at most `k` no edge leaves a `k`-critical set. -/
theorem IsCriticalSet.mem_of_adj (hdeg : ∀ v, G.degree v ≤ k) {C : Finset V}
    (hC : IsCriticalSet G k C) {v w : V} (hv : v ∈ C) (hvw : G.Adj v w) : w ∈ C := by
  have h1 : {x ∈ C | G.Adj v x} = G.neighborFinset v :=
    eq_of_subset_of_card_le (fun x hx => (G.mem_neighborFinset v x).2 (mem_filter.1 hx).2)
      ((hdeg v).trans (hC.le_card_filter_adj hv))
  have h2 : w ∈ {x ∈ C | G.Adj v x} := h1 ▸ (G.mem_neighborFinset v w).2 hvw
  exact (mem_filter.1 h2).1

theorem IsCriticalSet.mem_of_reachable (hdeg : ∀ v, G.degree v ≤ k) {C : Finset V}
    (hC : IsCriticalSet G k C) {v w : V} (hv : v ∈ C) (hvw : G.Reachable v w) : w ∈ C := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hvw
  induction hvw with
  | refl => exact hv
  | tail _ h ih => exact hC.mem_of_adj hdeg ih h

/-- In a graph with all degrees at most `k` two `k`-critical sets with a common element are equal.
-/
theorem IsCriticalSet.eq_of_mem (hdeg : ∀ v, G.degree v ≤ k) {C C' : Finset V}
    (hC : IsCriticalSet G k C) (hC' : IsCriticalSet G k C') {x : V} (hx : x ∈ C) (hx' : x ∈ C') :
    C = C' := by
  classical
  suffices key : ∀ {C C' : Finset V}, IsCriticalSet G k C → IsCriticalSet G k C' → x ∈ C →
      x ∈ C' → C ⊆ C' from (key hC hC' hx hx').antisymm (key hC' hC hx' hx)
  intro C C' hC hC' hx hx' y hy
  by_contra hy'
  obtain ⟨c₁, h₁, h₁'⟩ := hC.2 (C ∩ C') ((ssubset_iff_of_subset inter_subset_left).2
    ⟨y, hy, fun h => hy' (mem_inter.1 h).2⟩)
  obtain ⟨c₂, h₂, h₂'⟩ := hC.2 (C \ C') ((ssubset_iff_of_subset sdiff_subset).2
    ⟨x, hx, fun h => (mem_sdiff.1 h).2 hx'⟩)
  refine hC.1 ⟨fun z => if z ∈ C' then c₁ z else c₂ z, fun z hz => ?_, fun z hz w hw hzw => ?_⟩
  · dsimp only
    split_ifs with h
    · exact h₁ z (mem_inter.2 ⟨hz, h⟩)
    · exact h₂ z (mem_sdiff.2 ⟨hz, h⟩)
  · by_cases h : z ∈ C'
    · have h' := hC'.mem_of_adj hdeg h hzw
      simp only [h, h', ite_true]
      exact h₁' z (mem_inter.2 ⟨hz, h⟩) w (mem_inter.2 ⟨hw, h'⟩) hzw
    · have h' : w ∉ C' := fun h' => h (hC'.mem_of_adj hdeg h' hzw.symm)
      simp only [h, h', ite_false]
      exact h₂' z (mem_sdiff.2 ⟨hz, h⟩) w (mem_sdiff.2 ⟨hw, h'⟩) hzw

end Degree

end TopComb.BoundedIndependence
