module

public import TopComb.Planar.Euler
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

@[expose] public section

/-!
# Edges and regions of a drawing in the plane

A finite multigraph is drawn in a plane without self-intersections (`TopComb.GraphDrawing`). An edge
**borders** a region if the closure of the region meets the interior of the edge
(`TopComb.GraphDrawing.Borders`).

* `TopComb.GraphDrawing.ncard_borders_le_two`: an edge borders at most two regions.
* `TopComb.GraphDrawing.mem_regions_of_borders`: a region is also a region of the smaller drawing
  formed by the vertices and the edges that border it.
* `TopComb.GraphDrawing.mul_ncard_regions_le`: **double counting**. Let `T ⊆ S` be sets of edges
  such that for every set `Y ⊆ S ∖ T` with fewer than `g` elements the graph with the edges `T ∪ Y`
  is a forest, in the form `|T ∪ Y| + c ≤ |V|` with `c` the number of components. If the drawing of
  the edges `S` has at least two regions, then `g f ≤ 2 |S ∖ T|` for the number `f` of regions. For
  `T = ∅` this is the usual inequality for a graph without cycles of length less than `g`.

No arc is moved and the Jordan curve theorem is not used: everything follows from Euler's formula
for all subgraphs and from elementary properties of components of open sets.
-/

noncomputable section

open Set Topology

namespace TopComb

universe u v w

variable {V : Type u} {E : Type v} {ends : E → Sym2 V}

namespace GraphDrawing

variable {X : Type w} [TopologicalSpace X] {D : GraphDrawing ends X} {S : Set E}

variable (D) in
/-- The edge `e` **borders** the set `F` (a region): the closure of `F` meets the interior of
the edge. -/
def Borders (e : E) (F : Set X) : Prop :=
  (D.interior e ∩ closure F).Nonempty

theorem locallyConnectedSpace_of_homeomorph {Y : Type*} [TopologicalSpace Y]
    [LocallyConnectedSpace Y] (h : X ≃ₜ Y) : LocallyConnectedSpace X :=
  h.isOpenEmbedding.locallyConnectedSpace

/-- The regions of a finite drawing in a locally connected Hausdorff space: nonempty connected open
sets in the complement of the drawing with frontier in the drawing. -/
theorem mem_regions_iff [T2Space X] [LocallyConnectedSpace X] [Finite V] (hS : S.Finite)
    {F : Set X} : F ∈ D.regions S ↔
      F.Nonempty ∧ Disjoint F (D.support S) ∧ IsPreconnected F ∧ IsOpen F ∧
        frontier F ⊆ D.support S := by
  rw [regions, mem_components_iff (D.isCompact_support hS).isClosed.isOpen_compl,
    subset_compl_iff_disjoint_right, disjoint_compl_right_iff_subset]

/-- **A region is bounded by the edges that border it**: it is also a region of the drawing formed
by all vertices and a set `S' ⊆ S` of edges that contains all the edges of `S` bordering the
region. -/
theorem mem_regions_of_borders [T2Space X] [LocallyConnectedSpace X] [Finite V] (hS : S.Finite)
    {S' : Set E} (hS' : S' ⊆ S) {F : Set X} (hF : F ∈ D.regions S)
    (h : ∀ e ∈ S, D.Borders e F → e ∈ S') : F ∈ D.regions S' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := (mem_regions_iff hS).1 hF
  refine (mem_regions_iff (hS.subset hS')).2 ⟨h₁, h₂.mono_right (D.support_mono hS'), h₃, h₄,
    fun x hx => ?_⟩
  have hx' := h₅ hx
  rw [support_eq] at hx' ⊢
  rcases hx' with hx' | hx'
  · exact Or.inl hx'
  · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx'
    exact Or.inr (mem_biUnion (h e he ⟨x, hxe, frontier_subset_closure hx⟩) hxe)

variable [Finite V]

/-- Adding an edge to a drawing increases the number of regions by at most one. -/
theorem ncard_regions_le_add_one (h : X ≃ₜ ℂ) (hS : S.Finite) {e : E} (he : e ∈ S) :
    (D.regions S).ncard ≤ (D.regions (S \ {e})).ncard + 1 := by
  have h₁ := (D.ncard_regions h hS).2
  have h₂ := (D.ncard_regions h (S := S \ {e}) (hS.subset sdiff_subset)).2
  have h₃ := ncard_sdiff_singleton_add_one he hS
  have h₄ := SimpleGraph.ConnectedComponent.card_le_card_of_le
    (edgeGraph_mono (ends := ends) (sdiff_subset : S \ {e} ⊆ S))
  lia

/-- **An edge borders at most two regions.** -/
theorem ncard_borders_le_two (h : X ≃ₜ ℂ) (hS : S.Finite) {e : E} (he : e ∈ S) :
    {F ∈ D.regions S | D.Borders e F}.ncard ≤ 2 := by
  have := h.symm.t2Space
  have := locallyConnectedSpace_of_homeomorph h
  have hS' : (S \ {e}).Finite := hS.subset sdiff_subset
  have hU : IsOpen (D.support (S \ {e}))ᶜ := (D.isCompact_support hS').isClosed.isOpen_compl
  have hsub : (D.support S)ᶜ ⊆ (D.support (S \ {e}))ᶜ :=
    compl_subset_compl.2 (D.support_mono sdiff_subset)
  have hS_eq : D.support S = D.support (S \ {e}) ∪ D.interior e := by
    rw [← support_insert, insert_sdiff_singleton, insert_eq_of_mem he]
  -- the region of the smaller drawing that contains the interior of the edge
  obtain ⟨W, hW, heW⟩ := exists_components_superset (interior_nonempty (D := D) e)
    (isPreconnected_interior e) (subset_compl_iff_disjoint_right.2
      (disjoint_interior_support (S := S \ {e}) fun h => h.2 rfl))
  have hW' : W ∈ D.regions (S \ {e}) := hW
  have hWo : IsOpen W := ((mem_components_iff hU).1 hW).2.2.2.1
  have hB : ∀ F ∈ D.regions S, D.Borders e F → F ⊆ W := by
    rintro F hF ⟨x, hx, hxF⟩
    obtain ⟨y, hy, hyF⟩ := mem_closure_iff.1 hxF W hWo (heW hx)
    exact subset_of_mem_components_of_nonempty hW (isPreconnected_of_mem_components hF)
      ((subset_of_mem_components hF).trans hsub) ⟨y, hy, hyF⟩
  -- the other regions of the smaller drawing are regions of the drawing
  have hA : D.regions (S \ {e}) \ {W} ⊆ D.regions S \ {F ∈ D.regions S | D.Borders e F} := by
    rintro F ⟨hF, hFW⟩
    have hd : Disjoint F W := by
      rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
      exact fun hne => hFW (eq_of_mem_components hF hW hne)
    refine ⟨mem_components_of_forall (nonempty_of_mem_components hF) ?_
      (isPreconnected_of_mem_components hF) fun C hC hCU hne =>
        subset_of_mem_components_of_nonempty hF hC (hCU.trans hsub) hne, fun hb => ?_⟩
    · rw [hS_eq, compl_union]
      exact subset_inter (subset_of_mem_components hF)
        (subset_compl_iff_disjoint_right.2 (hd.mono_right heW))
    · obtain ⟨x, hx⟩ := nonempty_of_mem_components hF
      exact disjoint_left.1 hd hx (hB F hb.1 hb.2 hx)
  have hfin := (D.ncard_regions h hS).1
  have h₁ := ncard_le_ncard hA (hfin.subset sdiff_subset)
  rw [ncard_sdiff_singleton_of_mem hW'] at h₁
  have h₂ := ncard_sdiff_add_ncard_of_subset
    (sep_subset (D.regions S) fun F => D.Borders e F) hfin
  have h₃ := D.ncard_regions_le_add_one h hS he
  lia

/-- **Double counting of edges and regions.** Let `T ⊆ S` be sets of edges such that for every
`Y ⊆ S ∖ T` with fewer than `g` elements the graph with the edges `T ∪ Y` is a forest, in the form
`|T ∪ Y| + c ≤ |V|` with `c` the number of components. If the drawing of the edges in `S` has at
least two regions, then every region is bordered by at least `g` edges of `S ∖ T`, and the number
`f` of regions satisfies `g f ≤ 2 |S ∖ T|`. -/
theorem mul_ncard_regions_le (h : X ≃ₜ ℂ) (D : GraphDrawing ends X) (hS : S.Finite) {T : Set E}
    (hTS : T ⊆ S) {g : ℕ} (hT : ∀ Y ⊆ S \ T, Y.ncard < g →
      (T ∪ Y).ncard + Nat.card (edgeGraph ends (T ∪ Y)).ConnectedComponent ≤ Nat.card V)
    (h2 : 2 ≤ (D.regions S).ncard) :
    (∀ F ∈ D.regions S, g ≤ {e ∈ S \ T | D.Borders e F}.ncard) ∧
      g * (D.regions S).ncard ≤ 2 * (S \ T).ncard := by
  classical
  have := h.symm.t2Space
  have := locallyConnectedSpace_of_homeomorph h
  have hfin := (D.ncard_regions h hS).1
  have hST : (S \ T).Finite := hS.subset sdiff_subset
  have key : ∀ F ∈ D.regions S, g ≤ {e ∈ S \ T | D.Borders e F}.ncard := by
    intro F hF
    by_contra! hlt
    set Y := {e ∈ S \ T | D.Borders e F}
    have hYS : T ∪ Y ⊆ S := union_subset hTS ((sep_subset _ _).trans sdiff_subset)
    have h₁ := hT Y (sep_subset _ _) hlt
    obtain ⟨h₂, h₃⟩ := D.ncard_regions h (hS.subset hYS)
    have hF' : F ∈ D.regions (T ∪ Y) := D.mem_regions_of_borders hS hYS hF fun e he hb => by
      by_cases heT : e ∈ T
      · exact Or.inl heT
      · exact Or.inr ⟨⟨he, heT⟩, hb⟩
    obtain ⟨F₁, hF₁, hne⟩ := exists_ne_of_one_lt_ncard h2 F
    obtain ⟨F₂, hF₂, h₁₂⟩ := exists_components_superset (nonempty_of_mem_components hF₁)
      (isPreconnected_of_mem_components hF₁) ((subset_of_mem_components hF₁).trans
        (compl_subset_compl.2 (D.support_mono hYS)))
    obtain rfl : F₂ = F := (ncard_le_one h₂).1 (by lia) F₂ hF₂ F hF'
    obtain ⟨x, hx⟩ := nonempty_of_mem_components hF₁
    exact hne (eq_of_mem_components hF₁ hF ⟨x, hx, h₁₂ hx⟩)
  refine ⟨key, ?_⟩
  have hc := Finset.card_mul_le_card_mul (s := hfin.toFinset) (t := hST.toFinset) (m := g) (n := 2)
    (fun F e => D.Borders e F) (fun F hF => ?_) fun e he => ?_
  · rw [← ncard_eq_toFinset_card _ hfin, ← ncard_eq_toFinset_card _ hST] at hc
    lia
  · refine (key F (hfin.mem_toFinset.1 hF)).trans_eq ?_
    rw [← ncard_coe_finset]
    congr 1
    ext e
    simp [Finset.bipartiteAbove]
  · refine Eq.trans_le ?_ (D.ncard_borders_le_two h hS (hST.mem_toFinset.1 he).1)
    rw [← ncard_coe_finset]
    congr 1
    ext F
    simp [Finset.bipartiteBelow]

end GraphDrawing

end TopComb
