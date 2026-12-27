module

public import TopComb.SelectionStructures.LinkCriterion
public import TopComb.StrictImplications.TwoDimensional
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Selection structures of connected graphs

Let `G` be a connected graph without isolated vertices on the finite set `W`, regarded as a complex
of dimension one. Together with the family of all sets `U` with at least two elements such that the
graph induced on `U` is connected and every vertex outside `U` has a neighbor in `U`, it is a
`1`-admissible selection structure (`isSelectionStructure_graphComplex`). This is Example 3 of
P. Soberón, *KKM theorems and discrete geometry beyond matroids*, arXiv:2606.16832.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb.SelectionStructures

variable {W : Type*} {G : SimpleGraph W}

/-- The graph `G` as a complex of dimension at most one: its faces are the vertices and the
edges. -/
def graphComplex (G : SimpleGraph W) : PreAbstractSimplicialComplex W where
  faces := {σ | σ.Nonempty ∧ σ.card ≤ 2 ∧ G.IsClique (σ : Set W)}
  isRelLowerSet_faces := fun _ hσ => ⟨hσ.1, fun _ hτσ hτ =>
    ⟨hτ, (card_le_card hτσ).trans hσ.2.1, hσ.2.2.subset (coe_subset.2 hτσ)⟩⟩

theorem mem_graphComplex {σ : Finset W} :
    σ ∈ graphComplex G ↔ σ.Nonempty ∧ σ.card ≤ 2 ∧ G.IsClique (σ : Set W) := Iff.rfl

theorem singleton_mem_graphComplex (v : W) : {v} ∈ graphComplex G :=
  mem_graphComplex.2 ⟨singleton_nonempty v, by simp, by simp⟩

variable [DecidableEq W]

theorem pair_mem_graphComplex {v w : W} (h : G.Adj v w) : {v, w} ∈ graphComplex G :=
  mem_graphComplex.2 ⟨insert_nonempty _ _, card_le_two, by simpa using fun _ => h⟩

/-- If the graph induced on `U` is connected and `U` has at least two elements, the complex of the
induced graph is path-connected, and every vertex has a neighbor. -/
theorem isLinkConnected_inducedComplex_graphComplex {U : Finset W}
    (hU : (G.induce (U : Set W)).Connected) (h2 : 2 ≤ U.card) :
    IsLinkConnected 1 (inducedComplex (graphComplex G) U) := by
  intro σ hσ hσ1
  obtain h₀ | h₁ : σ.card = 0 ∨ σ.card = 1 := by omega
  · rw [card_eq_zero.1 h₀, link_empty, card_empty]
    obtain ⟨u⟩ := hU.nonempty
    refine StrictImplications.isConnBelow_one_poly
      ⟨u, singleton_mem_graphComplex _, singleton_subset_iff.2 u.2⟩ fun v w hv hw => ?_
    have key := (SimpleGraph.reachable_iff_reflTransGen _ _).1
      (hU.preconnected ⟨v, singleton_subset_iff.1 hv.2⟩ ⟨w, singleton_subset_iff.1 hw.2⟩)
    refine key.lift Subtype.val fun a b hab => ⟨pair_mem_graphComplex hab, ?_⟩
    exact insert_subset a.2 (singleton_subset_iff.2 b.2)
  · obtain ⟨v, rfl⟩ := card_eq_one.1 h₁
    rw [card_singleton, Nat.sub_self, TopologicalSpace.isConnBelow_zero]
    have hv : v ∈ U := singleton_subset_iff.1 (hσ.resolve_left (singleton_ne_empty v)).2
    obtain ⟨w, hw, hwv⟩ := exists_mem_ne h2 v
    have : Nontrivial (U : Set W) := ⟨⟨w, hw⟩, ⟨v, hv⟩, fun h => hwv (congrArg Subtype.val h)⟩
    obtain ⟨u, hu⟩ := hU.preconnected.exists_adj_of_nontrivial ⟨v, hv⟩
    have hvu : G.Adj v u := hu
    refine NerveConn.nonempty_poly_of_mem (σ := {u.1}) (mem_link_nonempty.2
      ⟨singleton_nonempty _, by simpa using hvu.ne', ?_, ?_⟩)
    · exact pair_mem_graphComplex hvu.symm
    · exact insert_subset u.2 (singleton_subset_iff.2 hv)

variable [Fintype W]

/-- **The selection structure of a connected graph** (Example 3 of arXiv:2606.16832). Let `G` be a
connected graph without isolated vertices. The graph as a complex of dimension one and the family of
all sets `U` with at least two elements such that the graph induced on `U` is connected and every
vertex outside `U` has a neighbor in `U` form a `1`-admissible selection structure. -/
theorem isSelectionStructure_graphComplex (hG : G.Connected) (hiso : ∀ v, ∃ w, G.Adj v w) :
    IsSelectionStructure 1 (graphComplex G) {U : Finset W |
      (G.induce (U : Set W)).Connected ∧ (∀ v ∉ U, ∃ u ∈ U, G.Adj v u) ∧ 2 ≤ U.card} := by
  refine isSelectionStructure_of_card_le ⟨univ, ?_, fun v hv => (hv (mem_univ v)).elim, ?_⟩ ?_
    (fun σ hσ => hσ.2.1) fun U hU => isLinkConnected_inducedComplex_graphComplex hU.1 hU.2.2
  · rw [coe_univ]
    exact (SimpleGraph.induceUnivIso G).connected_iff.2 hG
  · obtain ⟨v⟩ := hG.nonempty
    obtain ⟨w, hw⟩ := hiso v
    exact one_lt_card.2 ⟨v, mem_univ v, w, mem_univ w, hw.ne⟩
  · rintro U U' hUU' ⟨h₁, h₂, h₃⟩
    refine ⟨?_, fun v hv => (h₂ v fun h => hv (hUU' h)).imp fun u hu => ⟨hUU' hu.1, hu.2⟩,
      h₃.trans (card_le_card hUU')⟩
    obtain ⟨u₀⟩ := h₁.nonempty
    let f : G.induce (U : Set W) →g G.induce (U' : Set W) :=
      ⟨fun u => ⟨u.1, hUU' u.2⟩, fun h => h⟩
    have hf : ∀ u : (U : Set W), (G.induce (U' : Set W)).Reachable (f u₀) (f u) := fun u =>
      (h₁.preconnected u₀ u).map f
    refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨f u₀, fun v => ?_⟩
    by_cases hv : v.1 ∈ U
    · exact hf ⟨v.1, hv⟩
    · obtain ⟨u, hu, hvu⟩ := h₂ v.1 hv
      have hadj : (G.induce (U' : Set W)).Adj (f ⟨u, hu⟩) v := hvu.symm
      exact (hf ⟨u, hu⟩).trans hadj.reachable

end TopComb.SelectionStructures
