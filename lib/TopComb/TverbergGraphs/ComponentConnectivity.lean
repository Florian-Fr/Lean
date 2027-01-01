module

public import TopComb.TverbergGraphs.CompleteGraphs
public import TopComb.TverbergGraphs.Deficits
public import TopComb.TverbergGraphs.RootedColorings

/-!
# Connectivity of list coloring complexes and the deficits of a graph

Let `H` be a graph whose blocks are chordal graphs or cycles, and let the colors be partitioned into
parts with `b` elements. The complex of partial proper list colorings of `H`, with nonempty unions
of parts as lists, is the join of the complexes of the connected components. Therefore it is
homologically `(v - 2 - ε_b(H))`-connected, where `v` is the number of vertices. If all lists have
at least `m ≥ b` colors, `ε_b(H)` is replaced by `ε_{b,m}(H)`.

* `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_components`: the join over the
  connected components;
* `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_graphDeficit` and
  `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_graphDeficitOfCard`: **Proposition
  3.7 of arXiv:2611.41670**.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Chessboard
open scoped Classical

namespace TopComb.TverbergGraphs

/-! ### The join over the connected components -/

section Components

variable {V κ : Type*} [Fintype V] {H : SimpleGraph V} {L : V → Finset κ} {R : Type*} [CommRing R]

/-- The complex of partial proper list colorings of `H` is the join of the complexes of the
connected components. If the complexes of the components `C` are homologically `(m_C -
2)`-connected, the complex of `H` is homologically `(∑ m_C - 2)`-connected. -/
theorem isAcyclicBelow_listColoringComplex_of_components {m : H.ConnectedComponent → ℕ}
    (h : ∀ C : H.ConnectedComponent,
      IsAcyclicBelow R (listColoringComplex (H.induce C.supp) fun w => L w) (m C)) :
    IsAcyclicBelow R (listColoringComplex H L) (∑ C, m C) := by
  have key (S : Finset H.ConnectedComponent) : IsAcyclicBelow R
      (listColoringComplex H fun w => if H.connectedComponentMk w ∈ S then L w else ∅)
      (∑ C ∈ S, m C) := by
    induction S using Finset.induction_on with
    | empty => exact isAcyclicBelow_zero
    | insert C S hC ih =>
      rw [sum_insert hC]
      refine isAcyclicBelow_listColoringComplex_of_split (P := C.supp)
        (fun x hx y hy hxy => ?_) ?_ ?_
      · exact hy ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hxy).symm.trans hx)
      · refine (isAcyclicBelow_listColoringComplex_induce_iff (s := C.supp)
          fun w hw => ite_eq_right hw).1 ?_
        convert h C using 2
        funext w
        have hw : H.connectedComponentMk w.1 = C := w.2
        rw [ite_eq_left w.2, hw, ite_eq_left (mem_insert_self C S)]
      · convert ih using 2
        funext w
        by_cases hw : w ∈ C.supp
        · have hw' : H.connectedComponentMk w = C := hw
          rw [ite_eq_left hw, hw', ite_eq_right hC]
        · have hw' : H.connectedComponentMk w ≠ C := hw
          rw [ite_eq_right hw]
          simp only [mem_insert, hw', false_or]
  have := key univ
  simpa using this

/-- The numbers of vertices of the connected components have the sum `|V|`. -/
theorem sum_ncard_supp : ∑ C : H.ConnectedComponent, C.supp.ncard = Fintype.card V := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := H.connectedComponentMk) (t := univ)
    fun _ _ => mem_coe.2 (mem_univ _)]
  refine sum_congr rfl fun C _ => ?_
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

end Components

/-! ### Rooted components -/

section Rooted

variable {V κ : Type*} [Fintype V] {H : SimpleGraph V} {L : V → Finset κ} {R : Type*} [CommRing R]

/-- **Theorem 3.3 of arXiv:2611.41670 for a connected component** `C` of `H` with the root `u ∈ C`
and lists of at least `m` colors. -/
theorem isAcyclicBelow_listColoringComplex_component (hH : IsBlockChordalOrCycle H) {m : ℕ}
    (hm : ∀ v, m ≤ #(L v)) (C : H.ConnectedComponent) (u : C.supp) :
    IsAcyclicBelow R (listColoringComplex (H.induce C.supp) fun w => L w)
      (C.supp.ncard - rootedDeficit H m C u) := by
  have hF := hH.of_embedding (SimpleGraph.Embedding.induce (G := H) C.supp)
  have hconn : (H.induce C.supp).Connected := C.connected_toSimpleGraph
  refine (isAcyclicBelow_listColoringComplex_of_isBlockChordalOrCycle (R := R) hF (ρ := {u})
    (fun D => ⟨u, ⟨rfl, ?_⟩, fun x hx => hx.1⟩) fun w => L w).mono ?_
  · obtain ⟨x, rfl⟩ := D.exists_rep
    exact SimpleGraph.ConnectedComponent.sound (hconn.preconnected u x)
  · rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    refine Nat.sub_le_sub_left ?_ _
    rw [rootedDeficit, sum_subtype (univ.filter (· ∈ C.supp)) (p := (· ∈ C.supp)) (by simp)]
    refine sum_le_sum fun w _ => tsub_le_tsub (Nat.add_le_add ?_ ?_) (hm w)
    · refine Nat.mul_le_mul_left 2 ?_
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro _ ⟨y, hy, rfl⟩
      exact hy
    · split_ifs with h h' h'
      · exact le_rfl
      · exact absurd (h.imp (fun h => congrArg Subtype.val h)
          fun h => h.map (SimpleGraph.Embedding.induce C.supp)) h'
      · exact Nat.zero_le _
      · exact le_rfl

/-- The minimum over the roots. -/
theorem isAcyclicBelow_listColoringComplex_component_iInf (hH : IsBlockChordalOrCycle H) {m : ℕ}
    (hm : ∀ v, m ≤ #(L v)) (C : H.ConnectedComponent) :
    IsAcyclicBelow R (listColoringComplex (H.induce C.supp) fun w => L w)
      (C.supp.ncard - ⨅ u : C.supp, rootedDeficit H m C u) := by
  have : Nonempty C.supp := C.nonempty_supp.to_subtype
  obtain ⟨u, hu⟩ := Nat.sInf_mem (Set.range_nonempty fun u : C.supp => rootedDeficit H m C u)
  have h := isAcyclicBelow_listColoringComplex_component (R := R) hH hm C u
  rwa [show rootedDeficit H m C u = ⨅ u : C.supp, rootedDeficit H m C u from hu] at h

/-- Small stars among the components: **Proposition 3.4 of arXiv:2611.41670**. -/
theorem isAcyclicBelow_listColoringComplex_component_star {m : ℕ} (hm : ∀ v, m ≤ #(L v))
    {C : H.ConnectedComponent} (hC : IsSmallStarComponent H m C) :
    IsAcyclicBelow R (listColoringComplex (H.induce C.supp) fun w => L w) C.supp.ncard := by
  obtain ⟨u, hu, hle⟩ := hC
  have h1 : Fintype.card C.supp = C.supp.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have h2 : 1 ≤ C.supp.ncard := h1 ▸ Fintype.card_pos_iff.2 ⟨u⟩
  have h3 (v) := hle.trans (hm v)
  rw [hu]
  refine (isAcyclicBelow_listColoringComplex_starGraph (k := C.supp.ncard - 1) (by omega) ?_
    fun w _ => ?_).mono (by omega)
  · have := h3 u
    omega
  · have := h3 w
    omega

end Rooted

/-! ### The connectivity bounds -/

variable {V κ ι : Type} [Fintype V] [Fintype κ] [DecidableEq ι] {H : SimpleGraph V}
  {L : V → Finset κ} {π : κ → ι} {b m k : ℕ} {R : Type*} [CommRing R]

/-- Complete graphs among the components: **Proposition 3.6 of arXiv:2611.41670**. -/
theorem isAcyclicBelow_listColoringComplex_component_top (hπ : ∀ c, #{c' | π c' = π c} = b)
    (hne : ∀ v, (L v).Nonempty) (hL : ∀ v, IsUnionOfParts π (L v)) {C : H.ConnectedComponent}
    (hC : IsCompleteComponent H C) :
    IsAcyclicBelow R (listColoringComplex (H.induce C.supp) fun w => L w)
      (C.supp.ncard - (C.supp.ncard - connBound C.supp.ncard b)) := by
  rw [show H.induce C.supp = ⊤ from hC]
  refine (isAcyclicBelow_listColoringComplex_top (R := R) (Y := C.supp) (L := fun w => L w) hπ
    (fun y => hne y) fun y => hL y).mono ?_
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have : connBound C.supp.ncard b ≤ C.supp.ncard := min_le_left _ _
  omega

omit [Fintype V] in
/-- A nonempty union of parts with `b` elements has at least `b` elements. -/
theorem le_card_of_isUnionOfParts (hπ : ∀ c, #{c' | π c' = π c} = b) {A : Finset κ}
    (hA : A.Nonempty) (hA' : IsUnionOfParts π A) : b ≤ #A := by
  obtain ⟨c, hc⟩ := hA
  rw [← hπ c]
  exact card_le_card fun c' hc' => hA' c c' (mem_filter.1 hc').2.symm hc

omit [Fintype κ] in
/-- The sum over the components in the proof of Proposition 3.7 of arXiv:2611.41670. -/
theorem isAcyclicBelow_listColoringComplex_of_sum {ε : H.ConnectedComponent → ℕ}
    (h : ∀ C : H.ConnectedComponent,
      IsAcyclicBelow R (listColoringComplex (H.induce C.supp) fun w => L w) (C.supp.ncard - ε C))
    (hk : k + ∑ C, ε C ≤ Fintype.card V) : IsAcyclicBelow R (listColoringComplex H L) k := by
  refine (isAcyclicBelow_listColoringComplex_of_components h).mono ?_
  have h1 : ∑ C : H.ConnectedComponent, C.supp.ncard ≤
      ∑ C : H.ConnectedComponent, (C.supp.ncard - ε C) + ∑ C, ε C := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun C _ => le_tsub_add
  rw [sum_ncard_supp] at h1
  omega

/-- **Proposition 3.7 of arXiv:2611.41670, first statement.** Let `H` be a graph with `v` vertices
whose blocks are chordal graphs or cycles, let the colors be partitioned into parts with `b`
elements, and let the lists `L_w` be nonempty unions of parts. Then the complex of partial proper
list colorings of `H` is homologically `(v - 2 - ε_b(H))`-connected. (For the vertex set of `Δ_n`
this is `n - 1 - ε_b(H)`, and by `TopComb.TverbergGraphs.fullSub_coloringComplex` the complex is the
induced subcomplex `L_H[U]` for the set `U` with `U ∩ Q_w = L_w`.) -/
theorem isAcyclicBelow_listColoringComplex_of_graphDeficit (hH : IsBlockChordalOrCycle H)
    (hπ : ∀ c, #{c' | π c' = π c} = b) (hne : ∀ v, (L v).Nonempty)
    (hL : ∀ v, IsUnionOfParts π (L v)) (hk : k + graphDeficit H b ≤ Fintype.card V) :
    IsAcyclicBelow R (listColoringComplex H L) k := by
  refine isAcyclicBelow_listColoringComplex_of_sum (fun C => ?_) hk
  have hb (v) := le_card_of_isUnionOfParts hπ (hne v) (hL v)
  rw [componentDeficit]
  split_ifs with h h'
  · exact isAcyclicBelow_listColoringComplex_component_top hπ hne hL h
  · exact isAcyclicBelow_listColoringComplex_component_star hb h'
  · exact isAcyclicBelow_listColoringComplex_component_iInf hH hb C

/-- **Proposition 3.7 of arXiv:2611.41670, second statement.** If, in addition, every list has at
least `m` colors, the complex of partial proper list colorings of `H` is homologically `(v - 2 -
ε_{b,m}(H))`-connected. -/
theorem isAcyclicBelow_listColoringComplex_of_graphDeficitOfCard (hH : IsBlockChordalOrCycle H)
    (hπ : ∀ c, #{c' | π c' = π c} = b) (hne : ∀ v, (L v).Nonempty)
    (hL : ∀ v, IsUnionOfParts π (L v)) (hm : ∀ v, m ≤ #(L v))
    (hk : k + graphDeficitOfCard H b m ≤ Fintype.card V) :
    IsAcyclicBelow R (listColoringComplex H L) k := by
  refine isAcyclicBelow_listColoringComplex_of_sum (fun C => ?_) hk
  rw [componentDeficitOfCard]
  split_ifs with h h'
  · rcases min_choice (C.supp.ncard - connBound C.supp.ncard b)
      (⨅ u : C.supp, rootedDeficit H m C u) with h1 | h1 <;> rw [h1]
    · exact isAcyclicBelow_listColoringComplex_component_top hπ hne hL h
    · exact isAcyclicBelow_listColoringComplex_component_iInf hH hm C
  · exact isAcyclicBelow_listColoringComplex_component_star hm h'
  · exact isAcyclicBelow_listColoringComplex_component_iInf hH hm C

end TopComb.TverbergGraphs
