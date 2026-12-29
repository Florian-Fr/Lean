module

public import TopComb.GraphAsymptotics.TopDegree

/-!
# Configuration spaces of the graph exploded at all vertices of degree at least three

Let `Γ` be a connected finite graph with a vertex of degree at least three, and let every vertex of
degree at least three be replaced by one leaf for each end of an edge. The resulting graph is
homeomorphic to a disjoint union of intervals. If there are `Λ` intervals, then the space of `k`
ordered points on it has `k! * binom(k + Λ - 1, Λ - 1)` components. So the leading term of the top
Betti number of the space of `k` ordered points on `Γ` can be written with this number of
components.

## Main results

* `TopComb.Multigraph.exists_homeomorph_degree_eq_one`: a finite graph with vertices of degree one
  and two and a leaf in each component is homeomorphic to a graph with vertices of degree one.
* `TopComb.Multigraph.bettiConf_explode_zero`: the Betti number in degree `0` of the space of `k`
  ordered points on the exploded graph.
* `TopComb.Multigraph.isLittleO_bettiConf_sub_explode`: **the formula for Betti numbers of Theorem
  1.1 of arXiv:2510.00201 in the degree `i = N`, the number of vertices of degree at least three.**

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201.
-/

@[expose] public section

noncomputable section

open Set Filter Asymptotics TopComb.GraphAsymptotics
open scoped Nat

universe u v

namespace TopComb.Multigraph

section Intervals

variable {V : Type u} {E : Type v} {Γ : Multigraph V E}

theorem exists_ends_eq_of_degree_ne_zero (h : ∀ v, Γ.degree v ≠ 0) (v : V) :
    ∃ e b, Γ.ends e b = v :=
  let ⟨⟨x⟩, _⟩ := Nat.card_pos_iff.1 (Nat.pos_of_ne_zero (h v))
  ⟨x.1.1, x.1.2, x.2⟩

/-- Two vertices are in the same component if the edges at them are in the same component of the
graph of the edges. -/
theorem mk_vertex_eq_iff (hV : ∀ v, ∃ e b, Γ.ends e b = v) {e e' : E} {b b' : Bool} :
    ConnectedComponents.mk (.vertex (Γ.ends e b) : Γ.Realization) =
      ConnectedComponents.mk (.vertex (Γ.ends e' b')) ↔ Γ.edgeGraph.Reachable e e' := by
  rw [← (componentsEquiv hV).apply_eq_iff_eq, componentsEquiv_vertex, componentsEquiv_vertex,
    SimpleGraph.ConnectedComponent.eq]

/-- A vertex of degree two is a vertex of two different edges if its component has a leaf. -/
theorem exists_isPassage_of_leaf (hV : ∀ v, ∃ e b, Γ.ends e b = v) {u v : V}
    (hv : Γ.degree v = 2) (hu : Γ.degree u = 1) (huv : ConnectedComponents.mk
      (.vertex u : Γ.Realization) = ConnectedComponents.mk (.vertex v)) :
    ∃ e b e' b', Γ.IsPassage v e b e' b' := by
  obtain ⟨⟨⟨e, b⟩, h1⟩, ⟨⟨e', b'⟩, h2⟩, hne, hs⟩ := Nat.card_eq_two_iff.1 hv
  have h3 : ∀ a c, Γ.ends a c = v → (a = e ∧ c = b) ∨ (a = e' ∧ c = b') := fun a c hac => by
    have h4 : (⟨(a, c), hac⟩ : {h : E × Bool // Γ.ends h.1 h.2 = v}) ∈
        ({⟨(e, b), h1⟩, ⟨(e', b'), h2⟩} : Set _) := hs ▸ mem_univ _
    exact h4.imp (fun h => Prod.ext_iff.1 (congrArg Subtype.val h))
      fun h => Prod.ext_iff.1 (congrArg Subtype.val h)
  refine ⟨e, b, e', b', fun he => ?_, h1, h2, h3⟩
  -- otherwise the edge is a loop without neighbours, and its component has no leaf
  subst he
  have h5 : ∀ c, Γ.ends e c = v := fun c => by
    have h6 : b' ≠ b := fun h6 => hne (by subst h6; rfl)
    by_cases hc : c = b
    · rwa [hc]
    · rwa [Bool.eq_not_of_ne hc, ← Bool.eq_not_of_ne h6]
  obtain ⟨a, c, rfl⟩ := hV u
  rw [← h1] at huv
  obtain ⟨w⟩ := ((mk_vertex_eq_iff hV).1 huv).symm
  cases w with
  | nil =>
    rw [h5, hv] at hu
    omega
  | cons h8 w =>
    obtain ⟨hne, c, c', h9⟩ := h8
    rw [h5] at h9
    exact hne ((h3 _ _ h9.symm).elim And.left And.left).symm

/-- A finite graph with vertices of degree one and two and with a leaf in each component is
homeomorphic to a finite graph with vertices of degree one, a disjoint union of intervals. -/
theorem exists_homeomorph_degree_eq_one [Finite V] [Finite E] (Γ : Multigraph V E)
    (h : ∀ v, Γ.degree v = 1 ∨ Γ.degree v = 2) (hl : ∀ v, ∃ u, Γ.degree u = 1 ∧
      ConnectedComponents.mk (.vertex u : Γ.Realization) = ConnectedComponents.mk (.vertex v)) :
    ∃ (V' : Type u) (E' : Type v) (_ : Finite V') (_ : Finite E') (Γ' : Multigraph V' E'),
      (∀ v, Γ'.degree v = 1) ∧ Nonempty (Γ.Realization ≃ₜ Γ'.Realization) := by
  obtain ⟨m, hm⟩ : ∃ m, Nat.card V = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing V E with
  | ind m ih =>
    by_cases hv : ∀ v, Γ.degree v = 1
    · exact ⟨V, E, inferInstance, inferInstance, Γ, hv, ⟨.refl _⟩⟩
    · push Not at hv
      obtain ⟨v, hv⟩ := hv
      have hv := (h v).resolve_left hv
      have hV := exists_ends_eq_of_degree_ne_zero (Γ := Γ) fun v => by have := h v; omega
      obtain ⟨u, hu, huv⟩ := hl v
      obtain ⟨e, b, e', b', hp⟩ := exists_isPassage_of_leaf hV hv hu huv
      obtain ⟨⟨F, hF⟩, -⟩ := removeVertex_num_eq hp hV
      have hl' : ∀ x, ∃ y, (Γ.removeVertex v e b e' b' hp).degree y = 1 ∧ ConnectedComponents.mk
          (.vertex y : (Γ.removeVertex v e b e' b' hp).Realization) =
            ConnectedComponents.mk (.vertex x) := fun x => by
        obtain ⟨y, hy, hyx⟩ := hl x
        have hyv : y ≠ v := fun h1 => by
          rw [h1, hv] at hy
          omega
        refine ⟨⟨y, hyv⟩, by rwa [degree_removeVertex], ?_⟩
        rw [← F.apply_symm_apply (.vertex x), ← F.apply_symm_apply (.vertex ⟨y, hyv⟩), hF, hF]
        exact congrArg F.continuous.connectedComponentsMap hyx
      obtain ⟨V', E', i, i', Γ', h1, ⟨G⟩⟩ := ih _ (by
        rw [← hm]
        exact Finite.card_subtype_lt (x := v) fun h1 => h1 rfl)
        (Γ.removeVertex v e b e' b' hp) (fun u => by rw [degree_removeVertex]; exact h u) hl' rfl
      exact ⟨V', E', i, i', Γ', h1, ⟨F.trans G⟩⟩

/-- Homeomorphic spaces have the same number of components. -/
theorem natCard_connectedComponents_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) : Nat.card (ConnectedComponents X) = Nat.card (ConnectedComponents Y) :=
  Nat.card_congr
    { toFun := f.continuous.connectedComponentsMap
      invFun := f.symm.continuous.connectedComponentsMap
      left_inv := by
        rintro ⟨x⟩
        exact congrArg ConnectedComponents.mk (f.symm_apply_apply x)
      right_inv := by
        rintro ⟨x⟩
        exact congrArg ConnectedComponents.mk (f.apply_symm_apply x) }

/-- If all vertices have degree one, then the edges are the components. -/
theorem natCard_connectedComponents_of_degree_eq_one [Finite E] (h : ∀ v, Γ.degree v = 1) :
    Nat.card (ConnectedComponents Γ.Realization) = Nat.card E := by
  have hV := exists_ends_eq_of_degree_ne_zero (Γ := Γ) fun v => (h v).trans_ne one_ne_zero
  have h1 : Γ.edgeGraph = ⊥ := by
    refine SimpleGraph.ext (funext₂ fun e e' => propext ⟨fun h2 => ?_, fun h2 => h2.elim⟩)
    obtain ⟨he, b, b', h3⟩ := h2
    have h4 := two_le_degree he h3
    rw [h] at h4
    omega
  refine (Nat.card_congr (componentsEquiv hV)).trans
    (Nat.card_congr (Equiv.ofBijective Γ.edgeGraph.connectedComponentMk
      ⟨fun e e' he => ?_, Quot.mk_surjective⟩)).symm
  have h2 := SimpleGraph.ConnectedComponent.eq.1 he
  rw [h1] at h2
  exact SimpleGraph.reachable_bot.1 h2

/-- If a connected graph is exploded at a nonempty set `S` of vertices, then each component has a
leaf. -/
theorem exists_leaf_explode [Nonempty E] [ConnectedSpace Γ.Realization] {S : Set V}
    (hS : S.Nonempty) (v : Γ.ExplodeVertex S) : ∃ u, (Γ.explode S).degree u = 1 ∧
      ConnectedComponents.mk (.vertex u : (Γ.explode S).Realization) =
        ConnectedComponents.mk (.vertex v) := by
  have hV := exists_explode_ends (exists_ends_eq (Γ := Γ)) S
  obtain ⟨e, b, rfl⟩ := hV v
  obtain ⟨w, hw⟩ := hS
  obtain ⟨a, c, rfl⟩ := exists_ends_eq (Γ := Γ) w
  obtain ⟨p⟩ := (exists_reachable_edgeGraph (Γ := Γ) a).2 e
  suffices h : ∃ e' b', (Γ.explode S).edgeGraph.Reachable e' e ∧ Γ.ends e' b' ∈ S by
    obtain ⟨e', b', h1, h2⟩ := h
    refine ⟨(Γ.explode S).ends e' b', ?_, (mk_vertex_eq_iff hV).2 h1⟩
    rw [explode_ends_of_mem h2]
    exact degree_explode_inr Γ S _
  clear hV b
  induction p with
  | nil => exact ⟨_, c, .rfl, hw⟩
  | @cons e e₁ _ h1 p ih =>
    obtain ⟨-, d, d', h2⟩ := h1
    by_cases h3 : Γ.ends e d ∈ S
    · exact ⟨e, d, .rfl, h3⟩
    · obtain ⟨e', b', h4, h5⟩ := ih hw
      exact ⟨e', b', h4.trans (reachable_explode h2 h3).symm, h5⟩

end Intervals

variable {V E : Type u} (F : Type u) [Field F] {Γ : Multigraph V E}

/-- **The components of the configuration spaces of the exploded graph.** Let `Γ` be a connected
finite graph with a vertex of degree at least three, and let every vertex of degree at least three
be replaced by leaves. If the resulting graph has `Λ` components, then the Betti number in degree
`0` of the space of `k` ordered points on it is the number `k! * binom(k + Λ - 1, Λ - 1)` of
`Λ`-tuples of words in which each of `k` letters occurs once. -/
theorem bettiConf_explode_zero [Fintype V] [Finite E] [ConnectedSpace Γ.Realization]
    (hw : ∃ w, 3 ≤ Γ.degree w) (k : ℕ) : bettiConf F (Γ.explode Γ.essentialVertices) 0 k =
      wordTupleCount (Γ.numInessential Γ.essentialVertices) k := by
  have h2 := Γ.two_le_numInessential_essentialVertices hw
  obtain ⟨w, hw⟩ := hw
  have : Nonempty E := nonempty_edges_of_degree (by omega : 0 < Γ.degree w)
  have h5 : ∀ v, (Γ.explode Γ.essentialVertices).degree v = 1 ∨
      (Γ.explode Γ.essentialVertices).degree v = 2 := by
    rintro (⟨v, hv⟩ | h)
    · rw [degree_explode_inl]
      rw [Finset.mem_coe, mem_essentialVertices] at hv
      have h3 := Γ.degree_ne_zero v
      change Γ.degree v = 1 ∨ Γ.degree v = 2
      omega
    · exact Or.inl (degree_explode_inr Γ _ h)
  obtain ⟨V', E', _, _, Γ', h1, ⟨f⟩⟩ := exists_homeomorph_degree_eq_one
    (Γ.explode Γ.essentialVertices) h5
    (exists_leaf_explode ⟨w, Finset.mem_coe.2 (mem_essentialVertices.2 hw)⟩)
  let := Fintype.ofFinite V'
  let := Fintype.ofFinite E'
  have h3 : Γ.numInessential Γ.essentialVertices = Nat.card E' := by
    rw [← natCard_connectedComponents_of_degree_eq_one h1,
      ← natCard_connectedComponents_congr f]
    have h4 := numComponents_eq_add (exists_ends_eq (Γ := Γ)) Γ.essentialVertices
    rw [numEssential_eq_zero fun v hv => Finset.mem_coe.2 (mem_essentialVertices.2 hv),
      zero_add] at h4
    exact h4.symm
  have : Nonempty E' := (Nat.card_pos_iff.1 (h3 ▸ zero_lt_two.trans_le h2)).1
  rw [bettiConf_congr F f, bettiConf_eq fun v => (h1 v).trans_ne one_ne_zero,
    show Γ'.nonleafEnds = ∅ from eq_empty_of_forall_notMem fun h hh => hh (h1 _),
    patternBetti_empty, ite_eq_left rfl, h3, Nat.card_eq_fintype_card]

/-- **The top Betti number in terms of the exploded graph.** Let `Γ` be a connected finite graph
with a vertex of degree at least three, and let `i` be the number of the vertices of degree at least
three. Up to `o(k ^ (Λ^i - 1) * k!)`, the `i`-th Betti number of the space of `k` ordered points on
`Γ` is the sum, over the sets `S` of `i` vertices of degree at least three, of
`∏_{w ∈ S} (d(w) - 2)` times the Betti number in degree `0` of the space of `k` ordered points on
the graph `Γ_S` in which the vertices in `S` are replaced by leaves. This is the formula for Betti
numbers of Theorem 1.1 of arXiv:2510.00201 for `i = |W|`, where `W` is the set of all vertices of
degree at least three. -/
theorem isLittleO_bettiConf_sub_explode [Fintype V] [Finite E] [ConnectedSpace Γ.Realization]
    (hw : ∃ w, 3 ≤ Γ.degree w) :
    (fun k => (bettiConf F Γ Γ.essentialVertices.card k : ℝ) -
      ∑ S ∈ Γ.essentialSets Γ.essentialVertices.card,
        (∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) * bettiConf F (Γ.explode S) 0 k) =o[atTop] fun k =>
      (k : ℝ) ^ (Γ.maxInessential Γ.essentialVertices.card - 1) * k ! := by
  have h2 := Γ.two_le_numInessential_essentialVertices hw
  have h3 := (bettiConf_asymptotics F Γ hw).2.isLittleO.trans_isBigO (isBigO_const_mul_self _ _ _)
  have h4 := (isLittleO_wordTupleCount_sub (by omega : 1 ≤ Γ.numInessential
    Γ.essentialVertices)).const_mul_left (∏ w ∈ Γ.essentialVertices, ((Γ.degree w : ℝ) - 2))
  rw [maxInessential_card]
  refine (h3.sub h4).congr_left fun k => ?_
  rw [essentialSets_card, Finset.sum_singleton, bettiConf_explode_zero F hw, Pi.sub_apply]
  ring

end TopComb.Multigraph
