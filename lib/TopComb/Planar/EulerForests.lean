module

public import TopComb.Planar.Drawing
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

@[expose] public section

/-!
# Components of a multigraph and the number of edges

For a multigraph `ends : E → Sym2 V` with a finite set `V` of vertices and a finite set `S` of edges
let `c(S)` be the number of components of the graph with the vertices `V` and the edges `S`
(`TopComb.edgeGraph ends S`). The edges `S` form a forest if `|S| + c(S) ≤ |V|`.

* `TopComb.card_components_insert_lt`: an edge that joins two components lowers `c` by one.
* `TopComb.exists_spanning_forest`: every set `S₀` of edges contains a forest with the same
  components.
* `TopComb.ncard_add_card_components_le_of_lt_egirth`: in a simple graph, sets with fewer edges
  than the shortest cycle are forests.
* `TopComb.IsMinorOf H G`: the simple graph `H` is a **minor** of `G`, described by branch sets.
-/

open Set

namespace TopComb

universe u v

variable {V : Type u} {E : Type v} {ends : E → Sym2 V} {S : Set E}

/-- The number of components of the graph with the vertices `V` and the edges `S`. -/
noncomputable abbrev numComponents (ends : E → Sym2 V) (S : Set E) : ℕ :=
  Nat.card (edgeGraph ends S).ConnectedComponent

/-- An equivalence relation that relates the two ends of every edge of `S` relates all vertices of
a component. -/
theorem rel_of_reachable (r : Setoid V) (h : ∀ e ∈ S, ∀ x ∈ ends e, ∀ y ∈ ends e, r x y) {x y : V}
    (hxy : (edgeGraph ends S).Reachable x y) : r x y := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact r.refl _
  | cons ha p ih =>
    obtain ⟨⟨e, he, hee⟩, -⟩ := edgeGraph_adj.1 ha
    exact r.trans (h e he _ (hee ▸ Sym2.mem_mk_left _ _) _ (hee ▸ Sym2.mem_mk_right _ _)) ih

theorem numComponents_empty : numComponents ends ∅ = Nat.card V := by
  refine (Nat.card_congr (Equiv.ofBijective (edgeGraph ends ∅).connectedComponentMk
    ⟨fun x y h => ?_, fun c => c.ind fun v => ⟨v, rfl⟩⟩)).symm
  exact rel_of_reachable (S := ∅) ⊥ (fun e he => (notMem_empty e he).elim)
    (SimpleGraph.ConnectedComponent.eq.1 h)

variable [Finite V]

theorem numComponents_anti {S' : Set E} (h : S ⊆ S') :
    numComponents ends S' ≤ numComponents ends S :=
  SimpleGraph.ConnectedComponent.card_le_card_of_le (edgeGraph_mono h)

/-- **An edge that joins two components** lowers the number of components. -/
theorem card_components_insert_lt {e : E} {x y : V} (hx : x ∈ ends e) (hy : y ∈ ends e)
    (h : ¬ (edgeGraph ends S).Reachable x y) :
    numComponents ends (insert e S) < numComponents ends S := by
  by_contra! hle
  have hinj := ((SimpleGraph.ConnectedComponent.surjective_map_ofLE
    (edgeGraph_mono (ends := ends) (subset_insert e S))).bijective_of_nat_card_le hle).1
  exact h (SimpleGraph.ConnectedComponent.eq.1 (hinj (SimpleGraph.ConnectedComponent.eq.2
    (reachable_of_mem_ends (mem_insert e S) hx hy))))

/-- A forest stays a forest if an edge is added that joins two components. -/
theorem forest_insert (hS : S.ncard + numComponents ends S ≤ Nat.card V) {e : E} {x y : V}
    (hx : x ∈ ends e) (hy : y ∈ ends e) (h : ¬ (edgeGraph ends S).Reachable x y) :
    (insert e S).ncard + numComponents ends (insert e S) ≤ Nat.card V := by
  have h₁ := card_components_insert_lt hx hy h
  have h₂ := ncard_insert_le e S
  lia

/-- **Spanning forests**: every set `S₀` of edges of a finite multigraph contains a forest `T` that
joins the ends of every edge of `S₀`. -/
theorem exists_spanning_forest [Finite E] (S₀ : Set E) : ∃ T ⊆ S₀,
    T.ncard + numComponents ends T ≤ Nat.card V ∧
      ∀ e ∈ S₀, ∀ x ∈ ends e, ∀ y ∈ ends e, (edgeGraph ends T).Reachable x y := by
  obtain ⟨T, ⟨hT, hTf⟩, hmax⟩ := exists_max_image
    {T : Set E | T ⊆ S₀ ∧ T.ncard + numComponents ends T ≤ Nat.card V} ncard (toFinite _)
    ⟨∅, empty_subset _, by rw [numComponents_empty, ncard_empty, zero_add]⟩
  refine ⟨T, hT, hTf, fun e he x hx y hy => ?_⟩
  by_contra h
  have heT : e ∉ T := fun heT => h (reachable_of_mem_ends heT hx hy)
  have := hmax _ ⟨insert_subset he hT, forest_insert hTf hx hy h⟩
  rw [ncard_insert_of_notMem heT] at this
  lia

/-- **Sets with fewer edges than the shortest cycle are forests**, for a finite simple graph. -/
theorem ncard_add_card_components_le_of_lt_egirth {G : SimpleGraph V} {Z : Set G.edgeSet}
    (hZ : (Z.ncard : ℕ∞) < G.egirth) :
    Z.ncard + numComponents (Subtype.val : G.edgeSet → Sym2 V) Z ≤ Nat.card V := by
  classical
  induction Z, toFinite Z using Set.Finite.induction_on with
  | empty => rw [numComponents_empty, ncard_empty, zero_add]
  | @insert e Z he _ ih =>
    rw [ncard_insert_of_notMem he] at hZ
    have ih := ih (lt_of_le_of_lt (by exact_mod_cast Nat.le_succ _) hZ)
    obtain ⟨⟨x, y⟩, hxy⟩ := e
    refine forest_insert ih (Sym2.mem_mk_left x y) (Sym2.mem_mk_right x y) fun h => ?_
    obtain ⟨p⟩ := h
    set G' := edgeGraph (Subtype.val : G.edgeSet → Sym2 V) Z
    have hsub : G'.edgeSet ⊆ Subtype.val '' Z := by
      rintro ⟨a, b⟩ hab
      obtain ⟨⟨e', he', h'⟩, -⟩ := edgeGraph_adj.1 hab
      exact ⟨e', he', h'⟩
    have hle : G' ≤ G := fun a b hab => by
      obtain ⟨e', -, h'⟩ := hsub (show s(a, b) ∈ G'.edgeSet from hab)
      exact (SimpleGraph.mem_edgeSet G).1 (h' ▸ e'.2)
    let q := p.bypass
    have hq : q.IsPath := p.bypass_isPath
    have hql : q.length ≤ Z.ncard := by
      have := Fintype.ofFinite G'.edgeSet
      refine hq.isTrail.length_le_card_edgeFinset.trans ?_
      rw [← ncard_coe_finset, SimpleGraph.coe_edgeFinset]
      exact (ncard_le_ncard hsub).trans (ncard_image_le (toFinite Z))
    have hadj : G.Adj y x := ((SimpleGraph.mem_edgeSet G).1 hxy).symm
    have hc : (SimpleGraph.Walk.cons hadj (q.mapLe hle)).IsCycle := by
      refine (SimpleGraph.Walk.cons_isCycle_iff _ _).2 ⟨hq.mapLe hle, fun h => ?_⟩
      rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at h
      obtain ⟨e', he', h'⟩ := hsub (q.edges_subset_edgeSet h)
      exact he ((Subtype.ext (h'.trans Sym2.eq_swap) : e' = ⟨s(x, y), hxy⟩) ▸ he')
    refine absurd (hc.egirth_le_length.trans ?_) (not_le.2 hZ)
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_map]
    exact_mod_cast Nat.succ_le_succ hql

omit [Finite V] in
/-- **Minors.** The simple graph `H` on `W` is a minor of the simple graph `G` on `V` if there are
pairwise disjoint sets `B w ⊆ V`, `w ∈ W`, that induce nonempty connected subgraphs of `G`, such
that for every edge `w w'` of `H` some edge of `G` joins `B w` and `B w'`. For finite graphs these
are the graphs obtained from a subgraph of `G` by contracting edges and omitting multiple edges: the
sets `B w` are the sets of vertices contracted to `w`. -/
def IsMinorOf {W : Type*} {V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, (∀ w, (G.induce (B w)).Connected) ∧ Pairwise (Function.onFun Disjoint B) ∧
    ∀ w w', H.Adj w w' → ∃ v ∈ B w, ∃ v' ∈ B w', G.Adj v v'

end TopComb
