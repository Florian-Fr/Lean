module

public import TopComb.Evasive.EdgeAction
public import TopComb.GraphComplexes.CriticalSets
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The edges at a vertex

A graph with the vertex set `Option W` is given by the set `N ⊆ W` of the neighbours of the vertex
`none` and by a graph on `W`. On finite sets of potential edges this is the decomposition
`σ = star N ∪ old τ`, which is used for inductions on the number of vertices.

* `TopComb.GraphComplexes.newEdge w`: the potential edge from `none` to `some w`.
* `TopComb.GraphComplexes.oldEdge e`: the potential edge `e` of `W` as one of `Option W`.
* `TopComb.GraphComplexes.newNeighbors σ`: the set of the `w` with `newEdge w ∈ σ`; it is monotone
  in `σ`, so that the patchwork theorem for acyclic matchings applies to its fibres.
* `TopComb.GraphComplexes.eq_map_union_map`: the decomposition.
* `TopComb.GraphComplexes.preconnected_congr`: connectedness does not change if edges are added
  whose ends are already connected.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace TopComb.GraphComplexes

universe u

variable {V W : Type u}

/-! ### Adjacency in the graph of a set of potential edges -/

theorem graphOfEdges_adj {S : Set (PotentialEdge V)} {x y : V} :
    (graphOfEdges S).Adj x y ↔ ∃ h : x ≠ y, potentialEdge h ∈ S := by
  rw [← SimpleGraph.mem_edgeSet, edgeSet_graphOfEdges]
  constructor
  · rintro ⟨e, he, h⟩
    have hxy : x ≠ y := by
      rintro rfl
      exact e.2 (h ▸ Sym2.mk_isDiag_iff.2 rfl)
    exact ⟨hxy, (Subtype.ext h : e = potentialEdge hxy) ▸ he⟩
  · rintro ⟨h, he⟩
    exact ⟨_, he, rfl⟩

theorem graphOfEdges_adj_of_ne {S : Set (PotentialEdge V)} {x y : V} (h : x ≠ y) :
    (graphOfEdges S).Adj x y ↔ potentialEdge h ∈ S :=
  graphOfEdges_adj.trans ⟨fun ⟨_, h⟩ => h, fun h' => ⟨h, h'⟩⟩

/-- An edge as a set with two elements. -/
theorem exists_eq_potentialEdge (e : PotentialEdge V) :
    ∃ (x y : V) (h : x ≠ y), e = potentialEdge h := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ x y => exact ⟨x, y, fun h => he (Sym2.mk_isDiag_iff.2 h), rfl⟩

theorem potentialEdge_eq_iff {x y x' y' : V} (h : x ≠ y) (h' : x' ≠ y') :
    potentialEdge h = potentialEdge h' ↔ x = x' ∧ y = y' ∨ x = y' ∧ y = x' :=
  Subtype.ext_iff.trans Sym2.eq_iff

/-- A map of the vertices that sends neighbours to connected vertices sends connected vertices to
connected vertices. -/
theorem reachable_map_of_adj {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (h : ∀ x y, G.Adj x y → H.Reachable (f x) (f y)) {x y : V} (hxy : G.Reachable x y) :
    H.Reachable (f x) (f y) := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact .rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

/-- If the ends of each edge of `H` are connected in `G`, and `G` is a subgraph of `H`, then the two
graphs have the same connected components. -/
theorem reachable_congr {G H : SimpleGraph V} (hGH : G ≤ H)
    (h : ∀ x y, H.Adj x y → G.Reachable x y) {x y : V} : H.Reachable x y ↔ G.Reachable x y :=
  ⟨reachable_map_of_adj id h, fun h => h.mono hGH⟩

/-- Adding edges whose ends are connected does not change whether a graph is connected. -/
theorem preconnected_congr {G H : SimpleGraph V} (hGH : G ≤ H)
    (h : ∀ x y, H.Adj x y → G.Reachable x y) : H.Preconnected ↔ G.Preconnected :=
  forall₂_congr fun _ _ => reachable_congr hGH h

/-- Let `G` be a subgraph of `H`, such that all edges of `H` that are not in `G` join `x` and `y`.
If `x` and `y` are neighbours of `z` in `G`, then `G` is connected if and only if `H` is. The same
holds after the removal of the vertices outside of a set `s` that contains `z`. -/
theorem preconnected_induce_congr {G H : SimpleGraph V} {x y z : V} (hGH : G ≤ H)
    (h : ∀ a b, H.Adj a b → G.Adj a b ∨ s(a, b) = s(x, y)) (hx : G.Adj z x) (hy : G.Adj z y)
    {s : Set V} (hz : z ∈ s) : (H.induce s).Preconnected ↔ (G.induce s).Preconnected := by
  refine preconnected_congr (fun a b hab => hGH hab) ?_
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
  have hz' : ∀ c (hc : c ∈ s), G.Adj z c → (G.induce s).Reachable ⟨c, hc⟩ ⟨z, hz⟩ :=
    fun c hc h => SimpleGraph.Adj.reachable (G := G.induce s) h.symm
  rcases h a b hab with h | h
  · exact SimpleGraph.Adj.reachable (G := G.induce s) h
  · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hz' _ ha hx).trans (hz' _ hb hy).symm
    · exact (hz' _ ha hy).trans (hz' _ hb hx).symm

/-- The version of `preconnected_induce_congr` without removal of vertices. -/
theorem preconnected_congr_of_adj {G H : SimpleGraph V} {x y z : V} (hGH : G ≤ H)
    (h : ∀ a b, H.Adj a b → G.Adj a b ∨ s(a, b) = s(x, y)) (hx : G.Adj z x) (hy : G.Adj z y) :
    H.Preconnected ↔ G.Preconnected := by
  refine preconnected_congr hGH fun a b hab => ?_
  rcases h a b hab with h | h
  · exact h.reachable
  · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx.symm.reachable.trans hy.reachable
    · exact hy.symm.reachable.trans hx.reachable

/-- Adding or removing the edge between `x` and `y` does not change a statement `P` about graphs if
adding this edge does not change it for graphs in which `x` and `y` are neighbours of `z`. -/
theorem toggle_iff [DecidableEq (PotentialEdge V)] {σ : Finset (PotentialEdge V)} {x y z : V}
    (hxy : x ≠ y) (hx : (graphOfEdges (σ : Set (PotentialEdge V))).Adj z x)
    (hy : (graphOfEdges (σ : Set (PotentialEdge V))).Adj z y) {P : SimpleGraph V → Prop}
    (hP : ∀ G H : SimpleGraph V, G ≤ H → (∀ a b, H.Adj a b → G.Adj a b ∨ s(a, b) = s(x, y)) →
      G.Adj z x → G.Adj z y → (P H ↔ P G)) :
    (P (graphOfEdges (insert (potentialEdge hxy) σ : Finset _)) ↔ P (graphOfEdges (σ : Set _))) ∧
      (P (graphOfEdges (σ.erase (potentialEdge hxy) : Finset _)) ↔
        P (graphOfEdges (σ : Set _))) := by
  obtain ⟨hzx, hx⟩ := graphOfEdges_adj.1 hx
  obtain ⟨hzy, hy⟩ := graphOfEdges_adj.1 hy
  have hx' : (graphOfEdges (σ.erase (potentialEdge hxy) : Set (PotentialEdge V))).Adj z x := by
    refine graphOfEdges_adj.2 ⟨hzx, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => ?_, hx⟩)⟩
    rcases (potentialEdge_eq_iff _ _).1 h with ⟨h, -⟩ | ⟨h, -⟩
    exacts [hzx h, hzy h]
  have hy' : (graphOfEdges (σ.erase (potentialEdge hxy) : Set (PotentialEdge V))).Adj z y := by
    refine graphOfEdges_adj.2 ⟨hzy, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => ?_, hy⟩)⟩
    rcases (potentialEdge_eq_iff _ _).1 h with ⟨h, -⟩ | ⟨h, -⟩
    exacts [hzx h, hzy h]
  have key : ∀ τ : Finset (PotentialEdge V), τ ⊆ insert (potentialEdge hxy) σ → ∀ a b,
      (graphOfEdges (τ : Set (PotentialEdge V))).Adj a b →
        (graphOfEdges (σ.erase (potentialEdge hxy) : Set (PotentialEdge V))).Adj a b ∨
          s(a, b) = s(x, y) := by
    intro τ hτ a b hab
    obtain ⟨hne, hab⟩ := graphOfEdges_adj.1 hab
    by_cases h : potentialEdge hne = potentialEdge hxy
    · exact .inr (congrArg Subtype.val h)
    · exact .inl (graphOfEdges_adj.2 ⟨hne, Finset.mem_coe.2 (Finset.mem_erase.2
        ⟨h, Finset.mem_of_mem_insert_of_ne (hτ hab) h⟩)⟩)
  have h₁ := hP _ _ (graphOfEdges_mono (Finset.coe_subset.2 ((Finset.erase_subset
    (potentialEdge hxy) σ).trans (Finset.subset_insert _ _)))) (key _ subset_rfl) hx' hy'
  have h₂ := hP _ _ (graphOfEdges_mono (Finset.coe_subset.2 (Finset.erase_subset
    (potentialEdge hxy) σ))) (key _ (Finset.subset_insert _ _)) hx' hy'
  exact ⟨h₁.trans h₂.symm, h₂.symm⟩

/-! ### New and old edges -/

/-- The potential edge from the new vertex `none` to `some w`. -/
def newEdge : W ↪ PotentialEdge (Option W) where
  toFun w := potentialEdge (Option.some_ne_none w).symm
  inj' w w' h := by
    rcases (potentialEdge_eq_iff _ _).1 h with ⟨-, h⟩ | ⟨h, -⟩
    · exact Option.some_injective _ h
    · exact (Option.some_ne_none _ h.symm).elim

/-- A potential edge of `W` as a potential edge of `Option W`. -/
def oldEdge : PotentialEdge W ↪ PotentialEdge (Option W) where
  toFun e := ⟨Sym2.map some e.1, fun h =>
    e.2 ((Sym2.isDiag_map (Option.some_injective W)).1 h)⟩
  inj' _ _ h := Subtype.ext (Sym2.map.injective (Option.some_injective W) (congrArg Subtype.val h))

theorem oldEdge_potentialEdge {x y : W} (h : x ≠ y) :
    oldEdge (potentialEdge h) = potentialEdge ((Option.some_injective W).ne h) := rfl

theorem oldEdge_ne_newEdge (e : PotentialEdge W) (w : W) : oldEdge e ≠ newEdge w := by
  obtain ⟨x, y, h, rfl⟩ := exists_eq_potentialEdge e
  intro he
  rcases (potentialEdge_eq_iff ((Option.some_injective W).ne h)
    (Option.some_ne_none w).symm).1 he with ⟨h, -⟩ | ⟨-, h⟩ <;> exact Option.some_ne_none _ h

theorem eq_newEdge_or_eq_oldEdge (e : PotentialEdge (Option W)) :
    (∃ w, newEdge w = e) ∨ ∃ e', oldEdge e' = e := by
  obtain ⟨x, y, h, rfl⟩ := exists_eq_potentialEdge e
  cases x with
  | none =>
    cases y with
    | none => exact (h rfl).elim
    | some y => exact .inl ⟨y, rfl⟩
  | some x =>
    cases y with
    | none =>
      exact .inl ⟨x, (potentialEdge_eq_iff (Option.some_ne_none x).symm h).2 (.inr ⟨rfl, rfl⟩)⟩
    | some y => exact .inr ⟨potentialEdge fun e => h (congrArg some e), rfl⟩

/-- The set of the neighbours of the new vertex. -/
noncomputable def newNeighbors : Finset (PotentialEdge (Option W)) →o Finset W where
  toFun σ := σ.preimage newEdge newEdge.injective.injOn
  monotone' _ _ h _ hw := Finset.mem_preimage.2 (h (Finset.mem_preimage.1 hw))

@[simp]
theorem mem_newNeighbors {σ : Finset (PotentialEdge (Option W))} {w : W} :
    w ∈ newNeighbors σ ↔ newEdge w ∈ σ :=
  Finset.mem_preimage (hf := newEdge.injective.injOn)

/-- The set of the edges between old vertices. -/
noncomputable def oldEdges : Finset (PotentialEdge (Option W)) →o Finset (PotentialEdge W) where
  toFun σ := σ.preimage oldEdge oldEdge.injective.injOn
  monotone' _ _ h _ hw := Finset.mem_preimage.2 (h (Finset.mem_preimage.1 hw))

@[simp]
theorem mem_oldEdges {σ : Finset (PotentialEdge (Option W))} {e : PotentialEdge W} :
    e ∈ oldEdges σ ↔ oldEdge e ∈ σ :=
  Finset.mem_preimage (hf := oldEdge.injective.injOn)

section Decomposition

variable [DecidableEq (PotentialEdge (Option W))]

theorem eq_map_union_map (σ : Finset (PotentialEdge (Option W))) :
    (newNeighbors σ).map newEdge ∪ (oldEdges σ).map oldEdge = σ := by
  ext e
  simp only [Finset.mem_union, Finset.mem_map, mem_newNeighbors, mem_oldEdges]
  constructor
  · rintro (⟨w, hw, rfl⟩ | ⟨e', he', rfl⟩) <;> assumption
  · intro he
    rcases eq_newEdge_or_eq_oldEdge e with ⟨w, rfl⟩ | ⟨e', rfl⟩
    · exact .inl ⟨w, he, rfl⟩
    · exact .inr ⟨e', he, rfl⟩

@[simp]
theorem newNeighbors_map_union_map (N : Finset W) (τ : Finset (PotentialEdge W)) :
    newNeighbors (N.map newEdge ∪ τ.map oldEdge) = N := by
  ext w
  simp only [mem_newNeighbors, Finset.mem_union, Finset.mem_map']
  refine or_iff_left ?_
  rintro h
  obtain ⟨e, -, h⟩ := Finset.mem_map.1 h
  exact oldEdge_ne_newEdge _ _ h

@[simp]
theorem oldEdges_map_union_map (N : Finset W) (τ : Finset (PotentialEdge W)) :
    oldEdges (N.map newEdge ∪ τ.map oldEdge) = τ := by
  ext e
  simp only [mem_oldEdges, Finset.mem_union, Finset.mem_map']
  refine or_iff_right ?_
  rintro h
  obtain ⟨w, -, h⟩ := Finset.mem_map.1 h
  exact oldEdge_ne_newEdge _ _ h.symm

theorem card_map_union_map (N : Finset W) (τ : Finset (PotentialEdge W)) :
    (N.map newEdge ∪ τ.map oldEdge).card = N.card + τ.card := by
  rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro e he he'
  obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 he
  obtain ⟨e', -, h⟩ := Finset.mem_map.1 he'
  exact oldEdge_ne_newEdge _ _ h

/-- The sets with a given set `N` of neighbours of the new vertex. -/
theorem image_eq_fiber (N : Finset W) (𝓕 : Set (Finset (PotentialEdge W))) :
    (fun τ => N.map newEdge ∪ τ.map oldEdge) '' 𝓕 =
      {σ | newNeighbors σ = N ∧ oldEdges σ ∈ 𝓕} := by
  ext σ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨newNeighbors_map_union_map N τ, by rwa [oldEdges_map_union_map]⟩
  · rintro ⟨rfl, h⟩
    exact ⟨_, h, eq_map_union_map σ⟩

end Decomposition

/-! ### The graph of a set of edges of `Option W` -/

variable {σ : Finset (PotentialEdge (Option W))}

theorem adj_none_some {w : W} :
    (graphOfEdges (σ : Set (PotentialEdge (Option W)))).Adj none (some w) ↔ w ∈ newNeighbors σ :=
  (graphOfEdges_adj_of_ne (Option.some_ne_none w).symm).trans mem_newNeighbors.symm

theorem adj_some_some {x y : W} :
    (graphOfEdges (σ : Set (PotentialEdge (Option W)))).Adj (some x) (some y) ↔
      (graphOfEdges (oldEdges σ : Set (PotentialEdge W))).Adj x y := by
  rw [graphOfEdges_adj, graphOfEdges_adj]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨fun e => h (e ▸ rfl), mem_oldEdges.2 h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨(Option.some_injective W).ne h, mem_oldEdges.1 h'⟩

end TopComb.GraphComplexes
