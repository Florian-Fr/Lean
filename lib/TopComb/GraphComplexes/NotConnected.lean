module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import TopComb.GraphComplexes.Disconnected

/-!
# Complexes of graphs that are not `k`-connected

A graph is `k`-connected if it has more than `k` vertices and stays connected after the removal of
fewer than `k` vertices (`SimpleGraph.IsVertexConnected`). The graphs on a finite set `V` that are
not `k`-connected are closed under the removal of edges, so they form a simplicial complex.

* `TopComb.GraphComplexes.notConnectedGraphs V k`, `TopComb.GraphComplexes.notConnectedComplex V k`:
  the property and its complex.
* `TopComb.GraphComplexes.notConnectedGraphs_one`: for `k = 1` these are the disconnected graphs.
* `TopComb.GraphComplexes.isVertexConnected_two_iff_forall_induce`: a graph with at least three
  vertices is 2-connected if and only if it is connected after the removal of any vertex.
* `TopComb.GraphComplexes.hasCriticalGraphs_notConnectedGraphs_two`: for `n ≥ 3` vertices there is
  an acyclic matching of the graphs that are not 2-connected with `(n - 2)!` critical graphs, all
  with `2n - 4` edges.
* `TopComb.GraphComplexes.nonempty_homotopyEquiv_notConnectedComplex_two`: **the complex of graphs
  that are not 2-connected is homotopy equivalent to a wedge of `(n - 2)!` spheres of dimension
  `2n - 5`** (Babson, Björner, Linusson, Shareshian and Welker; V. Turchin for the homology).

## The matching

Fix a vertex `v`, and let `N` be the set of its neighbours. Consider the graphs that are not
2-connected and have a given set `N`.

* If `N` consists of all other vertices, then the graph without `v` is disconnected. The critical
  graphs are the cones with apex `v` over the critical disconnected graphs on the other vertices.
* If `N` has at most one element, no graph is 2-connected, and an edge between two other vertices
  can be added or removed.
* Otherwise fix a vertex `w ≠ v` outside of `N`. If the removal of some vertex `c ≠ v` leaves a
  disconnected graph, the edge between two fixed elements of `N` can be added or removed. In the
  other case let `S ⊆ N` be the set of the vertices in `N` that can be reached from `w` by a path
  without other vertices in `N ∪ {v}`. The set `S` has at least two elements, and the edge between
  two of them can be added or removed: the result does not depend on it, since these vertices are
  connected both through `v` and by paths that do not contain `v`.

The set `S` is monotone in the graph, so the patchwork theorem applies. The published proof uses
the same pairs of the last case, for a filtration by the largest neighbour of `v`, and the fibre
lemma of Quillen.

## References

* E. Babson, A. Björner, S. Linusson, J. Shareshian, V. Welker, *Complexes of not i-connected
  graphs*, arXiv:math/9705219: Theorem 3.1.
* J. Shareshian, *Discrete Morse theory for complexes of 2-connected graphs* (2001).
-/

@[expose] public section

open PreAbstractSimplicialComplex
open scoped ContinuousMap Nat

namespace TopComb.GraphComplexes

universe u

variable {V W : Type u}

/-! ### The property -/

variable (V) in
/-- The set of the graphs on `V` that are not `k`-connected. -/
def notConnectedGraphs (k : ℕ∞) : Set (SimpleGraph V) := {G | ¬ G.IsVertexConnected k}

theorem mem_notConnectedGraphs {k : ℕ∞} {G : SimpleGraph V} :
    G ∈ notConnectedGraphs V k ↔ ¬ G.IsVertexConnected k := Iff.rfl

theorem isLowerSet_notConnectedGraphs (k : ℕ∞) : IsLowerSet (notConnectedGraphs V k) :=
  fun _ _ h hG h' => hG (h'.mono h)

theorem mem_notConnectedGraphs_iff_of_iso {k : ℕ∞} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : H ∈ notConnectedGraphs W k ↔ G ∈ notConnectedGraphs V k :=
  not_congr e.isVertexConnected_iff

theorem isGraphProperty_notConnectedGraphs (k : ℕ∞) : IsGraphProperty (notConnectedGraphs V k) :=
  fun _ _ ⟨e⟩ h => (mem_notConnectedGraphs_iff_of_iso e).2 h

/-- More connected graphs are fewer: the complexes increase with `k`. -/
theorem notConnectedGraphs_mono {k l : ℕ∞} (h : k ≤ l) :
    notConnectedGraphs V k ⊆ notConnectedGraphs V l :=
  fun _ hG h' => hG (h'.anti h)

variable (V) in
/-- **The complex of the graphs that are not `k`-connected**, with the potential edges as points. -/
def notConnectedComplex (k : ℕ∞) : PreAbstractSimplicialComplex (PotentialEdge V) :=
  graphPropertyComplex (notConnectedGraphs V k) (isLowerSet_notConnectedGraphs k)

theorem notConnectedGraphs_one [Nontrivial V] :
    notConnectedGraphs V 1 = disconnectedGraphs V := by
  ext G
  rw [mem_notConnectedGraphs, mem_disconnectedGraphs, SimpleGraph.isVertexConnected_one,
    SimpleGraph.connected_iff]
  exact not_congr ⟨fun h => h.1.1, fun h => ⟨⟨h, inferInstance⟩, inferInstance⟩⟩

/-- For `k = 1` the complex is the complex of disconnected graphs. -/
theorem notConnectedComplex_one [Nontrivial V] :
    notConnectedComplex V 1 = disconnectedComplex V :=
  SetLike.ext fun σ => and_congr_right' (iff_of_eq
    (congrArg (graphOfEdges (σ : Set (PotentialEdge V)) ∈ ·) notConnectedGraphs_one))

/-! ### Connectedness after the removal of one vertex -/

/-- A set of vertices that is closed under adjacency contains with a vertex its component. -/
theorem mem_of_reachable {G : SimpleGraph V} {T : Set V} (h : ∀ a ∈ T, ∀ b, G.Adj a b → b ∈ T)
    {a b : V} (hab : G.Reachable a b) (ha : a ∈ T) : b ∈ T := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => exact ha
  | cons hadj _ ih => exact ih (h _ ha _ hadj)

/-- A graph with at least three vertices is 2-connected if and only if it is connected after the
removal of any vertex. -/
theorem isVertexConnected_two_iff_forall_induce [Finite V] (hV : 3 ≤ Nat.card V)
    {G : SimpleGraph V} :
    G.IsVertexConnected 2 ↔ ∀ c : V, (G.induce {c}ᶜ).Preconnected := by
  have hcard : (2 : ℕ∞) + 1 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast hV
  rw [SimpleGraph.isVertexConnected_iff, and_iff_right hcard]
  constructor
  · exact fun h c => h (by rw [Set.encard_singleton]; norm_num)
  · intro h s hs
    have hs' : s.encard ≤ 1 := Order.le_of_lt_add_one (by simpa [one_add_one_eq_two] using hs)
    rcases Set.encard_le_one_iff_eq.1 hs' with rfl | ⟨c, rfl⟩
    · rintro ⟨a, ha⟩ ⟨b, hb⟩
      obtain ⟨c, hc⟩ : ∃ c, c ∉ ({a, b} : Set V) := by
        by_contra! hall
        have h₁ : Nat.card V ≤ 2 := by
          rw [← Set.ncard_univ, ← Set.eq_univ_of_forall hall]
          exact (Set.ncard_insert_le _ _).trans (by simp)
        omega
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
      exact reachable_map_of_adj (H := G.induce ∅ᶜ)
        (fun x : ({c}ᶜ : Set V) => ⟨x.1, id⟩)
        (fun x y hxy => SimpleGraph.Adj.reachable (G := G.induce ∅ᶜ) hxy)
        (h c ⟨a, Ne.symm hc.1⟩ ⟨b, Ne.symm hc.2⟩)
    · exact h c

section Option

variable {σ : Finset (PotentialEdge (Option W))}

/-- Removing the new vertex leaves the graph of the old edges. -/
theorem comap_some_graphOfEdges (σ : Finset (PotentialEdge (Option W))) :
    (graphOfEdges (σ : Set (PotentialEdge (Option W)))).comap some =
      graphOfEdges (oldEdges σ : Set (PotentialEdge W)) := by
  ext x y
  exact adj_some_some

theorem preconnected_induce_compl_none {G : SimpleGraph (Option W)} :
    (G.induce {none}ᶜ).Preconnected ↔ (G.comap some).Preconnected := by
  constructor
  · intro h a b
    have h' := reachable_map_of_adj (H := G.comap some)
      (fun x : ({none}ᶜ : Set (Option W)) => x.1.get (Option.isSome_iff_ne_none.2 x.2))
      (fun x y hxy => SimpleGraph.Adj.reachable (by
        rw [SimpleGraph.comap_adj, Option.some_get, Option.some_get]
        exact hxy))
      (h ⟨some a, Option.some_ne_none a⟩ ⟨some b, Option.some_ne_none b⟩)
    exact h'
  · rintro h ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 ha
    obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.1 hb
    exact reachable_map_of_adj (H := G.induce {none}ᶜ)
      (fun x : W => ⟨some x, Option.some_ne_none x⟩)
      (fun x y hxy => SimpleGraph.Adj.reachable (G := G.induce {none}ᶜ) hxy) (h a b)

/-- The graph `G` has a cut vertex different from the new vertex `none`. -/
def HasOldCutVertex (G : SimpleGraph (Option W)) : Prop :=
  ∃ c : W, ¬ (G.induce {some c}ᶜ).Preconnected

theorem HasOldCutVertex.mono {G H : SimpleGraph (Option W)} (h : G ≤ H) :
    HasOldCutVertex H → HasOldCutVertex G := fun ⟨c, hc⟩ =>
  ⟨c, fun h' => hc (h'.mono fun _ _ hab => h hab)⟩

/-- A graph on `Option W` is not 2-connected if and only if it has a cut vertex in `W`, or the graph
without the new vertex is disconnected. -/
theorem mem_notConnectedGraphs_two_iff [Finite W] (hW : 2 ≤ Nat.card W)
    {G : SimpleGraph (Option W)} : G ∈ notConnectedGraphs (Option W) 2 ↔
      HasOldCutVertex G ∨ ¬ (G.comap some).Preconnected := by
  rw [mem_notConnectedGraphs, isVertexConnected_two_iff_forall_induce (by
    rw [Finite.card_option]; omega), Option.forall, preconnected_induce_compl_none, not_and_or,
    not_forall, or_comm]
  exact Iff.rfl

/-- If the new vertex has at most one neighbour, the graph has a cut vertex in `W`. -/
theorem hasOldCutVertex_of_subset [Nontrivial W] {x : W} (h : newNeighbors σ ⊆ {x}) :
    HasOldCutVertex (graphOfEdges (σ : Set (PotentialEdge (Option W)))) := by
  refine ⟨x, fun hσ => ?_⟩
  obtain ⟨y, hy⟩ := exists_ne x
  have h' := mem_of_reachable (T := {a | a.1 = none}) ?_
    (hσ ⟨none, (Option.some_ne_none x).symm⟩ ⟨some y, fun h => hy (Option.some_injective _ h)⟩) rfl
  · exact Option.some_ne_none y h'
  · rintro ⟨a, ha⟩ rfl ⟨b, hb⟩ hab
    cases b with
    | none => rfl
    | some b =>
      exact (hb (congrArg some (Finset.mem_singleton.1 (h (adj_none_some.1 hab))))).elim

/-- If the new vertex is a neighbour of all other vertices, the graph has no cut vertex in `W`. -/
theorem not_hasOldCutVertex_of_eq_univ [Fintype W] (h : newNeighbors σ = Finset.univ) :
    ¬ HasOldCutVertex (graphOfEdges (σ : Set (PotentialEdge (Option W)))) := by
  rintro ⟨c, hc⟩
  have key : ∀ a : ({some c}ᶜ : Set (Option W)),
      ((graphOfEdges (σ : Set (PotentialEdge (Option W)))).induce {some c}ᶜ).Reachable
        ⟨none, (Option.some_ne_none c).symm⟩ a := by
    rintro ⟨a, ha⟩
    cases a with
    | none => exact .rfl
    | some a =>
      refine SimpleGraph.Adj.reachable
        (G := (graphOfEdges (σ : Set (PotentialEdge (Option W)))).induce {some c}ᶜ) ?_
      exact adj_none_some.2 (h ▸ Finset.mem_univ a)
  exact hc fun a b => (key a).symm.trans (key b)

end Option

/-! ### The neighbours that can be reached from a vertex -/

/-- The set of the `x ∈ N` that can be reached from `w` by a path in `H` without other vertices in
`N`. -/
noncomputable def frontNeighbors (N : Finset W) (w : W) (H : SimpleGraph W) : Finset W := by
  classical
  exact {x ∈ N | ∃ u ∉ N, H.Adj u x ∧
    Relation.ReflTransGen (fun a b => a ∉ N ∧ b ∉ N ∧ H.Adj a b) w u}

variable {N : Finset W} {w : W}

theorem mem_frontNeighbors {H : SimpleGraph W} {x : W} : x ∈ frontNeighbors N w H ↔ x ∈ N ∧
    ∃ u ∉ N, H.Adj u x ∧ Relation.ReflTransGen (fun a b => a ∉ N ∧ b ∉ N ∧ H.Adj a b) w u := by
  classical
  rw [frontNeighbors, Finset.mem_filter]

/-- Only the edges with an end outside of `N` matter. -/
theorem frontNeighbors_mono {H K : SimpleGraph W} (h : ∀ a ∉ N, ∀ b, H.Adj a b → K.Adj a b) :
    frontNeighbors N w H ⊆ frontNeighbors N w K := by
  intro x hx
  obtain ⟨hxN, u, hu, hux, hr⟩ := mem_frontNeighbors.1 hx
  exact mem_frontNeighbors.2 ⟨hxN, u, hu, h u hu x hux,
    Relation.ReflTransGen.mono (fun a b hab => ⟨hab.1, hab.2.1, h a hab.1 b hab.2.2⟩) _ _ hr⟩

/-- Any two elements of `frontNeighbors N w H` are connected in `H`. -/
theorem reachable_of_mem_frontNeighbors {H : SimpleGraph W} {x y : W}
    (hx : x ∈ frontNeighbors N w H) (hy : y ∈ frontNeighbors N w H) : H.Reachable x y := by
  have key : ∀ x ∈ frontNeighbors N w H, H.Reachable w x := by
    intro x hx
    obtain ⟨-, u, -, hux, hr⟩ := mem_frontNeighbors.1 hx
    refine SimpleGraph.Reachable.trans ?_ hux.reachable
    clear hux
    induction hr with
    | refl => exact .rfl
    | tail _ h ih => exact ih.trans h.2.2.reachable
  exact (key x hx).symm.trans (key y hy)

/-- If the new vertex has at least two neighbours, `w` is not a neighbour, and there is no cut
vertex in `W`, then `w` is connected with at least two neighbours by paths as above. -/
theorem nontrivial_frontNeighbors {G : SimpleGraph (Option W)}
    (hN : ∀ x, G.Adj none (some x) ↔ x ∈ N) (hne : N.Nonempty) (hw : w ∉ N)
    (hG : ¬ HasOldCutVertex G) : (frontNeighbors N w (G.comap some)).Nontrivial := by
  by_contra hS
  -- the front neighbours are contained in `{c}` with `c ∈ N`
  obtain ⟨c, hcN, hc⟩ : ∃ c ∈ N, ∀ x ∈ frontNeighbors N w (G.comap some), x = c := by
    have hS : (frontNeighbors N w (G.comap some) : Set W).Subsingleton :=
      Set.not_nontrivial_iff.1 hS
    rcases (frontNeighbors N w (G.comap some)).eq_empty_or_nonempty with h | ⟨c, hc⟩
    · obtain ⟨c, hcN⟩ := hne
      exact ⟨c, hcN, by simp [h]⟩
    · exact ⟨c, (mem_frontNeighbors.1 hc).1, fun x hx => hS hx hc⟩
  refine hG ⟨c, fun h => ?_⟩
  let T : Set ({some c}ᶜ : Set (Option W)) := {a | ∃ u ∉ N, a.1 = some u ∧
    Relation.ReflTransGen (fun a b => a ∉ N ∧ b ∉ N ∧ (G.comap some).Adj a b) w u}
  have hwc : some w ∈ ({some c}ᶜ : Set (Option W)) := fun h =>
    hw (Option.some_injective _ (Set.mem_singleton_iff.1 h) ▸ hcN)
  have h' := mem_of_reachable (T := T) ?_
    (h ⟨some w, hwc⟩ ⟨none, (Option.some_ne_none c).symm⟩) ⟨w, hw, rfl, .refl⟩
  · obtain ⟨u, -, h', -⟩ := h'
    exact Option.some_ne_none u h'.symm
  · rintro ⟨a, ha⟩ ⟨u, hu, rfl, hr⟩ ⟨b, hb⟩ hab
    cases b with
    | none => exact (hu ((hN u).1 (SimpleGraph.Adj.symm hab))).elim
    | some b =>
      by_cases hbN : b ∈ N
      · exact (hb (congrArg some (hc b (mem_frontNeighbors.2 ⟨hbN, u, hu, hab, hr⟩)))).elim
      · exact ⟨b, hbN, rfl, hr.tail ⟨hu, hbN, hab⟩⟩

/-! ### The matching -/

/-- The old edges after adding the edge between two old vertices. -/
theorem oldEdges_insert_oldEdge [DecidableEq (PotentialEdge (Option W))]
    [DecidableEq (PotentialEdge W)] (σ : Finset (PotentialEdge (Option W))) (e : PotentialEdge W) :
    oldEdges (insert (oldEdge e) σ) = insert e (oldEdges σ) := by
  ext e'
  simp

/-- The old edges after removing the edge between two old vertices. -/
theorem oldEdges_erase_oldEdge [DecidableEq (PotentialEdge (Option W))]
    [DecidableEq (PotentialEdge W)] (σ : Finset (PotentialEdge (Option W))) (e : PotentialEdge W) :
    oldEdges (σ.erase (oldEdge e)) = (oldEdges σ).erase e := by
  ext e'
  simp

/-- Adding or removing an edge between two elements of `N` does not change `frontNeighbors`. -/
theorem frontNeighbors_congr {H K : SimpleGraph W} (h : ∀ a ∉ N, ∀ b, H.Adj a b ↔ K.Adj a b) :
    frontNeighbors N w H = frontNeighbors N w K :=
  Finset.Subset.antisymm (frontNeighbors_mono fun a ha b => (h a ha b).1)
    (frontNeighbors_mono fun a ha b => (h a ha b).2)

theorem adj_insert_iff [DecidableEq (PotentialEdge W)] {τ : Finset (PotentialEdge W)} {x y a b : W}
    (hxy : x ≠ y) : (graphOfEdges ((insert (potentialEdge hxy) τ : Finset (PotentialEdge W)) :
      Set (PotentialEdge W))).Adj a b ↔
      (graphOfEdges (τ : Set (PotentialEdge W))).Adj a b ∨ s(a, b) = s(x, y) := by
  rw [graphOfEdges_adj, graphOfEdges_adj]
  constructor
  · rintro ⟨h, h'⟩
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 h') with h' | h'
    · exact .inr (congrArg Subtype.val h')
    · exact .inl ⟨h, h'⟩
  · rintro (⟨h, h'⟩ | h)
    · exact ⟨h, Finset.mem_coe.2 (Finset.mem_insert_of_mem h')⟩
    · have hab : a ≠ b := fun e => hxy (Sym2.mk_isDiag_iff.1 (h ▸ Sym2.mk_isDiag_iff.2 e))
      exact ⟨hab, Finset.mem_coe.2 (Finset.mem_insert.2 (.inl (Subtype.ext h)))⟩

/-- Let `x, y ∈ N` be connected with `w` by paths without other vertices in `N`. Adding the edge
between `x` and `y` does not change `frontNeighbors`, nor whether the graph is connected. -/
theorem frontNeighbors_insert [DecidableEq (PotentialEdge W)] {τ : Finset (PotentialEdge W)}
    {x y : W} (hxy : x ≠ y) (hx : x ∈ N) (hy : y ∈ N) :
    frontNeighbors N w (graphOfEdges ((insert (potentialEdge hxy) τ : Finset (PotentialEdge W)) :
      Set (PotentialEdge W))) =
      frontNeighbors N w (graphOfEdges (τ : Set (PotentialEdge W))) := by
  refine frontNeighbors_congr fun a ha b => (adj_insert_iff hxy).trans (or_iff_left fun h => ?_)
  rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [ha hx, ha hy]

theorem preconnected_insert_iff [DecidableEq (PotentialEdge W)] {τ : Finset (PotentialEdge W)}
    {x y : W} (hxy : x ≠ y)
    (hx : x ∈ frontNeighbors N w (graphOfEdges (τ : Set (PotentialEdge W))))
    (hy : y ∈ frontNeighbors N w (graphOfEdges (τ : Set (PotentialEdge W)))) :
    (graphOfEdges ((insert (potentialEdge hxy) τ : Finset (PotentialEdge W)) :
      Set (PotentialEdge W))).Preconnected ↔
      (graphOfEdges (τ : Set (PotentialEdge W))).Preconnected := by
  have h := reachable_of_mem_frontNeighbors hx hy
  refine preconnected_congr (fun a b hab => (adj_insert_iff hxy).2 (.inl hab)) fun a b hab => ?_
  rcases (adj_insert_iff hxy).1 hab with hab | hab
  · exact hab.reachable
  · rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h, h.symm]

/-- The monotone map whose fibres are used for a given set `N` of neighbours of the new vertex: it
is `⊥` for the graphs with a cut vertex in `W`, and `frontNeighbors` for the other graphs. -/
noncomputable def frontMap (N : Finset W) (w : W) :
    Finset (PotentialEdge (Option W)) →o WithBot (Finset W) := by
  classical
  exact
  { toFun := fun σ => if HasOldCutVertex (graphOfEdges (σ : Set (PotentialEdge (Option W)))) then ⊥
      else (frontNeighbors N w (graphOfEdges (oldEdges σ : Set (PotentialEdge W))) :
        WithBot (Finset W))
    monotone' := fun σ τ h => by
      by_cases hσ : HasOldCutVertex (graphOfEdges (σ : Set (PotentialEdge (Option W))))
      · exact (ite_eq_left hσ).trans_le bot_le
      · have hτ := mt (HasOldCutVertex.mono (graphOfEdges_mono (Finset.coe_subset.2 h))) hσ
        simp only [ite_eq_right hσ, ite_eq_right hτ]
        exact WithBot.coe_le_coe.2 (frontNeighbors_mono fun a _ b hab =>
          graphOfEdges_mono (Finset.coe_subset.2 (oldEdges.monotone h)) hab) }

theorem frontMap_eq_bot_iff {σ : Finset (PotentialEdge (Option W))} : frontMap N w σ = ⊥ ↔
    HasOldCutVertex (graphOfEdges (σ : Set (PotentialEdge (Option W)))) := by
  classical
  by_cases h : HasOldCutVertex (graphOfEdges (σ : Set (PotentialEdge (Option W))))
  · exact iff_of_true (ite_eq_left h) h
  · refine iff_of_false (fun h' => ?_) h
    exact WithBot.coe_ne_bot ((ite_eq_right h).symm.trans h')

theorem frontMap_eq_coe_iff {σ : Finset (PotentialEdge (Option W))} {S : Finset W} :
    frontMap N w σ = S ↔ ¬ HasOldCutVertex (graphOfEdges (σ : Set (PotentialEdge (Option W)))) ∧
      frontNeighbors N w (graphOfEdges (oldEdges σ : Set (PotentialEdge W))) = S := by
  classical
  by_cases h : HasOldCutVertex (graphOfEdges (σ : Set (PotentialEdge (Option W))))
  · refine iff_of_false (fun h' => ?_) fun h' => h'.1 h
    exact WithBot.coe_ne_bot (h'.symm.trans (ite_eq_left h))
  · have h' : frontMap N w σ = (frontNeighbors N w (graphOfEdges (oldEdges σ :
        Set (PotentialEdge W))) : WithBot (Finset W)) := ite_eq_right h
    rw [and_iff_right h, h', WithBot.coe_inj]

/-- The new neighbours do not change if an old edge is added. -/
theorem newNeighbors_insert_oldEdge [DecidableEq (PotentialEdge (Option W))]
    (σ : Finset (PotentialEdge (Option W))) (e : PotentialEdge W) :
    newNeighbors (insert (oldEdge e) σ) = newNeighbors σ := by
  ext x
  simp [(oldEdge_ne_newEdge e x).symm]

/-- The new neighbours do not change if an old edge is removed. -/
theorem newNeighbors_erase_oldEdge [DecidableEq (PotentialEdge (Option W))]
    (σ : Finset (PotentialEdge (Option W))) (e : PotentialEdge W) :
    newNeighbors (σ.erase (oldEdge e)) = newNeighbors σ := by
  ext x
  simp [(oldEdge_ne_newEdge e x).symm]

/-- The graphs that are not 2-connected with a given set `N` of neighbours of the new vertex can all
be paired if `N` does not contain all other vertices. -/
theorem hasCriticalSets_of_newNeighbors [Finite W] [Nontrivial W] (hw : w ∉ N) :
    HasCriticalSets {σ | σ ∈ edgeSets (notConnectedGraphs (Option W) 2) ∧ newNeighbors σ = N}
      ∅ := by
  classical
  have hW : 2 ≤ Nat.card W := Finite.one_lt_card
  have hmem : ∀ σ : Finset (PotentialEdge (Option W)),
      σ ∈ edgeSets (notConnectedGraphs (Option W) 2) ↔
        HasOldCutVertex (graphOfEdges (σ : Set (PotentialEdge (Option W)))) ∨
          ¬ (graphOfEdges (oldEdges σ : Set (PotentialEdge W))).Preconnected := fun σ => by
    rw [mem_edgeSets, mem_notConnectedGraphs_two_iff hW, comap_some_graphOfEdges]
  by_cases hN : N.Nontrivial
  swap
  · -- at most one neighbour: toggle any edge between old vertices
    obtain ⟨c, hc⟩ : ∃ c, N ⊆ {c} := by
      rcases N.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
      · exact ⟨w, Finset.empty_subset _⟩
      · exact ⟨c, fun x hx => Finset.mem_singleton.2 (Set.not_nontrivial_iff.1 hN hx hc)⟩
    obtain ⟨x, y, hxy⟩ := exists_pair_ne W
    refine .of_toggle (oldEdge (potentialEdge hxy)) ?_
    rintro σ ⟨-, hσ⟩
    have h₁ := (newNeighbors_insert_oldEdge σ (potentialEdge hxy)).trans hσ
    have h₂ := (newNeighbors_erase_oldEdge σ (potentialEdge hxy)).trans hσ
    exact ⟨⟨(hmem _).2 (.inl (hasOldCutVertex_of_subset (h₁ ▸ hc))), h₁⟩,
      (hmem _).2 (.inl (hasOldCutVertex_of_subset (h₂ ▸ hc))), h₂⟩
  -- the edge between two neighbours of the new vertex does not matter for cut vertices
  have hcut : ∀ {σ : Finset (PotentialEdge (Option W))} {x y : W} (hxy : x ≠ y),
      newNeighbors σ = N → x ∈ N → y ∈ N →
      (HasOldCutVertex (graphOfEdges
          ((insert (oldEdge (potentialEdge hxy)) σ : Finset (PotentialEdge (Option W))) :
            Set (PotentialEdge (Option W)))) ↔
          HasOldCutVertex (graphOfEdges (σ : Set (PotentialEdge (Option W))))) ∧
        (HasOldCutVertex (graphOfEdges
          ((σ.erase (oldEdge (potentialEdge hxy)) : Finset (PotentialEdge (Option W))) :
            Set (PotentialEdge (Option W)))) ↔
          HasOldCutVertex (graphOfEdges (σ : Set (PotentialEdge (Option W))))) := by
    intro σ x y hxy hσ hx hy
    subst hσ
    exact toggle_iff ((Option.some_injective W).ne hxy) (adj_none_some.2 hx) (adj_none_some.2 hy)
      (P := HasOldCutVertex) fun G H hGH h h₁ h₂ => exists_congr fun c =>
        not_congr (preconnected_induce_congr hGH h h₁ h₂ (Option.some_ne_none c).symm)
  refine .patch (frontMap N w) fun q => ?_
  induction q with
  | bot =>
    -- there is a cut vertex in `W`: toggle an edge between two fixed neighbours
    obtain ⟨x, hx, y, hy, hxy⟩ := hN
    refine .of_toggle (oldEdge (potentialEdge hxy)) ?_
    rintro σ ⟨⟨-, hσ⟩, h⟩
    rw [frontMap_eq_bot_iff] at h
    have h' := hcut hxy hσ hx hy
    exact ⟨⟨⟨(hmem _).2 (.inl (h'.1.2 h)), (newNeighbors_insert_oldEdge _ _).trans hσ⟩,
      frontMap_eq_bot_iff.2 (h'.1.2 h)⟩, ⟨(hmem _).2 (.inl (h'.2.2 h)),
        (newNeighbors_erase_oldEdge _ _).trans hσ⟩, frontMap_eq_bot_iff.2 (h'.2.2 h)⟩
  | coe S =>
    by_cases hS : S.Nontrivial
    swap
    · -- the fibre is empty
      refine .of_subset ?_
      rintro σ ⟨⟨-, hσ⟩, h⟩
      obtain ⟨h₁, h₂⟩ := frontMap_eq_coe_iff.1 h
      refine (hS ?_).elim
      rw [← h₂, ← comap_some_graphOfEdges]
      exact nontrivial_frontNeighbors (fun x => hσ ▸ adj_none_some) hN.nonempty hw h₁
    · -- toggle an edge between two of the front neighbours
      obtain ⟨x, hx, y, hy, hxy⟩ := hS
      refine .of_toggle (oldEdge (potentialEdge hxy)) ?_
      rintro σ ⟨⟨hσ', hσ⟩, h⟩
      obtain ⟨h₁, rfl⟩ := frontMap_eq_coe_iff.1 h
      have hxN := (mem_frontNeighbors.1 hx).1
      have hyN := (mem_frontNeighbors.1 hy).1
      have h' := hcut hxy hσ hxN hyN
      have hdis := ((hmem σ).1 hσ').resolve_left h₁
      -- removing the edge
      have hins : insert (potentialEdge hxy) ((oldEdges σ).erase (potentialEdge hxy)) =
          insert (potentialEdge hxy) (oldEdges σ) := Finset.insert_erase_eq_insert
      have hfe : frontNeighbors N w
          (graphOfEdges (((oldEdges σ).erase (potentialEdge hxy) : Finset (PotentialEdge W)) :
            Set (PotentialEdge W))) =
            frontNeighbors N w (graphOfEdges (oldEdges σ : Set (PotentialEdge W))) := by
        rw [← frontNeighbors_insert hxy hxN hyN, hins, frontNeighbors_insert hxy hxN hyN]
      have hpi := preconnected_insert_iff hxy hx hy
      have hpe := preconnected_insert_iff (τ := (oldEdges σ).erase (potentialEdge hxy)) hxy
        (hfe ▸ hx) (hfe ▸ hy)
      rw [hins, hpi] at hpe
      refine ⟨⟨⟨(hmem _).2 (.inr ?_), (newNeighbors_insert_oldEdge _ _).trans hσ⟩,
        frontMap_eq_coe_iff.2 ⟨mt h'.1.1 h₁, ?_⟩⟩, ⟨(hmem _).2 (.inr ?_),
        (newNeighbors_erase_oldEdge _ _).trans hσ⟩, frontMap_eq_coe_iff.2 ⟨mt h'.2.1 h₁, ?_⟩⟩
      · rw [oldEdges_insert_oldEdge]
        exact mt hpi.1 hdis
      · rw [oldEdges_insert_oldEdge, frontNeighbors_insert hxy hxN hyN]
      · rw [oldEdges_erase_oldEdge]
        exact mt hpe.2 hdis
      · rw [oldEdges_erase_oldEdge, hfe]

/-- **The matching on the graphs that are not 2-connected.** On `n = m + 3` vertices there is an
acyclic matching of the graphs that are not 2-connected with `(n - 2)!` critical graphs, all with
`2n - 4` edges. The empty graph takes part in the matching. -/
theorem hasCriticalGraphs_notConnectedGraphs_two {m : ℕ} [Finite V] (hV : Nat.card V = m + 3) :
    HasCriticalGraphs (notConnectedGraphs V 2) (2 * m + 2) (m + 1)! := by
  classical
  suffices h : ∀ (W : Type u) [Finite W], Nat.card W = m + 2 →
      HasCriticalGraphs (notConnectedGraphs (Option W) 2) (2 * m + 2) (m + 1)! by
    let W : Type u := ULift (Fin (m + 2))
    have hW : Nat.card W = m + 2 := by simp [W]
    have hWV : Nat.card (Option W) = Nat.card V := by rw [Finite.card_option, hW, hV]
    exact (h W hW).transfer_of_iso (Finite.card_eq.1 hWV).some fun _ _ ⟨e⟩ =>
      mem_notConnectedGraphs_iff_of_iso e
  intro W _ hW
  have := Fintype.ofFinite W
  have : Nontrivial W := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨C, hC, hC', hcard⟩ := hasCriticalGraphs_disconnectedGraphs m W hW
  let F : Finset (PotentialEdge W) → Finset (PotentialEdge (Option W)) :=
    fun τ => (Finset.univ : Finset W).map newEdge ∪ τ.map oldEdge
  have hF : Function.Injective F := fun τ τ' h =>
    (oldEdges_map_union_map _ τ).symm.trans ((congrArg _ h).trans (oldEdges_map_union_map _ τ'))
  -- the graphs in which the new vertex is a neighbour of all other vertices
  have huniv : F '' edgeSets (disconnectedGraphs W) =
      {σ | σ ∈ edgeSets (notConnectedGraphs (Option W) 2) ∧ newNeighbors σ = Finset.univ} := by
    refine (image_eq_fiber _ _).trans (Set.ext fun σ => ?_)
    change newNeighbors σ = Finset.univ ∧ ¬ (graphOfEdges _).Preconnected ↔ _ ∧ _
    rw [and_comm]
    refine and_congr_left fun h => ?_
    rw [mem_edgeSets, mem_notConnectedGraphs_two_iff (by omega), comap_some_graphOfEdges,
      or_iff_right (not_hasOldCutVertex_of_eq_univ h)]
  refine ⟨C.image F, .patch newNeighbors fun N => ?_, fun σ hσ => ?_, ?_⟩
  · by_cases hN : N = Finset.univ
    · subst hN
      rw [Finset.coe_image, ← huniv]
      refine hC.image oldEdge _ fun e h => ?_
      obtain ⟨w, -, h⟩ := Finset.mem_map.1 h
      exact oldEdge_ne_newEdge _ _ h.symm
    · obtain ⟨w, hw⟩ : ∃ w, w ∉ N := by simpa [Finset.eq_univ_iff_forall] using hN
      refine (hasCriticalSets_of_newNeighbors hw).congr (fun _ => Iff.rfl) ?_
      rintro σ ⟨-, hσ⟩
      refine iff_of_false (fun h => hN ?_) id
      obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h)
      exact hσ.symm.trans (newNeighbors_map_union_map _ _)
  · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hσ
    refine ⟨(huniv.subset ⟨τ, (hC' τ hτ).1, rfl⟩).1, ?_⟩
    change (_ ∪ _ : Finset _).card = _
    rw [card_map_union_map, (hC' τ hτ).2, Finset.card_univ, ← Nat.card_eq_fintype_card, hW]
    omega
  · rw [Finset.card_image_of_injective _ hF, hcard]

/-! ### The homotopy type -/

theorem bot_mem_notConnectedGraphs_two [Nontrivial V] : ⊥ ∈ notConnectedGraphs V 2 :=
  notConnectedGraphs_mono (V := V) (k := 1) (by norm_num)
    ((notConnectedGraphs_one (V := V)).symm.subset bot_mem_disconnectedGraphs)

/-- The complex of the graphs on `n = m + 3` vertices that are not 2-connected has an acyclic
matching with one critical vertex and `(n - 2)!` critical faces of dimension `2n - 5`. -/
theorem hasSphereMatching_notConnectedComplex_two {m : ℕ} [Finite V] (hV : Nat.card V = m + 3) :
    HasSphereMatching (notConnectedComplex V 2) (2 * m + 1) (m + 1)! :=
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  (hasCriticalGraphs_notConnectedGraphs_two hV).hasSphereMatching _
    ⟨_, bot_mem_notConnectedGraphs_two⟩

/-- **The complex of graphs that are not 2-connected** on `n ≥ 3` vertices is homotopy equivalent to
a wedge of `(n - 2)!` spheres of dimension `2n - 5`: Theorem 3.1 of E. Babson, A. Björner,
S. Linusson, J. Shareshian and V. Welker, *Complexes of not i-connected graphs*,
arXiv:math/9705219. -/
theorem nonempty_homotopyEquiv_notConnectedComplex_two {V : Type} [Finite V]
    (hV : 3 ≤ Nat.card V) : Nonempty (Nerve.Poly (notConnectedComplex V 2) ≃ₕ
      TopCat.sphereBouquet (Nat.card V - 2)! (2 * Nat.card V - 5)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hV
  have h := (hasSphereMatching_notConnectedComplex_two hm).nonempty_homotopyEquiv_sphereBouquet
    (Set.toFinite _)
  rwa [hm, show 2 * (m + 3) - 5 = 2 * m + 1 by omega]

end TopComb.GraphComplexes
