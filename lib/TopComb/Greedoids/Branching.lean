module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import TopComb.Greedoids.BasisComplex

/-!
# Branching greedoids

Let `G` be a graph with a root `a`. The edge sets of the trees in `G` that contain the root are the
feasible sets of a greedoid, the *branching greedoid* of the rooted graph.

* `TopComb.Greedoids.IsBranching G a T S`: `T` and `S` are the sets of edges and vertices of a tree
  that arises from the root by adding edges to new vertices one after the other.
* `TopComb.Greedoids.branching`: the branching greedoid.
* `TopComb.Greedoids.branching_feasible_iff`: **the feasible sets are the edge sets of the trees in
  the graph that contain the root**.
* `TopComb.Greedoids.isInterval_branching`: **branching greedoids are interval greedoids**.
* `TopComb.Greedoids.isKConnected_branching`: **if no set of fewer than `k` vertices separates the
  root from another vertex, the branching greedoid is `k`-connected**; this holds in particular for
  `k`-connected graphs (`TopComb.Greedoids.isKConnected_branching_of_isVertexConnected`).
* `TopComb.Greedoids.branching_isBase_iff`: the bases of the branching greedoid of a connected graph
  are the edge sets of the spanning trees.
* `TopComb.Greedoids.not_isSecondKind_branching`: the basis graph of a branching greedoid has no
  triangles of the second kind.
* `TopComb.Greedoids.isConnBelow_basisComplex_branching`: for a 3-connected graph the basis complex
  of the branching greedoid, whose vertices are the spanning trees, is connected and simply
  connected.

## References

* B. Korte, L. Lovász, R. Schrader, *Greedoids*, Springer, 1991.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Section 6.
-/

@[expose] public section

open Finset

namespace TopComb.Greedoids

open Greedoid

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a : V}

/-- The sets of edges and vertices of the trees that arise from the root `a` by adding edges to new
vertices one after the other. -/
inductive IsBranching (G : SimpleGraph V) (a : V) : Finset (Sym2 V) → Finset V → Prop
  | root : IsBranching G a ∅ {a}
  | step {T : Finset (Sym2 V)} {S : Finset V} {v w : V} (h : IsBranching G a T S) (hv : v ∈ S)
      (hw : w ∉ S) (hvw : G.Adj v w) : IsBranching G a (insert s(v, w) T) (insert w S)

namespace IsBranching

variable {T T' : Finset (Sym2 V)} {S S' : Finset V} {v w : V}

/-- The vertices are the root and the ends of the edges. -/
theorem mem_iff (h : IsBranching G a T S) : w ∈ S ↔ w = a ∨ ∃ e ∈ T, w ∈ e := by
  induction h with
  | root => simp
  | @step T S v u _ hv _ _ ih =>
    rw [mem_insert, ih]
    simp only [mem_insert, exists_eq_or_imp, Sym2.mem_iff]
    constructor
    · rintro (h | h | h)
      exacts [.inr (.inl (.inr h)), .inl h, .inr (.inr h)]
    · rintro (h | (h | h) | h)
      exacts [.inr (.inl h), .inr (ih.1 (h ▸ hv)), .inl h, .inr (.inr h)]

theorem root_mem (h : IsBranching G a T S) : a ∈ S := h.mem_iff.2 (.inl rfl)

theorem mem_of_mem (h : IsBranching G a T S) {e : Sym2 V} (he : e ∈ T) (hw : w ∈ e) : w ∈ S :=
  h.mem_iff.2 (.inr ⟨e, he, hw⟩)

theorem subset (h : IsBranching G a T S) (h' : IsBranching G a T' S') (hT : T ⊆ T') : S ⊆ S' :=
  fun _ hw => h'.mem_iff.2 ((h.mem_iff.1 hw).imp_right fun ⟨e, he, hwe⟩ => ⟨e, hT he, hwe⟩)

theorem unique (h : IsBranching G a T S) (h' : IsBranching G a T S') : S = S' :=
  (h.subset h' Subset.rfl).antisymm (h'.subset h Subset.rfl)

theorem notMem (h : IsBranching G a T S) (hw : w ∉ S) : s(v, w) ∉ T := fun h' =>
  hw (h.mem_of_mem h' (Sym2.mem_mk_right v w))

/-- A tree has one vertex more than edges. -/
theorem card_eq (h : IsBranching G a T S) : S.card = T.card + 1 := by
  induction h with
  | root => simp
  | step h _ hw _ ih => rw [card_insert_of_notMem hw, card_insert_of_notMem (h.notMem hw), ih]

theorem subset_edgeSet (h : IsBranching G a T S) : (T : Set (Sym2 V)) ⊆ G.edgeSet := by
  induction h with
  | root => simp
  | step _ _ _ hvw ih =>
    rw [coe_insert, Set.insert_subset_iff]
    exact ⟨hvw, ih⟩

/-- If the vertices of a tree are not all in a set that contains the root, then an edge of the tree
leaves this set. -/
theorem exists_edge (h : IsBranching G a T S) {R : Finset V} (ha : a ∈ R) (hSR : ¬ S ⊆ R) :
    ∃ v w, s(v, w) ∈ T ∧ v ∈ R ∧ w ∉ R ∧ G.Adj v w := by
  induction h with
  | root => exact absurd (singleton_subset_iff.2 ha) hSR
  | @step T S v w _ hv _ hvw ih =>
    by_cases hS : S ⊆ R
    · exact ⟨v, w, mem_insert_self _ _, hS hv, fun h => hSR (insert_subset h hS), hvw⟩
    · obtain ⟨v', w', h1, h2⟩ := ih hS
      exact ⟨v', w', mem_insert_of_mem h1, h2⟩

/-- If a tree `T` and a tree with one more edge `e` are given, `e` joins a vertex of `T` to a new
vertex. -/
theorem exists_eq_of_insert (h : IsBranching G a T S) {e : Sym2 V} (he : e ∉ T)
    (h' : IsBranching G a (insert e T) S') :
    ∃ v w, e = s(v, w) ∧ v ∈ S ∧ w ∉ S ∧ S' = insert w S ∧ G.Adj v w := by
  have h1 := h.card_eq
  have h2 := h'.card_eq
  rw [card_insert_of_notMem he] at h2
  obtain ⟨v, w, hvw, hv, hw, hadj⟩ := h'.exists_edge h.root_mem fun hS => by
    have := card_le_card hS
    omega
  obtain rfl : s(v, w) = e := (mem_insert.1 hvw).resolve_right (h.notMem hw)
  exact ⟨v, w, rfl, hv, hw, h'.unique (h.step hv hw hadj), hadj⟩

end IsBranching

/-- **The branching greedoid** of a graph with root `a`. The feasible sets are the edge sets of the
trees that contain the root, see `branching_feasible_iff`. -/
def branching (G : SimpleGraph V) (a : V) : Greedoid (Sym2 V) where
  Feasible T := ∃ S, IsBranching G a T S
  feasible_empty := ⟨_, .root⟩
  exists_erase := by
    rintro _ ⟨_, _ | ⟨h, hv, hw, hvw⟩⟩ hne
    · exact absurd rfl hne.ne_empty
    · exact ⟨_, mem_insert_self _ _, _, by rwa [erase_insert (h.notMem hw)]⟩
  exists_insert := by
    rintro T T' ⟨S, h⟩ ⟨S', h'⟩ hlt
    obtain ⟨v, w, hvw, hv, hw, hadj⟩ := h.exists_edge h'.root_mem fun hS => by
      have := card_le_card hS
      rw [h.card_eq, h'.card_eq] at this
      omega
    exact ⟨_, hvw, h'.notMem hw, _, h'.step hv hw hadj⟩

theorem branching_feasible_iff_isBranching {T : Finset (Sym2 V)} :
    (branching G a).Feasible T ↔ ∃ S, IsBranching G a T S := Iff.rfl

/-- **Branching greedoids are interval greedoids.** -/
theorem isInterval_branching : (branching G a).IsInterval := by
  rintro A B C e ⟨S₁, h₁⟩ ⟨S₂, h₂⟩ ⟨S₃, h₃⟩ hAB hBC he ⟨S₁', h₁'⟩ ⟨S₃', h₃'⟩
  obtain ⟨v, w, rfl, hv, hw, -, hadj⟩ :=
    h₁.exists_eq_of_insert (fun h => he (hBC.subset (hAB.subset h))) h₁'
  obtain ⟨v', w', h, hv', hw', -⟩ := h₃.exists_eq_of_insert he h₃'
  have h12 := h₁.subset h₂ hAB.subset
  have h23 := h₂.subset h₃ hBC.subset
  have hww : w ∉ S₃ := by
    rcases Sym2.eq_iff.1 h with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
    · exact hw'
    · exact absurd (h23 (h12 hv)) hw'
  exact ⟨_, h₂.step (h12 hv) (fun h => hww (h23 h)) hadj⟩

/-! ### Trees -/

/-- The edges and vertices of a branching form a connected subgraph. -/
theorem IsBranching.exists_subgraph {T : Finset (Sym2 V)} {S : Finset V}
    (h : IsBranching G a T S) :
    ∃ H : G.Subgraph, H.Connected ∧ H.verts = S ∧ H.edgeSet = T := by
  induction h with
  | root =>
    refine ⟨G.singletonSubgraph a, SimpleGraph.Subgraph.singletonSubgraph_connected, by simp,
      by simp⟩
  | @step T S v w _ hv _ hvw ih =>
    obtain ⟨H, hH, hS, hT⟩ := ih
    refine ⟨H ⊔ G.subgraphOfAdj hvw, SimpleGraph.Subgraph.connected_sup hH.preconnected
      (SimpleGraph.Subgraph.subgraphOfAdj_connected hvw).preconnected ⟨v, by simp [hS, hv]⟩, ?_, ?_⟩
    · rw [SimpleGraph.Subgraph.verts_sup, hS, SimpleGraph.subgraphOfAdj_verts, coe_insert]
      ext x
      have : v ∈ (S : Set V) := hv
      grind
    · rw [SimpleGraph.Subgraph.edgeSet_sup, hT, SimpleGraph.edgeSet_subgraphOfAdj, coe_insert,
        Set.union_comm, Set.singleton_union]

omit [DecidableEq V] in
/-- The number of edges of a subgraph with finite edge set. -/
theorem natCard_edgeSet_coe (H : G.Subgraph) : Nat.card H.coe.edgeSet = H.edgeSet.ncard := by
  rw [← SimpleGraph.Subgraph.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.val_injective), Nat.card_coe_set_eq]

/-- A connected graph with a nonempty proper set of vertices has an edge that leaves the set. -/
theorem exists_adj_of_connected {W : Type*} {H : SimpleGraph W} (hH : H.Preconnected) {R : Set W}
    {u v : W} (hu : u ∈ R) (hv : v ∉ R) : ∃ x y, H.Adj x y ∧ x ∈ R ∧ y ∉ R := by
  obtain ⟨p⟩ := hH u v
  induction p with
  | nil => exact absurd hu hv
  | @cons u x v h p ih =>
    by_cases hx : x ∈ R
    · exact ih hx hv
    · exact ⟨u, x, h, hu, hx⟩

variable [Finite V]

/-- **The feasible sets of the branching greedoid** are the edge sets of the trees in the graph that
contain the root. -/
theorem branching_feasible_iff {T : Finset (Sym2 V)} : (branching G a).Feasible T ↔
    ∃ H : G.Subgraph, a ∈ H.verts ∧ H.coe.IsTree ∧ H.edgeSet = T := by
  constructor
  · rintro ⟨S, h⟩
    obtain ⟨H, hH, hS, hT⟩ := h.exists_subgraph
    refine ⟨H, by rw [hS]; exact h.root_mem, SimpleGraph.isTree_iff_connected_and_card.2
      ⟨SimpleGraph.Subgraph.connected_iff'.1 hH, ?_⟩, hT⟩
    rw [natCard_edgeSet_coe, hT, Set.ncard_coe_finset, Nat.card_coe_set_eq, hS,
      Set.ncard_coe_finset, h.card_eq]
  · rintro ⟨H, ha, hH, hT⟩
    -- a largest branching in the tree
    have hfin : {R : Finset (Sym2 V) | (∃ S, IsBranching G a R S) ∧ R ⊆ T}.Finite :=
      T.powerset.finite_toSet.subset fun R hR => mem_coe.2 (mem_powerset.2 hR.2)
    obtain ⟨R, ⟨⟨S, hR⟩, hRT⟩, hmax⟩ := hfin.exists_maximal ⟨∅, ⟨_, .root⟩, empty_subset _⟩
    have hSH : (S : Set V) ⊆ H.verts := by
      intro w hw
      rcases hR.mem_iff.1 hw with rfl | ⟨e, he, hwe⟩
      · exact ha
      · exact H.mem_verts_of_mem_edge (hT ▸ mem_coe.2 (hRT he)) hwe
    have hHS : H.verts ⊆ S := by
      by_contra hne
      obtain ⟨w, hw, hwS⟩ := Set.not_subset.1 hne
      obtain ⟨x, y, hxy, hx, hy⟩ := exists_adj_of_connected hH.connected.preconnected
        (R := {z | z.1 ∈ S}) (u := ⟨a, ha⟩) (v := ⟨w, hw⟩) hR.root_mem hwS
      have h1 := hR.step hx hy (H.adj_sub hxy)
      have h2 : s(x.1, y.1) ∈ T := by
        rw [← mem_coe, ← hT]
        exact hxy
      have h3 := hmax ⟨⟨_, h1⟩, insert_subset h2 hRT⟩ (subset_insert _ _)
      exact hR.notMem hy (h3 (mem_insert_self _ _))
    have h1 := (SimpleGraph.isTree_iff_connected_and_card.1 hH).2
    rw [natCard_edgeSet_coe, hT, Set.ncard_coe_finset, Nat.card_coe_set_eq,
      hHS.antisymm hSH, Set.ncard_coe_finset, hR.card_eq] at h1
    exact ⟨S, eq_of_subset_of_card_le hRT (by omega) ▸ hR⟩

/-! ### Rank and connectivity -/

omit [Finite V] in
/-- A branching that does not contain all vertices of a connected graph can be enlarged. -/
theorem IsBranching.exists_adj (hG : G.Connected) {T : Finset (Sym2 V)} {S : Finset V}
    (h : IsBranching G a T S) {w : V} (hw : w ∉ S) : ∃ x y, G.Adj x y ∧ x ∈ S ∧ y ∉ S :=
  exists_adj_of_connected (R := (S : Set V)) hG.preconnected h.root_mem hw

omit [Finite V] in
/-- **The bases of the branching greedoid** of a connected graph are the edge sets of the
branchings that contain all vertices. -/
theorem isBase_branching_iff_isBranching [Fintype V] (hG : G.Connected) {T : Finset (Sym2 V)} :
    (branching G a).IsBase T ↔ IsBranching G a T univ := by
  constructor
  · rintro ⟨⟨S, h⟩, hmax⟩
    have hS : S = univ := by
      by_contra hne
      obtain ⟨w, hw⟩ : ∃ w, w ∉ S := by
        by_contra! hall
        exact hne (eq_univ_iff_forall.2 hall)
      obtain ⟨x, y, hxy, hx, hy⟩ := h.exists_adj hG hw
      exact h.notMem hy (hmax ⟨_, h.step hx hy hxy⟩ (subset_insert _ _) (mem_insert_self _ _))
    exact hS ▸ h
  · refine fun h => ⟨⟨_, h⟩, ?_⟩
    rintro T' ⟨S', h'⟩ hT
    refine (eq_of_subset_of_card_le hT ?_).ge
    have := h.card_eq
    have := h'.card_eq
    have := card_le_univ S'
    rw [card_univ] at *
    omega

/-- The rank of the branching greedoid of a connected graph is the number of vertices minus one. -/
theorem rank_branching (hG : G.Connected) : (branching G a).rank + 1 = Nat.card V := by
  have := Fintype.ofFinite V
  obtain ⟨T, hT⟩ := (branching G a).exists_isBase
  have h := ((isBase_branching_iff_isBranching hG).1 hT).card_eq
  rw [← hT.card, ← h, card_univ, Nat.card_eq_fintype_card]

/-- **The bases of the branching greedoid** of a connected graph are the edge sets of the spanning
trees. -/
theorem branching_isBase_iff (hG : G.Connected) {T : Finset (Sym2 V)} :
    (branching G a).IsBase T ↔
      ∃ H : G.Subgraph, H.IsSpanning ∧ H.coe.IsTree ∧ H.edgeSet = T := by
  have hr := rank_branching (a := a) hG
  have key : ∀ H : G.Subgraph, H.coe.IsTree → H.edgeSet = T →
      (H.IsSpanning ↔ T.card = (branching G a).rank) := by
    intro H hH hT
    have h1 := (SimpleGraph.isTree_iff_connected_and_card.1 hH).2
    rw [natCard_edgeSet_coe, hT, Set.ncard_coe_finset, Nat.card_coe_set_eq] at h1
    rw [SimpleGraph.Subgraph.isSpanning_iff, Set.eq_univ_iff_ncard]
    omega
  rw [isBase_iff, branching_feasible_iff]
  constructor
  · rintro ⟨⟨H, _, hH, hT⟩, h⟩
    exact ⟨H, (key H hH hT).2 h, hH, hT⟩
  · rintro ⟨H, hs, hH, hT⟩
    exact ⟨⟨H, hs a, hH, hT⟩, (key H hH hT).1 hs⟩

omit [Finite V] in
/-- Edges from a branching to different new vertices can be added. -/
theorem IsBranching.union {T : Finset (Sym2 V)} {S : Finset V} (h : IsBranching G a T S)
    (N : Finset V) (hN : ∀ w ∈ N, w ∉ S) (f : V → V) (hf : ∀ w ∈ N, f w ∈ S ∧ G.Adj (f w) w) :
    IsBranching G a (T ∪ N.image fun w => s(f w, w)) (S ∪ N) := by
  induction N using Finset.induction_on with
  | empty => simpa using h
  | insert w N hw ih =>
    have ih := ih (fun x hx => hN x (mem_insert_of_mem hx)) fun x hx => hf x (mem_insert_of_mem hx)
    rw [image_insert, union_insert, union_insert]
    refine ih.step (mem_union_left _ (hf w (mem_insert_self _ _)).1) ?_
      (hf w (mem_insert_self _ _)).2
    rw [mem_union, not_or]
    exact ⟨hN w (mem_insert_self _ _), hw⟩

/-- **The connectivity of branching greedoids**: if the root `a` cannot be separated from another
vertex by removing fewer than `k` other vertices, the branching greedoid is `k`-connected. -/
theorem isKConnected_branching {k : ℕ} (hG : ∀ v, G.IsVertexReachable k a v) :
    (branching G a).IsKConnected k := by
  classical
  have := Fintype.ofFinite V
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine fun A hA => ⟨A, hA, Subset.rfl, by simp, fun C h h' => h.antisymm h' ▸ hA⟩
  have hconn : G.Connected := by
    have hr : ∀ v, G.Reachable a v := fun v => by
      obtain ⟨p⟩ := SimpleGraph.isVertexReachable_def.1 (hG v) (s := ∅)
        (by simpa using hk) (Set.notMem_empty _) (Set.notMem_empty _)
      exact ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩
    exact (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨a, hr⟩
  rintro T ⟨S, h⟩
  -- the neighbors of the tree
  let N : Finset V := univ.filter fun w => w ∉ S ∧ ∃ v ∈ S, G.Adj v w
  have hN : ∀ w ∈ N, w ∉ S ∧ ∃ v ∈ S, G.Adj v w := fun w hw => (mem_filter.1 hw).2
  have hNc : min k ((branching G a).rank - T.card) ≤ N.card := by
    by_contra! hlt
    have h1 : N.card < k := hlt.trans_le (min_le_left _ _)
    have h2 : S ∪ N ≠ univ := fun hu => by
      have h3 := card_union_le S N
      rw [hu, card_univ, h.card_eq, ← Nat.card_eq_fintype_card, ← rank_branching (a := a) hconn]
        at h3
      have := hlt.trans_le (min_le_right _ _)
      omega
    obtain ⟨w, hw⟩ : ∃ w, w ∉ S ∪ N := by
      by_contra! hall
      exact h2 (eq_univ_iff_forall.2 hall)
    rw [mem_union, not_or] at hw
    have haN : a ∉ (N : Set V) := fun h' => (hN a h').1 h.root_mem
    have hr := SimpleGraph.isVertexReachable_def.1 (hG w) (s := (N : Set V)) (by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast h1) haN hw.2
    obtain ⟨p⟩ := hr
    have key : ∀ {x y : ((N : Set V)ᶜ : Set V)} (_ : (G.induce (N : Set V)ᶜ).Walk x y),
        x.1 ∈ S → y.1 ∈ S := by
      intro x y p
      induction p with
      | nil => exact id
      | @cons x y z h _ ih =>
        intro hx
        refine ih (by_contra fun hy => y.2 ?_)
        exact mem_filter.2 ⟨mem_univ _, hy, x.1, hx, h⟩
    exact hw.1 (key p h.root_mem)
  obtain ⟨N', hN', hN'c⟩ := exists_subset_card_eq hNc
  choose! f hf using fun w hw => (hN w hw).2
  have hinj : Set.InjOn (fun w => s(f w, w)) N' := by
    intro w hw w' hw' hww
    rcases Sym2.eq_iff.1 hww with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd (h1 ▸ (hf w (hN' hw)).1) (hN w' (hN' hw')).1
  have hdisj : Disjoint (N'.image fun w => s(f w, w)) T := by
    refine disjoint_left.2 fun e he => ?_
    obtain ⟨w, hw, rfl⟩ := mem_image.1 he
    exact h.notMem (hN w (hN' hw)).1
  refine ⟨T ∪ N'.image fun w => s(f w, w), ⟨_, h.union N' (fun w hw => (hN w (hN' hw)).1) f
    fun w hw => hf w (hN' hw)⟩, subset_union_left, ?_, fun C hTC hC => ?_⟩
  · rw [union_sdiff_left, sdiff_eq_self_of_disjoint hdisj, card_image_of_injOn hinj, hN'c]
  · have h1 : C = T ∪ (N'.filter fun w => s(f w, w) ∈ C).image fun w => s(f w, w) := by
      ext e
      simp only [mem_union, mem_image, mem_filter]
      constructor
      · intro he
        rcases mem_union.1 (hC he) with h2 | h2
        · exact .inl h2
        · obtain ⟨w, hw, rfl⟩ := mem_image.1 h2
          exact .inr ⟨w, ⟨hw, he⟩, rfl⟩
      · rintro (h2 | ⟨w, ⟨-, hw⟩, rfl⟩)
        exacts [hTC h2, hw]
    rw [h1]
    exact ⟨_, h.union _ (fun w hw => (hN w (hN' (mem_filter.1 hw).1)).1) f
      fun w hw => hf w (hN' (mem_filter.1 hw).1)⟩

/-- **The branching greedoid of a `k`-connected graph is `k`-connected**, for every root. -/
theorem isKConnected_branching_of_isVertexConnected {k : ℕ} (hG : G.IsVertexConnected k) :
    (branching G a).IsKConnected k :=
  isKConnected_branching fun v => hG.isVertexReachable a v

omit [Finite V] in
/-- Two edges that can be added to a branching together lead to different vertices. -/
theorem IsBranching.ne_of_insert_insert {A : Finset (Sym2 V)} {S S' : Finset V} {v w v' w' : V}
    (h : IsBranching G a A S) (hv : v ∈ S) (hw : w ∉ S) (hv' : v' ∈ S) (hw' : w' ∉ S)
    (hne : s(v, w) ≠ s(v', w')) (h' : IsBranching G a (insert s(v, w) (insert s(v', w') A)) S') :
    w ≠ w' := by
  rintro rfl
  have h1 : S' ⊆ insert w S := by
    intro x hx
    rcases h'.mem_iff.1 hx with rfl | ⟨e, he, hxe⟩
    · exact mem_insert_of_mem h.root_mem
    · rcases mem_insert.1 he with rfl | he
      · rcases Sym2.mem_iff.1 hxe with rfl | rfl
        exacts [mem_insert_of_mem hv, mem_insert_self _ _]
      rcases mem_insert.1 he with rfl | he
      · rcases Sym2.mem_iff.1 hxe with rfl | rfl
        exacts [mem_insert_of_mem hv', mem_insert_self _ _]
      · exact mem_insert_of_mem (h.mem_of_mem he hxe)
  have h2 := card_le_card h1
  rw [card_insert_of_notMem hw, h'.card_eq, h.card_eq, card_insert_of_notMem, card_insert_of_notMem
    (h.notMem hw')] at h2
  · omega
  · rw [mem_insert, not_or]
    exact ⟨hne, h.notMem hw⟩

/-- **The basis graph of a branching greedoid has no triangles of the second kind.** -/
theorem not_isSecondKind_branching {B C D : Base (branching G a)}
    (h₁ : (basisGraph (branching G a)).Adj B C) (h₂ : (basisGraph (branching G a)).Adj C D)
    (h₃ : (basisGraph (branching G a)).Adj D B) : ¬ IsSecondKind B C D := by
  rintro ⟨A, x, y, z, ⟨S, hA⟩, hr, hB, hC, hD⟩
  obtain ⟨hxy, hx, hy⟩ := insert_insert_ne_notMem hB (by rw [B.2.card, hr])
  obtain ⟨hxz, -, hz⟩ := insert_insert_ne_notMem hC (by rw [C.2.card, hr])
  obtain ⟨hyz, -, -⟩ := insert_insert_ne_notMem hD (by rw [D.2.card, hr])
  have hBC : B.1 ∩ C.1 = insert x A := by rw [hB, hC]; ext; simp only [mem_inter, mem_insert]; grind
  have hCD : C.1 ∩ D.1 = insert z A := by rw [hC, hD]; ext; simp only [mem_inter, mem_insert]; grind
  have hDB : D.1 ∩ B.1 = insert y A := by rw [hD, hB]; ext; simp only [mem_inter, mem_insert]; grind
  obtain ⟨S₁, h1⟩ := hBC ▸ h₁.1
  obtain ⟨S₂, h2⟩ := hCD ▸ h₂.1
  obtain ⟨S₃, h3⟩ := hDB ▸ h₃.1
  obtain ⟨v₁, w₁, rfl, hv₁, hw₁, -, e₁⟩ := hA.exists_eq_of_insert hx h1
  obtain ⟨v₂, w₂, rfl, hv₂, hw₂, -, e₂⟩ := hA.exists_eq_of_insert hz h2
  obtain ⟨v₃, w₃, rfl, hv₃, hw₃, -, e₃⟩ := hA.exists_eq_of_insert hy h3
  obtain ⟨_, hB'⟩ := hB ▸ B.2.feasible
  obtain ⟨_, hC'⟩ := hC ▸ C.2.feasible
  obtain ⟨_, hD'⟩ := hD ▸ D.2.feasible
  have n1 := hA.ne_of_insert_insert hv₁ hw₁ hv₃ hw₃ hxy hB'
  have n2 := hA.ne_of_insert_insert hv₁ hw₁ hv₂ hw₂ hxz hC'
  have n3 := hA.ne_of_insert_insert hv₃ hw₃ hv₂ hw₂ hyz hD'
  have key := ((hA.step hv₂ hw₂ e₂).step (mem_insert_of_mem hv₃)
    (by simp [n3, hw₃] : w₃ ∉ insert w₂ S) e₃).step (mem_insert_of_mem (mem_insert_of_mem hv₁))
      (by simp [n1, n2, hw₁] : w₁ ∉ insert w₃ (insert w₂ S)) e₁
  have h4 := card_le_rank (F := branching G a) ⟨_, key⟩
  rw [card_insert_of_notMem (by simp only [mem_insert, not_or]; exact ⟨hxy, hxz, hx⟩),
    card_insert_of_notMem (by simp only [mem_insert, not_or]; exact ⟨hyz, hy⟩),
    card_insert_of_notMem hz] at h4
  omega

/-- **The complex of spanning trees**: if the root cannot be separated from another vertex by
removing
at most two other vertices, the basis complex of the branching greedoid is connected and simply
connected. -/
theorem isConnBelow_basisComplex_branching (hG : ∀ v, G.IsVertexReachable 3 a v) :
    TopologicalSpace.IsConnBelow 2 (TauCeti.AbstractSimplicialComplex.orderComplex
      (BasisCell (branching G a))).Realization :=
  isConnBelow_basisComplex isInterval_branching (isKConnected_branching (k := 3) hG)

end TopComb.Greedoids
