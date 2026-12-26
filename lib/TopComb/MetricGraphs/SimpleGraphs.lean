module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TopComb.MetricGraphs.Walks

/-!
# Simple graphs and graphs with loops and multiple edges

* `toSimpleGraph Γ`: the simple graph on the vertices of `Γ`; two different vertices are adjacent if
  they are joined by an edge of `Γ`. If all edges have length `1`, then the distance of vertices is
  the distance `SimpleGraph.edist` of this graph (`vertexEDist_one`).
* `ofSimpleGraph G`: a simple graph as a graph in the sense of `TopComb.Multigraph`.
  `vertexEDist_ofSimpleGraph`: the distance of vertices for any lengths is the infimum of the
  lengths of the walks.
* `isTree_iff_of_isSimple`, `isTree_ofSimpleGraph`: comparison of the two notions of a tree.
-/

@[expose] public section

noncomputable section

open Set
open scoped ENNReal NNReal

namespace TopComb.MetricGraphs

variable {V E : Type*} {Γ : Multigraph V E} {ℓ : E → ℝ≥0} {u v : V}

variable (Γ) in
/-- The **simple graph of a graph**: different vertices are adjacent if they are the ends of an
edge. -/
def toSimpleGraph : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e b, Γ.ends e b = u ∧ Γ.ends e (!b) = v
  symm := ⟨fun _ _ ⟨h, e, b, hu, hv⟩ => ⟨h.symm, e, !b, hv, by simpa using hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem toSimpleGraph_adj :
    (toSimpleGraph Γ).Adj u v ↔ u ≠ v ∧ ∃ e b, Γ.ends e b = u ∧ Γ.ends e (!b) = v := Iff.rfl

/-- A walk in the simple graph gives a walk with the same number of edges, whose edges have the same
ends as the edges of the given walk. -/
theorem exists_isWalk_of_walk (p : (toSimpleGraph Γ).Walk u v) :
    ∃ L, IsWalk Γ u L v ∧ L.length = p.length ∧
      ∀ e b, (e, b) ∈ L → s(Γ.ends e false, Γ.ends e true) ∈ p.edges := by
  induction p with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons h p ih =>
    obtain ⟨L, hL, hlen, hmem⟩ := ih
    obtain ⟨-, e, b, rfl, rfl⟩ := toSimpleGraph_adj.1 h
    refine ⟨(e, b) :: L, ⟨rfl, hL⟩, by simp [hlen], fun e' b' h' => ?_⟩
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
    rcases List.mem_cons.1 h' with h' | h'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      cases b'
      · exact .inl rfl
      · exact .inl Sym2.eq_swap
    · exact .inr (hmem _ _ h')

theorem exists_walk_of_isWalk {L : List (E × Bool)} (h : IsWalk Γ u L v) :
    ∃ p : (toSimpleGraph Γ).Walk u v, p.length ≤ L.length := by
  induction L generalizing u with
  | nil =>
    obtain rfl : u = v := h
    exact ⟨.nil, le_rfl⟩
  | cons q L ih =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨p, hp⟩ := ih h
    by_cases hq : Γ.ends q.1 q.2 = Γ.ends q.1 !q.2
    · exact ⟨p.copy hq.symm rfl, by simpa using hp.trans (Nat.le_succ _)⟩
    · exact ⟨.cons (toSimpleGraph_adj.2 ⟨hq, q.1, q.2, rfl, rfl⟩) p, by simpa using hp⟩

/-- **If all edges have length `1`, then the distance of vertices is the distance in graph theory**,
the smallest number of edges of a walk. -/
theorem vertexEDist_one (u v : V) :
    vertexEDist Γ (fun _ => 1) u v = ((toSimpleGraph Γ).edist u v : ℝ≥0∞) := by
  refine le_antisymm ?_ (le_vertexEDist_iff.2 fun L hL => ?_)
  · by_cases h : (toSimpleGraph Γ).edist u v = ⊤
    · simp [h]
    · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top h
      obtain ⟨L, hL, hlen, -⟩ := exists_isWalk_of_walk p
      refine hL.vertexEDist_le.trans_eq ?_
      rw [walkLength_one, hlen, ← hp]
      simp
  · obtain ⟨p, hp⟩ := exists_walk_of_isWalk hL
    rw [walkLength_one, ENNReal.coe_natCast, ← ENat.toENNReal_coe, ENat.toENNReal_le]
    exact (SimpleGraph.edist_le p).trans (by exact_mod_cast hp)

theorem isConnected_iff_toSimpleGraph : IsConnected Γ ↔ (toSimpleGraph Γ).Connected := by
  constructor
  · intro h
    have := h.nonempty
    refine ⟨fun u v => ?_⟩
    obtain ⟨L, hL⟩ := h.exists_isWalk u v
    exact (exists_walk_of_isWalk hL).choose.reachable
  · intro h
    refine ⟨h.nonempty, fun u v => ?_⟩
    obtain ⟨p⟩ := h.preconnected u v
    obtain ⟨L, hL, -⟩ := exists_isWalk_of_walk p
    exact ⟨L, hL⟩

/-! ### Simple graphs as graphs -/

/-- A simple graph as a graph with the set of its edges. The direction of the edges is chosen. -/
def ofSimpleGraph (G : SimpleGraph V) : Multigraph V G.edgeSet where
  ends e b := if b then (Quot.out e.1).2 else (Quot.out e.1).1

variable {G : SimpleGraph V}

theorem mk_ends_ofSimpleGraph (e : G.edgeSet) (b : Bool) :
    s((ofSimpleGraph G).ends e b, (ofSimpleGraph G).ends e !b) = e.1 := by
  have h : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
  cases b
  · exact h
  · exact Sym2.eq_swap.trans h

/-- Each edge has a direction in which it goes from `u` to `v`. -/
theorem exists_ends_ofSimpleGraph (h : G.Adj u v) : ∃ b,
    (ofSimpleGraph G).ends ⟨s(u, v), h⟩ b = u ∧ (ofSimpleGraph G).ends ⟨s(u, v), h⟩ (!b) = v := by
  have h1 := mk_ends_ofSimpleGraph ⟨s(u, v), h⟩ false
  rcases Sym2.eq_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact ⟨false, h2, h3⟩
  · exact ⟨true, h3, h2⟩

theorem adj_ends_ofSimpleGraph (e : G.edgeSet) (b : Bool) :
    G.Adj ((ofSimpleGraph G).ends e b) ((ofSimpleGraph G).ends e !b) := by
  rw [← SimpleGraph.mem_edgeSet, mk_ends_ofSimpleGraph]
  exact e.2

@[simp] theorem toSimpleGraph_ofSimpleGraph : toSimpleGraph (ofSimpleGraph G) = G := by
  ext u v
  rw [toSimpleGraph_adj]
  constructor
  · rintro ⟨-, e, b, rfl, rfl⟩
    exact adj_ends_ofSimpleGraph e b
  · intro h
    exact ⟨h.ne, _, exists_ends_ofSimpleGraph h⟩

/-- **The distance of vertices of a simple graph with edge lengths** is the infimum of the lengths
of the walks. The lengths are given by a function on the unordered pairs of vertices, whose values
outside the edges do not matter. -/
theorem vertexEDist_ofSimpleGraph (w : Sym2 V → ℝ≥0) (u v : V) :
    vertexEDist (ofSimpleGraph G) (fun e => w e) u v =
      ⨅ p : G.Walk u v, ((p.edges.map w).sum : ℝ≥0∞) := by
  refine le_antisymm (le_iInf fun p => ?_) (le_vertexEDist_iff.2 fun L hL => ?_)
  · suffices ∃ L, IsWalk (ofSimpleGraph G) u L v ∧
        walkLength (fun e : G.edgeSet => w e) L = (p.edges.map w).sum by
      obtain ⟨L, hL, hlen⟩ := this
      exact hlen ▸ hL.vertexEDist_le
    induction p with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons h p ih =>
      obtain ⟨L, hL, hlen⟩ := ih
      obtain ⟨b, hu, hv⟩ := exists_ends_ofSimpleGraph h
      exact ⟨(⟨_, h⟩, b) :: L, ⟨hu, by rw [hv]; exact hL⟩, by simp [hlen]⟩
  · suffices ∃ p : G.Walk u v,
        (p.edges.map w).sum = walkLength (fun e : G.edgeSet => w e) L by
      obtain ⟨p, hp⟩ := this
      exact hp ▸ iInf_le _ p
    induction L generalizing u with
    | nil =>
      obtain rfl : u = v := hL
      exact ⟨.nil, rfl⟩
    | cons q L ih =>
      obtain ⟨rfl, hL⟩ := hL
      obtain ⟨p, hp⟩ := ih _ hL
      refine ⟨.cons (adj_ends_ofSimpleGraph q.1 q.2) p, ?_⟩
      rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, hp, walkLength_cons,
        mk_ends_ofSimpleGraph]

/-- For edges of length `1` the distance of vertices is `SimpleGraph.edist`. -/
theorem vertexEDist_ofSimpleGraph_one (u v : V) :
    vertexEDist (ofSimpleGraph G) (fun _ => 1) u v = (G.edist u v : ℝ≥0∞) := by
  rw [vertexEDist_one, toSimpleGraph_ofSimpleGraph]

/-! ### Trees -/

variable (Γ) in
/-- A graph is **simple** if it has no loops and no two edges have the same ends. -/
structure IsSimple : Prop where
  /-- There are no loops. -/
  ends_ne : ∀ e, Γ.ends e false ≠ Γ.ends e true
  /-- Edges with the same ends are equal. -/
  eq_of_ends : ∀ e e' b, Γ.ends e false = Γ.ends e' b → Γ.ends e true = Γ.ends e' (!b) → e = e'

theorem isSimple_ofSimpleGraph (G : SimpleGraph V) : IsSimple (ofSimpleGraph G) where
  ends_ne e := (adj_ends_ofSimpleGraph e false).ne
  eq_of_ends e e' b h h' := by
    refine Subtype.ext ?_
    rw [← mk_ends_ofSimpleGraph e false, ← mk_ends_ofSimpleGraph e' b, h]
    exact congrArg _ h'

/-- A tree has no loops and no multiple edges. -/
theorem IsTree.isSimple (h : IsTree Γ) : IsSimple Γ where
  ends_ne e he := by
    obtain ⟨b, hb⟩ := h.mem_of_isWalk e [] he
    simp at hb
  eq_of_ends e e' b h1 h2 := by
    obtain ⟨c, hc⟩ := h.mem_of_isWalk e [(e', b)] ⟨h1.symm, h2.symm⟩
    simp only [List.mem_singleton, Prod.mk.injEq] at hc
    exact hc.1

/-- **For a graph without loops and multiple edges the two notions of a tree agree**: it is a tree
if and only if its simple graph is a tree in the sense of Mathlib. -/
theorem isTree_iff_of_isSimple (hΓ : IsSimple Γ) : IsTree Γ ↔ (toSimpleGraph Γ).IsTree := by
  have hadj (e : E) : (toSimpleGraph Γ).Adj (Γ.ends e false) (Γ.ends e true) :=
    toSimpleGraph_adj.2 ⟨hΓ.ends_ne e, e, false, rfl, rfl⟩
  -- A walk gives a walk in the simple graph that uses no other edges.
  have key2 {u v : V} {L : List (E × Bool)} (h : IsWalk Γ u L v) :
      ∃ p : (toSimpleGraph Γ).Walk u v, ∀ e, s(Γ.ends e false, Γ.ends e true) ∈ p.edges →
        ∃ b, (e, b) ∈ L := by
    induction L generalizing u with
    | nil =>
      obtain rfl : u = v := h
      exact ⟨.nil, by simp⟩
    | cons q L ih =>
      obtain ⟨rfl, h⟩ := h
      obtain ⟨p, hp⟩ := ih h
      have hq : (toSimpleGraph Γ).Adj (Γ.ends q.1 q.2) (Γ.ends q.1 !q.2) := by
        obtain ⟨e, _ | _⟩ := q
        · exact hadj e
        · exact (hadj e).symm
      refine ⟨.cons hq p, fun e he => ?_⟩
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with he | he
      · refine ⟨q.2, ?_⟩
        have h1 : e = q.1 := by
          rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hΓ.eq_of_ends _ _ q.2 h1 h2
          · exact hΓ.eq_of_ends _ _ (!q.2) h1 (by simpa using h2)
        rw [h1]
        exact List.mem_cons_self
      · obtain ⟨b, hb⟩ := hp e he
        exact ⟨b, List.mem_cons_of_mem _ hb⟩
  constructor
  · intro h
    refine ⟨isConnected_iff_toSimpleGraph.1 h.toIsConnected,
      SimpleGraph.isAcyclic_iff_forall_adj_isBridge.2 fun u v huv => ?_⟩
    rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
    obtain ⟨-, e, b, rfl, rfl⟩ := toSimpleGraph_adj.1 huv
    intro p
    obtain ⟨L, hL, -, hmem⟩ := exists_isWalk_of_walk p
    cases b
    · obtain ⟨b, hb⟩ := h.mem_of_isWalk e L hL
      exact hmem e b hb
    · obtain ⟨b, hb⟩ := h.mem_of_isWalk e _ hL.reverse
      rw [Sym2.eq_swap]
      exact hmem e _ (mem_reverseWalk.1 hb)
  · intro h
    refine ⟨isConnected_iff_toSimpleGraph.2 h.connected, fun e L hL => ?_⟩
    obtain ⟨p, hp⟩ := key2 hL
    exact hp e (SimpleGraph.isBridge_iff_forall_walk_mem_edges.1
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 h.isAcyclic (hadj e)) p)

@[simp] theorem isTree_ofSimpleGraph : IsTree (ofSimpleGraph G) ↔ G.IsTree := by
  rw [isTree_iff_of_isSimple (isSimple_ofSimpleGraph G), toSimpleGraph_ofSimpleGraph]

@[simp] theorem isConnected_ofSimpleGraph : IsConnected (ofSimpleGraph G) ↔ G.Connected := by
  rw [isConnected_iff_toSimpleGraph, toSimpleGraph_ofSimpleGraph]

theorem isLocallyFinite_ofSimpleGraph [G.LocallyFinite] : IsLocallyFinite (ofSimpleGraph G) := by
  intro v
  refine Set.Finite.of_finite_image (f := fun p => ((ofSimpleGraph G).ends p.1 !p.2 : V))
    ((Set.toFinite (G.neighborSet v)).subset ?_) ?_
  · rintro _ ⟨p, rfl, rfl⟩
    exact adj_ends_ofSimpleGraph p.1 p.2
  · rintro ⟨e, b⟩ (h : _ = _) ⟨e', b'⟩ (h' : _ = _) h2
    have h1 : e = e' := by
      refine Subtype.ext ?_
      rw [← mk_ends_ofSimpleGraph e b, ← mk_ends_ofSimpleGraph e' b', h, h']
      exact congrArg _ h2
    subst h1
    refine Prod.ext rfl ?_
    by_contra hb
    have hb : b' = !b := by simpa using Bool.eq_not_of_ne (Ne.symm hb)
    exact (adj_ends_ofSimpleGraph e b).ne (h.trans (hb ▸ h').symm)

end TopComb.MetricGraphs
