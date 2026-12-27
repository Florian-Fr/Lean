module

public import TopComb.Planar.Minors
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Logic.Equiv.Option

@[expose] public section

/-!
# Delta-Wye transformations of simple graphs

All graphs are simple; parallel edges that arise are merged at once.

* `TopComb.eliminateVertex G v`: **elimination of a vertex**. The vertex `v` is removed and all
  pairs of neighbours of `v` are joined. If `v` has three neighbours this is the **Y-to-Δ
  transformation** at `v`, followed by the parallel reductions; if `v` has two neighbours it is the
  series reduction at `v`; if `v` has at most one neighbour it is the removal of `v`.
* `TopComb.deltaToWye G T`: the **Δ-to-Y transformation** at the triangle `T`. The edges of the
  triangle are removed, and a vertex `none` is added and joined to the three vertices of `T`.
* `TopComb.simpleDeltaToWye G T`: the **simple Δ-to-Y transformation**, the Δ-to-Y transformation
  followed by the series reductions at the vertices of `T` that had degree three. The result is
  described directly: these vertices are omitted, and the vertex `none` is joined to their third
  neighbours and to the other vertices of `T`.

The definitions make sense for all vertices and all finite sets `T`. Relations between them:

* `TopComb.eliminateVertexDeltaToWyeIso`, `TopComb.deltaToWyeEliminateVertexIso`: the elimination of
  the vertex `none` is inverse to the Δ-to-Y transformation, and conversely if no two neighbours of
  the eliminated vertex are adjacent.
* `TopComb.simpleDeltaToWye_adj_iff`: two remaining vertices are adjacent in `simpleDeltaToWye G T`
  if and only if they are adjacent in `deltaToWye G T` or have there a common neighbour among the
  omitted vertices. This is the result of the elimination of the omitted vertices, no two of which
  are adjacent.
* `TopComb.isMinorOf_simpleDeltaToWye`: the simple Δ-to-Y transformation gives a minor of the
  Δ-to-Y transformation; `TopComb.isMinorOf_eliminateVertex`: the elimination of a vertex with at
  most two neighbours gives a minor of the graph.

These transformations are used in Section 4.1 of G. M. Ziegler, *Lectures on Polytopes*, for graphs
with parallel edges, and in K. Truemper, *On the delta-wye reduction for planar graphs*, J. Graph
Theory 13 (1989).
-/

open Set

namespace TopComb

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-! ### Elimination of a vertex -/

/-- **Elimination of the vertex `v`**: the vertex `v` is removed and its neighbours are joined
pairwise. For a vertex of degree three this is the Y-to-Δ transformation with omission of parallel
edges, for a vertex of degree two the series reduction, for a vertex of smaller degree the removal
of the vertex. -/
def eliminateVertex (G : SimpleGraph V) (v : V) : SimpleGraph {x // x ≠ v} where
  Adj x y := x.1 ≠ y.1 ∧ (G.Adj x y ∨ (G.Adj v x ∧ G.Adj v y))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp SimpleGraph.Adj.symm And.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem eliminateVertex_adj {v : V} {x y : {x // x ≠ v}} : (eliminateVertex G v).Adj x y ↔
    x.1 ≠ y.1 ∧ (G.Adj x y ∨ (G.Adj v x ∧ G.Adj v y)) :=
  Iff.rfl

instance [DecidableEq V] [DecidableRel G.Adj] (v : V) : DecidableRel (eliminateVertex G v).Adj :=
  fun _ _ => decidable_of_iff' _ eliminateVertex_adj

/-- The graph without the vertex `v` is a subgraph of the graph obtained by elimination of `v`. -/
theorem induce_le_eliminateVertex (v : V) : G.induce {x | x ≠ v} ≤ eliminateVertex G v :=
  fun _ _ h => ⟨fun h' => h.ne (Subtype.ext h'), Or.inl h⟩

/-- **Series reduction.** The elimination of a vertex with at most two neighbours gives a minor. -/
theorem isMinorOf_eliminateVertex {v : V} (hv : (G.neighborSet v).encard ≤ 2) :
    IsMinorOf (eliminateVertex G v) G := by
  by_cases h : ∃ x y, x ≠ y ∧ G.Adj v x ∧ G.Adj v y
  · obtain ⟨a, b, hab, ha, hb⟩ := h
    -- the edge `v a` is contracted
    refine IsMinorOf.trans ((isMinorOf_refl (contractEdge G a v)).of_injective id
      Function.injective_id fun x y hxy => ?_) (isMinorOf_contractEdge ha.symm)
    refine ⟨fun h => hxy.1 (congrArg Subtype.val h), hxy.2.imp_right fun ⟨hx, hy⟩ => ?_⟩
    rcases eq_or_ne x.1 a with hxa | hxa
    · exact Or.inl ⟨hxa, hy⟩
    rcases eq_or_ne y.1 a with hya | hya
    · exact Or.inr ⟨hya, hx.symm⟩
    have h3 : ({x.1, y.1, a} : Set V).encard = 3 :=
      encard_eq_three.2 ⟨_, _, _, hxy.1, hxa, hya, rfl⟩
    have := (encard_le_encard (show ({x.1, y.1, a} : Set V) ⊆ G.neighborSet v by
      rintro z (rfl | rfl | rfl)
      exacts [hx, hy, ha])).trans hv
    rw [h3] at this
    exact absurd this (by decide)
  · push Not at h
    refine IsMinorOf.trans (isMinorOf_of_le fun x y hxy => ?_)
      (isMinorOf_induce (G := G) {x | x ≠ v})
    exact hxy.2.resolve_right fun h' => h _ _ hxy.1 h'.1 h'.2

/-! ### The transformation of a triangle -/

/-- **The Δ-to-Y transformation** at the set `T`, for a triangle `T` of `G`: the edges between
vertices of `T` are removed, and the vertex `none` is added and joined to the vertices of `T`. -/
def deltaToWye (G : SimpleGraph V) (T : Finset V) : SimpleGraph (Option V) where
  Adj
    | some x, some y => G.Adj x y ∧ ¬ (x ∈ T ∧ y ∈ T)
    | some x, none => x ∈ T
    | none, some y => y ∈ T
    | none, none => False
  symm := ⟨by
    rintro (_ | x) (_ | y) h
    exacts [h, h, h, ⟨h.1.symm, fun h' => h.2 h'.symm⟩]⟩
  loopless := ⟨by
    rintro (_ | x) h
    exacts [h, G.loopless.irrefl x h.1]⟩

section DeltaToWye

variable {T : Finset V} {x y : V}

@[simp]
theorem deltaToWye_adj_some_some :
    (deltaToWye G T).Adj (some x) (some y) ↔ G.Adj x y ∧ ¬ (x ∈ T ∧ y ∈ T) :=
  Iff.rfl

@[simp]
theorem deltaToWye_adj_some_none : (deltaToWye G T).Adj (some x) none ↔ x ∈ T :=
  Iff.rfl

@[simp]
theorem deltaToWye_adj_none_some : (deltaToWye G T).Adj none (some x) ↔ x ∈ T :=
  Iff.rfl

end DeltaToWye

instance [DecidableEq V] [DecidableRel G.Adj] (T : Finset V) : DecidableRel (deltaToWye G T).Adj
  | some _, some _ => decidable_of_iff' _ deltaToWye_adj_some_some
  | some _, none => decidable_of_iff' _ deltaToWye_adj_some_none
  | none, some _ => decidable_of_iff' _ deltaToWye_adj_none_some
  | none, none => .isFalse id

/-- The added vertex has degree three. -/
theorem neighborSet_deltaToWye_none (T : Finset V) :
    (deltaToWye G T).neighborSet none = some '' (T : Set V) := by
  ext (_ | x)
  · simp
  · simp

/-- **The Y-to-Δ transformation is inverse to the Δ-to-Y transformation** of a triangle. -/
def eliminateVertexDeltaToWyeIso {T : Finset V} (hT : G.IsClique T) :
    eliminateVertex (deltaToWye G T) none ≃g G where
  toEquiv :=
    { toFun x := x.1.get (Option.isSome_iff_ne_none.2 x.2)
      invFun x := ⟨some x, Option.some_ne_none x⟩
      left_inv x := Subtype.ext (Option.some_get _)
      right_inv _ := rfl }
  map_rel_iff' := by
    rintro ⟨_ | x, hx⟩ ⟨_ | y, hy⟩
    · exact (hx rfl).elim
    · exact (hx rfl).elim
    · exact (hy rfl).elim
    · change G.Adj x y ↔ some x ≠ some y ∧ ((G.Adj x y ∧ ¬ (x ∈ T ∧ y ∈ T)) ∨ (x ∈ T ∧ y ∈ T))
      by_cases h : x ∈ T ∧ y ∈ T
      · exact ⟨fun hxy => ⟨fun h => hxy.ne (Option.some_injective _ h), Or.inr h⟩,
          fun h' => hT h.1 h.2 fun e => h'.1 (congrArg some e)⟩
      · exact ⟨fun hxy => ⟨fun h => hxy.ne (Option.some_injective _ h), Or.inl ⟨hxy, h⟩⟩,
          fun h' => (h'.2.resolve_right h).1⟩

/-- **The Δ-to-Y transformation is inverse to the Y-to-Δ transformation** at a vertex `v` if no two
neighbours of `v` are adjacent. Here `T` is the set of the neighbours. -/
def deltaToWyeEliminateVertexIso [DecidableEq V] {v : V} {T : Finset {x // x ≠ v}}
    (hT : ∀ x, x ∈ T ↔ G.Adj v x) (hind : ∀ x y, G.Adj v x → G.Adj v y → ¬ G.Adj x y) :
    deltaToWye (eliminateVertex G v) T ≃g G where
  toEquiv := Equiv.optionSubtypeNe v
  map_rel_iff' := by
    rintro (_ | x) (_ | y)
    · simp
    · simp [hT]
    · simp [hT, G.adj_comm]
    · simp only [Equiv.optionSubtypeNe_some, deltaToWye_adj_some_some, eliminateVertex_adj, hT]
      exact ⟨fun h => ⟨⟨h.ne, Or.inl h⟩, fun h' => hind _ _ h'.1 h'.2 h⟩,
        fun h => h.1.2.resolve_right h.2⟩

/-! ### The simple Δ-to-Y transformation -/

/-- The vertices of `T` of degree three in `G`. After the Δ-to-Y transformation of a triangle `T`
these are the vertices of `T` of degree two. -/
def cubicVertices (G : SimpleGraph V) (T : Finset V) : Set V :=
  {t | t ∈ T ∧ (G.neighborSet t).encard = 3}

/-- **The simple Δ-to-Y transformation** at the triangle `T`: the Δ-to-Y transformation, followed by
the series reductions at the vertices of `T` of degree three in `G`. These vertices are omitted, and
the added vertex `none` takes over their edges. -/
def simpleDeltaToWye (G : SimpleGraph V) (T : Finset V) :
    SimpleGraph {o : Option V // ∀ t ∈ cubicVertices G T, o ≠ some t} where
  Adj x y := x.1 ≠ y.1 ∧ ((deltaToWye G T).Adj x y ∨
    (x.1 = none ∧ ∃ t ∈ cubicVertices G T, (deltaToWye G T).Adj (some t) y) ∨
    (y.1 = none ∧ ∃ t ∈ cubicVertices G T, (deltaToWye G T).Adj x (some t)))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp SimpleGraph.Adj.symm fun h => h.symm.imp
    (And.imp_right fun ⟨t, ht, h⟩ => ⟨t, ht, h.symm⟩)
    (And.imp_right fun ⟨t, ht, h⟩ => ⟨t, ht, h.symm⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

section Simple

variable {T : Finset V}

/-- The vertices of `G` that remain in the simple Δ-to-Y transformation have the same edges between
them, except for those of the triangle. -/
theorem simpleDeltaToWye_adj_some_some {x y : V} (hx : ∀ t ∈ cubicVertices G T, some x ≠ some t)
    (hy : ∀ t ∈ cubicVertices G T, some y ≠ some t) :
    (simpleDeltaToWye G T).Adj ⟨some x, hx⟩ ⟨some y, hy⟩ ↔ G.Adj x y ∧ ¬ (x ∈ T ∧ y ∈ T) := by
  refine ⟨fun h => ?_, fun h => ⟨fun h' => h.1.ne (Option.some_injective _ h'), Or.inl h⟩⟩
  exact h.2.resolve_right fun h' => h'.elim (fun h' => Option.some_ne_none _ h'.1)
    fun h' => Option.some_ne_none _ h'.1

/-- The added vertex is joined to the remaining vertices of `T` and to the third neighbours of the
omitted vertices. -/
theorem simpleDeltaToWye_adj_none_some {y : V} (h₀ : ∀ t ∈ cubicVertices G T, none ≠ some t)
    (hy : ∀ t ∈ cubicVertices G T, some y ≠ some t) :
    (simpleDeltaToWye G T).Adj ⟨none, h₀⟩ ⟨some y, hy⟩ ↔
      y ∈ T ∨ ∃ t ∈ cubicVertices G T, G.Adj t y := by
  constructor
  · rintro ⟨-, h | ⟨-, t, ht, h⟩ | ⟨h, -⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, ht, h.1⟩
    · exact (Option.some_ne_none _ h).elim
  · intro h
    refine ⟨(Option.some_ne_none y).symm, ?_⟩
    by_cases hyT : y ∈ T
    · exact Or.inl hyT
    · obtain ⟨t, ht, h⟩ := h.resolve_left hyT
      exact Or.inr (Or.inl ⟨rfl, t, ht, h, fun h => hyT h.2⟩)

/-- **The simple Δ-to-Y transformation by elimination.** Two remaining vertices are adjacent if and
only if they are adjacent after the Δ-to-Y transformation or have then a common neighbour among the
omitted vertices. No two omitted vertices are adjacent there, so this is the graph obtained by the
elimination of the omitted vertices in any order. -/
theorem simpleDeltaToWye_adj_iff (hT : G.IsNClique 3 T)
    {x y : {o : Option V // ∀ t ∈ cubicVertices G T, o ≠ some t}} :
    (simpleDeltaToWye G T).Adj x y ↔ x.1 ≠ y.1 ∧ ((deltaToWye G T).Adj x y ∨
      ∃ t ∈ cubicVertices G T, (deltaToWye G T).Adj x (some t) ∧
        (deltaToWye G T).Adj (some t) y) := by
  refine and_congr_right fun hxy => or_congr_right ⟨?_, ?_⟩
  · rintro (⟨hx, t, ht, h⟩ | ⟨hy, t, ht, h⟩)
    · exact ⟨t, ht, by rw [hx]; exact ht.1, h⟩
    · exact ⟨t, ht, h, by rw [hy]; exact ht.1⟩
  · rintro ⟨t, ht, h₁, h₂⟩
    obtain ⟨x | x, hx⟩ := x
    · exact Or.inl ⟨rfl, t, ht, h₂⟩
    obtain ⟨y | y, hy⟩ := y
    · exact Or.inr ⟨rfl, t, ht, h₁⟩
    -- the vertex `t` has only one neighbour outside of the triangle
    exfalso
    have hxT : x ∉ T := fun h => h₁.2 ⟨h, ht.1⟩
    have hyT : y ∉ T := fun h => h₂.2 ⟨ht.1, h⟩
    classical
    have hsub : ((insert x (insert y (T.erase t)) : Finset V) : Set V) ⊆ G.neighborSet t := by
      intro z hz
      simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe, Finset.mem_erase] at hz
      rcases hz with rfl | rfl | ⟨hz, hzT⟩
      exacts [h₁.1.symm, h₂.1, hT.isClique ht.1 hzT hz.symm]
    have h := encard_le_encard hsub
    rw [ht.2, encard_coe_eq_coe_finsetCard, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_erase_of_mem ht.1, hT.card_eq] at h
    · exact absurd h (by decide)
    · exact fun h => hyT (Finset.mem_of_mem_erase h)
    · rw [Finset.mem_insert, not_or]
      exact ⟨fun h => hxy (congrArg some h), fun h => hxT (Finset.mem_of_mem_erase h)⟩

/-- No two vertices of `T` are adjacent after the Δ-to-Y transformation. -/
theorem not_deltaToWye_adj {s t : V} (hs : s ∈ T) (ht : t ∈ T) :
    ¬ (deltaToWye G T).Adj (some s) (some t) :=
  fun h => h.2 ⟨hs, ht⟩

/-- **The simple Δ-to-Y transformation gives a minor of the Δ-to-Y transformation**: the edges from
the added vertex to the vertices of degree two are contracted. -/
theorem isMinorOf_simpleDeltaToWye (G : SimpleGraph V) (T : Finset V) :
    IsMinorOf (simpleDeltaToWye G T) (deltaToWye G T) := by
  refine ⟨fun x => {o | o = x.1 ∨ (x.1 = none ∧ ∃ t ∈ cubicVertices G T, o = some t)}, fun x => ?_,
    fun x y hxy => disjoint_left.2 ?_, ?_⟩
  · refine SimpleGraph.induce_connected_of_patches x.1 (Or.inl rfl) ?_
    rintro z (rfl | ⟨hx, t, ht, rfl⟩)
    · exact ⟨{x.1}, by rintro _ rfl; exact Or.inl rfl, rfl, rfl, .refl _⟩
    · refine ⟨{x.1, some t}, ?_, Or.inl rfl, Or.inr rfl, SimpleGraph.Adj.reachable ?_⟩
      · rintro _ (rfl | rfl)
        exacts [Or.inl rfl, Or.inr ⟨hx, t, ht, rfl⟩]
      · change (deltaToWye G T).Adj x.1 (some t)
        rw [hx]
        exact ht.1
  · rintro z (rfl | ⟨hx, t, ht, rfl⟩) (hy | ⟨hy, s, hs, hy'⟩)
    · exact hxy (Subtype.ext hy)
    · exact x.2 s hs hy'
    · exact y.2 t ht hy.symm
    · exact hxy (Subtype.ext (hx.trans hy.symm))
  · rintro x y ⟨-, h | ⟨hx, t, ht, h⟩ | ⟨hy, t, ht, h⟩⟩
    · exact ⟨x, Or.inl rfl, y, Or.inl rfl, h⟩
    · exact ⟨some t, Or.inr ⟨hx, t, ht, rfl⟩, y, Or.inl rfl, h⟩
    · exact ⟨x, Or.inl rfl, some t, Or.inr ⟨hy, t, ht, rfl⟩, h⟩

end Simple

end TopComb
