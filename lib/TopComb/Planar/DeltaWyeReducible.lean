module

public import TopComb.Planar.DeltaWyeMinors
public import TopComb.Planar.TopologicalMinors
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

@[expose] public section

/-!
# Delta-Wye reducible graphs

* `TopComb.IsDeltaWyeReducible 𝒞 G`: the simple graph `G` can be transformed into a graph with at
  most one vertex by a sequence of eliminations of vertices of degree at most three and Δ-to-Y
  transformations of triangles, where all graphs of the sequence belong to the class `𝒞`. The
  eliminations are the removals of vertices of degree at most one, the series reductions and the
  Y-to-Δ transformations; parallel edges are merged (`TopComb.eliminateVertex`,
  `TopComb.deltaToWye`).
* `TopComb.IsDeltaWyeReducible.of_isMinorOf`: **minors of reducible graphs are reducible**, if the
  class `𝒞` is closed under minors (`TopComb.IsMinorClosed`). In particular the notion is invariant
  under isomorphisms.
* `TopComb.IsDeltaWyeReducible.induction_isVertexConnected_three`: a principle for properties of the
  3-connected minors of a reducible graph. A property of 3-connected graphs holds for all of them if
  it passes from the result of a simple Δ-to-Y or Y-to-Δ transformation to the graph. No graphs with
  vertices of degree two occur, and all graphs belong to `𝒞`.
* `TopComb.IsPlanarMinor G`: the class of the minors of finite planar graphs, which is closed under
  minors and contains the finite planar graphs. Graphs in this class have no minors `K₅` and
  `K_{3,3}`. (By Kuratowski's theorem in the form of K. Wagner this is the class of finite planar
  graphs; this is not used.)

In G. M. Ziegler, *Lectures on Polytopes*, Section 4.3, the graphs may have parallel edges, a Δ-to-Y
transformation is only applied to a triangle that bounds a face, and the reduction ends with the
graph `C₂` with two vertices and two parallel edges, which is a single edge if parallel edges are
merged. The condition on the triangle ensures that the graph stays planar. Here this is expressed by
the class `𝒞`; the statement on minors holds for every class closed under minors.
-/

open Set

namespace TopComb

universe u

/-- A class of simple graphs is **closed under minors**. -/
def IsMinorClosed (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop) : Prop :=
  ∀ ⦃V W : Type u⦄ (G : SimpleGraph V) (H : SimpleGraph W), IsMinorOf H G → 𝒞 G → 𝒞 H

/-- **Delta-Wye reducible graphs** in a class `𝒞` of simple graphs: the graph can be transformed
into a graph with at most one vertex by eliminations of vertices of degree at most three and Δ-to-Y
transformations, such that all graphs of the sequence belong to `𝒞`. -/
inductive IsDeltaWyeReducible (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop) :
    ∀ ⦃V : Type u⦄, SimpleGraph V → Prop
  /-- Graphs with at most one vertex are reducible. -/
  | of_subsingleton {V : Type u} [Subsingleton V] {G : SimpleGraph V} (hG : 𝒞 G) :
      IsDeltaWyeReducible 𝒞 G
  /-- The first step eliminates a vertex of degree at most three. -/
  | eliminateVertex {V : Type u} {G : SimpleGraph V} (hG : 𝒞 G) (v : V)
      (hv : (G.neighborSet v).encard ≤ 3) (h : IsDeltaWyeReducible 𝒞 (eliminateVertex G v)) :
      IsDeltaWyeReducible 𝒞 G
  /-- The first step is a Δ-to-Y transformation of a triangle. -/
  | deltaToWye {V : Type u} {G : SimpleGraph V} (hG : 𝒞 G) (T : Finset V) (hT : G.IsNClique 3 T)
      (h : IsDeltaWyeReducible 𝒞 (deltaToWye G T)) : IsDeltaWyeReducible 𝒞 G

/-- A minor of a graph with at most one vertex has at most one vertex. -/
theorem IsMinorOf.subsingleton {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Subsingleton V] (h : IsMinorOf H G) : Subsingleton W := by
  obtain ⟨B, hBc, hBd, -⟩ := h
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, hx⟩ := (connected_induce_iff.1 (hBc a)).1
  obtain ⟨y, hy⟩ := (connected_induce_iff.1 (hBc b)).1
  by_contra hab
  exact disjoint_left.1 (hBd hab) hx (Subsingleton.elim y x ▸ hy)

variable {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} {V W : Type u} {G : SimpleGraph V}
  {H : SimpleGraph W}

namespace IsDeltaWyeReducible

theorem mem_class (h : IsDeltaWyeReducible 𝒞 G) : 𝒞 G := by
  cases h <;> assumption

/-- A reducible graph is finite. -/
theorem finite (h : IsDeltaWyeReducible 𝒞 G) : Finite V := by
  induction h with
  | of_subsingleton _ => infer_instance
  | eliminateVertex _ v _ _ ih =>
    classical
    exact Finite.of_equiv _ (Equiv.optionSubtypeNe v)
  | deltaToWye _ _ _ _ ih => exact Finite.of_injective some (Option.some_injective _)

theorem mono {𝒞' : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop}
    (h𝒞 : ∀ ⦃V : Type u⦄ (G : SimpleGraph V), 𝒞 G → 𝒞' G) (h : IsDeltaWyeReducible 𝒞 G) :
    IsDeltaWyeReducible 𝒞' G := by
  induction h with
  | of_subsingleton hG => exact .of_subsingleton (h𝒞 _ hG)
  | eliminateVertex hG v hv _ ih => exact .eliminateVertex (h𝒞 _ hG) v hv ih
  | deltaToWye hG T hT _ ih => exact .deltaToWye (h𝒞 _ hG) T hT ih

/-- **Minors of Delta-Wye reducible graphs are reducible.** Let `𝒞` be a class of simple graphs that
is closed under minors. If `G` can be reduced in `𝒞`, then so can every minor `H` of `G`.
G. M. Ziegler, *Lectures on Polytopes*, Lemma 4.4, for simple graphs. -/
theorem of_isMinorOf (h𝒞 : IsMinorClosed 𝒞) (h : IsDeltaWyeReducible 𝒞 G) (hH : IsMinorOf H G) :
    IsDeltaWyeReducible 𝒞 H := by
  induction h generalizing W with
  | of_subsingleton hG =>
    have := hH.subsingleton
    exact .of_subsingleton (h𝒞 _ _ hH hG)
  | eliminateVertex hG v hv _ ih =>
    rcases hH.eliminateVertex v with h | ⟨w, hw, h⟩
    · exact ih h
    · exact .eliminateVertex (h𝒞 _ _ hH hG) w (hw.trans hv) (ih h)
  | deltaToWye hG T hT _ ih =>
    rcases hH.deltaToWye hT with h | ⟨T', hT', h⟩
    · exact ih h
    · exact .deltaToWye (h𝒞 _ _ hH hG) T' hT' (ih h)

/-- Reducibility is invariant under isomorphisms. -/
theorem of_iso (h𝒞 : IsMinorClosed 𝒞) (h : IsDeltaWyeReducible 𝒞 G) (e : H ≃g G) :
    IsDeltaWyeReducible 𝒞 H :=
  h.of_isMinorOf h𝒞 (isMinorOf_of_iso e)

/-- **A reduction step up to minors**: it suffices that the graph obtained by the elimination of a
vertex is a minor of a reducible graph. -/
theorem of_isMinorOf_eliminateVertex (h𝒞 : IsMinorClosed 𝒞) (hH : 𝒞 H) (w : W)
    (hw : (H.neighborSet w).encard ≤ 3) (h : IsMinorOf (TopComb.eliminateVertex H w) G)
    (hG : IsDeltaWyeReducible 𝒞 G) : IsDeltaWyeReducible 𝒞 H :=
  .eliminateVertex hH w hw (hG.of_isMinorOf h𝒞 h)

/-- **A reduction step up to minors**: it suffices that the graph obtained by a Δ-to-Y
transformation is a minor of a reducible graph. -/
theorem of_isMinorOf_deltaToWye (h𝒞 : IsMinorClosed 𝒞) (hH : 𝒞 H) (T : Finset W)
    (hT : H.IsNClique 3 T) (h : IsMinorOf (TopComb.deltaToWye H T) G)
    (hG : IsDeltaWyeReducible 𝒞 G) : IsDeltaWyeReducible 𝒞 H :=
  .deltaToWye hH T hT (hG.of_isMinorOf h𝒞 h)

end IsDeltaWyeReducible

/-! ### Three-connected minors -/

/-- In a `k`-connected graph every vertex has at least `k` neighbours. -/
theorem le_encard_neighborSet_of_isVertexConnected {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexConnected k) (v : V) : (k : ℕ∞) ≤ (G.neighborSet v).encard := by
  by_contra! hlt
  have hv : v ∉ G.neighborSet v := G.loopless.irrefl v
  obtain ⟨u, hu⟩ : ∃ u, u ∉ insert v (G.neighborSet v) := by
    by_contra! h
    have h₁ := hG.add_one_le_card
    rw [← encard_univ, ← eq_univ_of_forall h, encard_insert_of_notMem hv] at h₁
    exact absurd ((ENat.add_le_add_iff_right ENat.one_ne_top).1 h₁) (not_le.2 hlt)
  rw [mem_insert_iff, not_or] at hu
  obtain ⟨p⟩ := SimpleGraph.isVertexReachable_def.1 (hG.isVertexReachable v u) hlt hv hu.2
  cases p with
  | nil => exact hu.1 rfl
  | @cons _ b _ h _ => exact b.2 h

/-- **Properties of the 3-connected minors of a reducible graph.** Let `𝒞` be closed under minors
and let `P` be a property of simple graphs with the following two properties, for all finite
3-connected graphs `H` in `𝒞`.

* If `w` is a vertex of degree three and the graph obtained by the Y-to-Δ transformation at `w` is
  not 3-connected or satisfies `P`, then `H` satisfies `P`.
* If `T` is a triangle of `H` and the graph obtained by the simple Δ-to-Y transformation at `T` is
  not 3-connected or satisfies `P`, then `H` satisfies `P`.

Then every 3-connected minor of a graph that can be reduced in `𝒞` satisfies `P`. -/
theorem IsDeltaWyeReducible.induction_isVertexConnected_three (h𝒞 : IsMinorClosed 𝒞)
    {P : ∀ ⦃W : Type u⦄, SimpleGraph W → Prop}
    (hY : ∀ ⦃W : Type u⦄ [Finite W] (H : SimpleGraph W) (w : W), 𝒞 H → H.IsVertexConnected 3 →
      (H.neighborSet w).encard = 3 →
      ((TopComb.eliminateVertex H w).IsVertexConnected 3 → P (TopComb.eliminateVertex H w)) → P H)
    (hΔ : ∀ ⦃W : Type u⦄ [Finite W] (H : SimpleGraph W) (T : Finset W), 𝒞 H →
      H.IsVertexConnected 3 → H.IsNClique 3 T →
      ((simpleDeltaToWye H T).IsVertexConnected 3 → P (simpleDeltaToWye H T)) → P H)
    (hG : IsDeltaWyeReducible 𝒞 G) (hH : IsMinorOf H G) (h3 : H.IsVertexConnected 3) : P H := by
  have hfin := hG.finite
  induction hG generalizing W with
  | of_subsingleton _ =>
    have := hH.subsingleton
    have h := h3.add_one_le_card
    have h' : ENat.card W ≤ 1 := ENat.card_le_one_iff_subsingleton _ |>.2 this
    exact absurd (h.trans h') (by decide)
  | eliminateVertex hG v hv hr ih =>
    have := hH.finite
    rcases hH.eliminateVertex v with h | ⟨w, hw, h⟩
    · exact ih h h3 hr.finite
    · exact hY H w (h𝒞 _ _ hH hG) h3 ((hw.trans hv).antisymm
        (le_encard_neighborSet_of_isVertexConnected h3 w)) fun h3' => ih h h3' hr.finite
  | deltaToWye hG T hT hr ih =>
    have := hH.finite
    rcases hH.simpleDeltaToWye hT with h | ⟨T', hT', h⟩
    · exact ih h h3 hr.finite
    · exact hΔ H T' (h𝒞 _ _ hH hG) h3 hT' fun h3' => ih h h3' hr.finite

/-! ### Minors of planar graphs -/

/-- The class of the **minors of finite planar graphs**. -/
def IsPlanarMinor ⦃V : Type u⦄ (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (G' : SimpleGraph (Fin n)), IsPlanarGraph G' ∧ IsMinorOf G G'

/-- The class of the minors of finite planar graphs is closed under minors. -/
theorem isMinorClosed_isPlanarMinor : IsMinorClosed.{u} IsPlanarMinor :=
  fun _ _ _ _ h ⟨n, G', hG', hG⟩ => ⟨n, G', hG', h.trans hG⟩

/-- A minor of a finite planar graph belongs to the class, for graphs in any universes. -/
theorem IsPlanarGraph.isPlanarMinor {V' : Type*} [Finite V'] {G' : SimpleGraph V'}
    (hG' : IsPlanarGraph G') (h : IsMinorOf G G') : IsPlanarMinor G := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V'
  let i : G'.comap e.symm ≃g G' := SimpleGraph.Iso.comap e.symm G'
  exact ⟨n, G'.comap e.symm, hG'.of_hom i.toHom i.injective, h.trans (isMinorOf_of_iso i.symm)⟩

/-- A minor of a finite planar graph has no minor `K_{3,3}`. -/
theorem IsPlanarMinor.not_isMinorOf_completeBipartite (h : IsPlanarMinor G) :
    ¬ IsMinorOf (completeBipartiteGraph (Fin 3) (Fin 3)) G := fun h' => by
  obtain ⟨n, G', hG', hG⟩ := h
  exact TopComb.not_isMinorOf_completeBipartite hG' (h'.trans hG)

/-- A minor of a finite planar graph has no minor `K₅`. -/
theorem IsPlanarMinor.not_isMinorOf_completeGraph_five (h : IsPlanarMinor G) :
    ¬ IsMinorOf (⊤ : SimpleGraph (Fin 5)) G := fun h' => by
  obtain ⟨n, G', hG', hG⟩ := h
  exact TopComb.not_isMinorOf_completeGraph_five hG' (h'.trans hG)

end TopComb
