module

public import TopComb.Planar.DeltaWyeReducible

@[expose] public section

/-!
# Examples of Delta-Wye transformations

* The complete graph `K₄`: the elimination of a vertex of a complete graph gives a complete graph
  (`TopComb.eliminateVertex_top`), so that the Y-to-Δ transformation leads from `K₄` to `K₃`; the
  simple Δ-to-Y transformation leads from `K₄` to a single edge
  (`TopComb.simpleDeltaToWye_completeGraph_four`).
* The triangular prism `TopComb.prismGraph`: the simple Δ-to-Y transformation of one of the two
  triangles gives `K₄` (`TopComb.simpleDeltaToWye_prismGraph`).
* The graph `TopComb.threeCubeGraph` of the 3-dimensional cube: the Y-to-Δ transformation of a
  vertex gives a graph with seven vertices and twelve edges; its three neighbours form a triangle of
  vertices of degree four (`TopComb.eliminateVertex_threeCubeGraph`), and the Δ-to-Y transformation
  of this triangle gives the graph of the cube (`TopComb.deltaToWyeCubeGraphIso`).
* The graph of the cube is Delta-Wye reducible; so are its minors, the prism and `K₄`
  (`TopComb.isDeltaWyeReducible_threeCubeGraph`, `TopComb.isDeltaWyeReducible_prismGraph`,
  `TopComb.isDeltaWyeReducible_completeGraph_four`).
* The graph `K_{4,4}` has no triangles and no vertices of degree less than four, and is not
  Delta-Wye reducible (`TopComb.not_isDeltaWyeReducible_completeBipartite`).
-/

open Set

namespace TopComb

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- The number of neighbours in a finite graph with decidable adjacency. -/
theorem encard_neighborSet_eq_card_filter [Fintype V] [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).encard = (Finset.univ.filter (G.Adj v)).card := by
  rw [← encard_coe_eq_coe_finsetCard]
  congr 1
  ext x
  simp

/-! ### The graphs of the simplex, the prism and the cube -/

/-- The elimination of a vertex of a complete graph gives a complete graph. -/
theorem eliminateVertex_top (v : V) : eliminateVertex (⊤ : SimpleGraph V) v = ⊤ := by
  ext x y
  simp only [eliminateVertex_adj, SimpleGraph.top_adj, ne_eq, Subtype.ext_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, Or.inl h⟩⟩

/-- **The simple Δ-to-Y transformation of `K₄`** gives the complete graph with two vertices: the
vertices of the triangle have degree three and are omitted. -/
theorem simpleDeltaToWye_completeGraph_four :
    simpleDeltaToWye (⊤ : SimpleGraph (Fin 4)) {0, 1, 2} = ⊤ ∧
      Nat.card {o : Option (Fin 4) //
        ∀ t ∈ cubicVertices (⊤ : SimpleGraph (Fin 4)) {0, 1, 2}, o ≠ some t} = 2 := by
  have hc : cubicVertices (⊤ : SimpleGraph (Fin 4)) {0, 1, 2} =
      (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext t
    simp only [cubicVertices, encard_neighborSet_eq_card_filter, mem_ofPred_eq, Finset.mem_coe]
    exact and_iff_left (congrArg _ (by revert t; decide))
  constructor
  · ext ⟨x, hx⟩ ⟨y, hy⟩
    rw [SimpleGraph.top_adj, simpleDeltaToWye]
    simp only [hc, Finset.mem_coe, ne_eq, Subtype.mk.injEq]
    simp only [hc, Finset.mem_coe] at hx hy
    revert x y
    decide
  · simp only [hc, Finset.mem_coe]
    rw [Nat.card_eq_fintype_card]
    decide

/-- **The graph of the triangular prism**: two triangles, joined by three edges. -/
def prismGraph : SimpleGraph (Fin 3 × Fin 2) where
  Adj x y := (x.2 = y.2 ∧ x.1 ≠ y.1) ∨ (x.2 ≠ y.2 ∧ x.1 = y.1)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel prismGraph.Adj := fun x y =>
  inferInstanceAs (Decidable ((x.2 = y.2 ∧ x.1 ≠ y.1) ∨ (x.2 ≠ y.2 ∧ x.1 = y.1)))

/-- A triangle of the prism. -/
def prismTriangle : Finset (Fin 3 × Fin 2) := {(0, 0), (1, 0), (2, 0)}

theorem isNClique_prismTriangle : prismGraph.IsNClique 3 prismTriangle :=
  SimpleGraph.is3Clique_iff.2 ⟨(0, 0), (1, 0), (2, 0), by decide, by decide, by decide, rfl⟩

/-- **The simple Δ-to-Y transformation of a triangle of the prism** gives the complete graph with
four vertices. The three vertices of the triangle have degree three and are omitted. -/
theorem simpleDeltaToWye_prismGraph : simpleDeltaToWye prismGraph prismTriangle = ⊤ ∧
    Nat.card {o : Option (Fin 3 × Fin 2) //
      ∀ t ∈ cubicVertices prismGraph prismTriangle, o ≠ some t} = 4 := by
  have hc : cubicVertices prismGraph prismTriangle = (prismTriangle : Set (Fin 3 × Fin 2)) := by
    ext t
    simp only [cubicVertices, encard_neighborSet_eq_card_filter, mem_ofPred_eq, Finset.mem_coe]
    exact and_iff_left (congrArg _ (by revert t; decide))
  constructor
  · ext ⟨x, hx⟩ ⟨y, hy⟩
    rw [SimpleGraph.top_adj, simpleDeltaToWye]
    simp only [hc, Finset.mem_coe, ne_eq, Subtype.mk.injEq]
    simp only [hc, Finset.mem_coe] at hx hy
    obtain _ | x := x <;> obtain _ | y := y
    · simp
    · revert y
      decide
    · revert x
      decide
    · simp only [reduceCtorEq, false_and, or_false, Option.some.injEq] at hx hy ⊢
      have key : ∀ x y, x ∉ prismTriangle → y ∉ prismTriangle → x ≠ y → prismGraph.Adj x y := by
        decide
      have hxT : x ∉ prismTriangle := fun h => hx x h rfl
      have hyT : y ∉ prismTriangle := fun h => hy y h rfl
      exact and_iff_left_of_imp fun h => ⟨key x y hxT hyT h, fun h' => hxT h'.1⟩
  · simp only [hc, Finset.mem_coe]
    rw [Nat.card_eq_fintype_card]
    decide

/-- **The graph of the 3-dimensional cube**: the numbers from `0` to `7`, adjacent if their binary
expansions differ in one digit. -/
def threeCubeGraph : SimpleGraph (Fin 8) where
  Adj x y := x.1 ^^^ y.1 = 1 ∨ x.1 ^^^ y.1 = 2 ∨ x.1 ^^^ y.1 = 4
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel threeCubeGraph.Adj := fun x y =>
  inferInstanceAs (Decidable (x.1 ^^^ y.1 = 1 ∨ x.1 ^^^ y.1 = 2 ∨ x.1 ^^^ y.1 = 4))

/-- The neighbours of the vertex `0` of the cube, as vertices of the graph without `0`. -/
def cubeTriangle : Finset {x : Fin 8 // x ≠ 0} := {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩}

/-- **The Y-to-Δ transformation of a vertex of the cube** gives a graph with seven vertices and
twelve edges. The three neighbours form a triangle, have degree four, and the other vertices have
degree three. -/
theorem eliminateVertex_threeCubeGraph : Fintype.card {x : Fin 8 // x ≠ 0} = 7 ∧
    (eliminateVertex threeCubeGraph 0).edgeFinset.card = 12 ∧
      (eliminateVertex threeCubeGraph 0).IsNClique 3 cubeTriangle ∧
        ∀ x, (eliminateVertex threeCubeGraph 0).degree x = if x ∈ cubeTriangle then 4 else 3 := by
  refine ⟨by decide, by decide +kernel, SimpleGraph.is3Clique_iff.2 ⟨⟨1, by decide⟩, ⟨2, by decide⟩,
    ⟨4, by decide⟩, by decide, by decide, by decide, rfl⟩, by decide +kernel⟩

/-- The Δ-to-Y transformation of the triangle obtained from a vertex of the cube gives the graph of
the cube. -/
def deltaToWyeCubeGraphIso :
    deltaToWye (eliminateVertex threeCubeGraph 0) cubeTriangle ≃g threeCubeGraph :=
  deltaToWyeEliminateVertexIso (by decide) (by decide)

/-! ### Reducible graphs -/

/-- The class of all simple graphs is closed under minors. -/
theorem isMinorClosed_true : IsMinorClosed.{u} fun _ _ => True :=
  fun _ _ _ _ _ _ => trivial

/-- Finite graphs without edges are reducible. -/
theorem isDeltaWyeReducible_bot [Finite V] :
    IsDeltaWyeReducible (fun _ _ => True) (⊥ : SimpleGraph V) := by
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    rcases isEmpty_or_nonempty V with h | ⟨⟨v⟩⟩
    · exact .of_subsingleton trivial
    · have hcard : Nat.card {x // x ≠ v} < n := hn ▸ Finite.card_subtype_lt (x := v) (by simp)
      have he : eliminateVertex (⊥ : SimpleGraph V) v = ⊥ := by
        ext x y
        simp [eliminateVertex_adj]
      exact .eliminateVertex trivial v (by simp) (he ▸ ih _ hcard rfl)

/-- The graph of the cube after the elimination of the vertices of `S`, for sets `S` that are
considered in the reduction. The vertices of `S` are isolated. -/
def reducedCubeGraph (S : Finset (Fin 8)) : SimpleGraph (Fin 8) where
  Adj x y := x ≠ y ∧ x ∉ S ∧ y ∉ S ∧
    (threeCubeGraph.Adj x y ∨ ∃ s ∈ S, threeCubeGraph.Adj s x ∧ threeCubeGraph.Adj s y)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.imp SimpleGraph.Adj.symm
    fun ⟨s, hs, h⟩ => ⟨s, hs, h.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (S : Finset (Fin 8)) : DecidableRel (reducedCubeGraph S).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ x ∉ S ∧ y ∉ S ∧
    (threeCubeGraph.Adj x y ∨ ∃ s ∈ S, threeCubeGraph.Adj s x ∧ threeCubeGraph.Adj s y)))

theorem isDeltaWyeReducible_reducedCubeGraph (S : Finset (Fin 8)) (v : Fin 8)
    (hv : (Finset.univ.filter ((reducedCubeGraph S).Adj v)).card ≤ 3)
    (h : ∀ x y, x ≠ v → y ≠ v → x ≠ y → ((reducedCubeGraph S).Adj x y ∨
      ((reducedCubeGraph S).Adj v x ∧ (reducedCubeGraph S).Adj v y)) →
        (reducedCubeGraph (insert v S)).Adj x y)
    (hS : IsDeltaWyeReducible (fun _ _ => True) (reducedCubeGraph (insert v S))) :
    IsDeltaWyeReducible (fun _ _ => True) (reducedCubeGraph S) := by
  refine hS.of_isMinorOf_eliminateVertex isMinorClosed_true trivial v ?_
    (isMinorOf_of_hom ⟨Subtype.val, fun {x y} hxy => h x y x.2 y.2 hxy.1 hxy.2⟩
      Subtype.val_injective)
  rw [encard_neighborSet_eq_card_filter]
  exact_mod_cast hv

/-- **The graph of the cube is Delta-Wye reducible**: all its vertices are eliminated, first the
four vertices with an even sum of the digits. -/
theorem isDeltaWyeReducible_threeCubeGraph :
    IsDeltaWyeReducible (fun _ _ => True) threeCubeGraph := by
  have h₀ : threeCubeGraph = reducedCubeGraph ∅ := by
    ext x y
    revert x y
    decide
  have h₈ : reducedCubeGraph {4, 2, 1, 6, 5, 3, 0} = ⊥ := by
    ext x y
    revert x y
    decide
  rw [h₀]
  refine isDeltaWyeReducible_reducedCubeGraph _ 0 (by decide) (by decide +kernel) ?_
  refine isDeltaWyeReducible_reducedCubeGraph _ 3 (by decide) (by decide +kernel) ?_
  refine isDeltaWyeReducible_reducedCubeGraph _ 5 (by decide) (by decide +kernel) ?_
  refine isDeltaWyeReducible_reducedCubeGraph _ 6 (by decide) (by decide +kernel) ?_
  refine isDeltaWyeReducible_reducedCubeGraph _ 1 (by decide) (by decide +kernel) ?_
  refine isDeltaWyeReducible_reducedCubeGraph _ 2 (by decide) (by decide +kernel) ?_
  refine isDeltaWyeReducible_reducedCubeGraph _ 4 (by decide) (by decide +kernel) ?_
  exact h₈ ▸ isDeltaWyeReducible_bot

/-- A criterion for minors with branch sets that consist of one or two vertices. -/
theorem isMinorOf_of_pairs {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f g : W → V)
    (h₁ : ∀ w, f w = g w ∨ G.Adj (f w) (g w))
    (h₂ : ∀ w w', w ≠ w' → f w ≠ f w' ∧ f w ≠ g w' ∧ g w ≠ f w' ∧ g w ≠ g w')
    (h₃ : ∀ w w', H.Adj w w' →
      G.Adj (f w) (f w') ∨ G.Adj (f w) (g w') ∨ G.Adj (g w) (f w') ∨ G.Adj (g w) (g w')) :
    IsMinorOf H G := by
  refine ⟨fun w => {f w, g w}, fun w => ?_, fun w w' hw => disjoint_left.2 ?_, fun w w' hw => ?_⟩
  · rcases h₁ w with h | h
    · change (G.induce {f w, g w}).Connected
      rw [← h, pair_eq_singleton]
      exact connected_induce_singleton _
    · exact SimpleGraph.induce_pair_connected_of_adj h
  · obtain ⟨e₁, e₂, e₃, e₄⟩ := h₂ w w' hw
    rintro x (rfl | rfl) (h | h)
    exacts [e₁ h, e₂ h, e₃ h, e₄ h]
  · have hf (w : W) : f w ∈ ({f w, g w} : Set V) := Or.inl rfl
    have hg (w : W) : g w ∈ ({f w, g w} : Set V) := Or.inr rfl
    rcases h₃ w w' hw with h | h | h | h
    exacts [⟨_, hf w, _, hf w', h⟩, ⟨_, hf w, _, hg w', h⟩, ⟨_, hg w, _, hf w', h⟩,
      ⟨_, hg w, _, hg w', h⟩]

/-- The graph of the prism is a minor of the graph of the cube: the edges `0 1` and `4 5` are
contracted. -/
theorem isMinorOf_prismGraph_threeCubeGraph : IsMinorOf prismGraph threeCubeGraph :=
  isMinorOf_of_pairs (fun x => ![![0, 4], ![3, 7], ![2, 6]] x.1 x.2)
    (fun x => ![![1, 5], ![3, 7], ![2, 6]] x.1 x.2) (by decide) (by decide) (by decide)

/-- The complete graph `K₄` is a minor of the graph of the prism. -/
theorem isMinorOf_completeGraph_four_prismGraph :
    IsMinorOf (⊤ : SimpleGraph (Fin 4)) prismGraph :=
  isMinorOf_of_pairs ![(0, 0), (1, 0), (1, 1), (2, 1)] ![(0, 1), (2, 0), (1, 1), (2, 1)]
    (by decide) (by decide) (by decide)

/-- The graph of the prism is Delta-Wye reducible, as a minor of the graph of the cube. -/
theorem isDeltaWyeReducible_prismGraph : IsDeltaWyeReducible (fun _ _ => True) prismGraph :=
  isDeltaWyeReducible_threeCubeGraph.of_isMinorOf isMinorClosed_true
    isMinorOf_prismGraph_threeCubeGraph

/-- The complete graph `K₄` is Delta-Wye reducible. -/
theorem isDeltaWyeReducible_completeGraph_four :
    IsDeltaWyeReducible (fun _ _ => True) (⊤ : SimpleGraph (Fin 4)) :=
  isDeltaWyeReducible_prismGraph.of_isMinorOf isMinorClosed_true
    isMinorOf_completeGraph_four_prismGraph

instance decidableRelCompleteBipartiteGraphFour :
    DecidableRel (completeBipartiteGraph (Fin 4) (Fin 4)).Adj := fun x y =>
  inferInstanceAs (Decidable ((x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)))

/-- **The complete bipartite graph `K_{4,4}` is not Delta-Wye reducible**: it has no triangle, and
every vertex has four neighbours. By the statement on minors, no graph with the minor `K_{4,4}` is
Delta-Wye reducible. -/
theorem not_isDeltaWyeReducible_completeBipartite :
    ¬ IsDeltaWyeReducible (fun _ _ => True) (completeBipartiteGraph (Fin 4) (Fin 4)) := by
  rintro (⟨-⟩ | ⟨-, v, hv, -⟩ | ⟨-, T, hT, -⟩)
  · have := Subsingleton.elim (Sum.inl 0 : Fin 4 ⊕ Fin 4) (Sum.inr 0)
    simp at this
  · rw [encard_neighborSet_eq_card_filter] at hv
    have hv : (Finset.univ.filter ((completeBipartiteGraph (Fin 4) (Fin 4)).Adj v)).card ≤ 3 := by
      exact_mod_cast hv
    clear * - hv
    revert v
    decide
  · obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hT
    revert a b c
    simp

end TopComb
