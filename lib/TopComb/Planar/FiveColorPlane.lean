module

public import TopComb.Planar.EulerMinors
public import TopComb.Planar.FiveColor
public import Mathlib.Combinatorics.SimpleGraph.Finsubgraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

@[expose] public section

/-!
# Planar graphs and the five-colour theorem

A multigraph `ends : E → Sym2 V` is **planar** (`TopComb.IsPlanar`) if it has a drawing in the plane
`ℝ²` without self-intersections, with arbitrary continuous arcs as edges (`TopComb.GraphDrawing`);
a simple graph is planar (`TopComb.IsPlanarGraph`) if the multigraph of its edges is planar. The
sets of vertices and edges may be infinite unless stated otherwise.

* `TopComb.GraphDrawing.three_le_ncard_borders`, `TopComb.GraphDrawing.three_mul_ncard_regions_le`:
  in a drawing of a finite simple graph with two regions or more, every region is bordered by at
  least three edges, and `3 f ≤ 2 e`.
* `TopComb.IsPlanarGraph.ncard_edgeSet_add_six_le`: a finite planar simple graph with `v ≥ 3`
  vertices has at most `3 v - 6` edges. `TopComb.IsPlanarGraph.ncard_edgeSet_minor_add_six_le`: the
  same holds for its minors.
* `TopComb.IsPlanarGraph.exists_neighborSet_le_five`: a nonempty finite planar simple graph has a
  vertex with at most five neighbours.
* `TopComb.IsPlanarGraph.colorable_five`: **the five-colour theorem** for a planar simple graph,
  finite or infinite; `TopComb.IsPlanar.exists_coloring_five` for a planar multigraph without loops.
* `TopComb.not_isPlanarGraph_completeGraph_five`, `TopComb.not_isPlanarGraph_completeBipartite`:
  the graphs `K₅` and `K_{3,3}` are not planar.
-/

noncomputable section

open Set Topology

namespace TopComb

universe u v w

variable {V : Type u} {E : Type v} {ends : E → Sym2 V}

/-- The plane `ℝ²` and the complex plane. -/
def euclideanPlaneHomeomorph : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toHomeomorph

/-- **Planar multigraphs**: the multigraph `ends : E → Sym2 V`, loops allowed, has a drawing in the
plane `ℝ²` without self-intersections. -/
def IsPlanar (ends : E → Sym2 V) : Prop :=
  Nonempty (GraphDrawing ends (EuclideanSpace ℝ (Fin 2)))

/-- **Planar simple graphs.** -/
def IsPlanarGraph (G : SimpleGraph V) : Prop :=
  IsPlanar (Subtype.val : G.edgeSet → Sym2 V)

/-- The simple graph of the multigraph of the edges of `G` is `G`. -/
theorem edgeGraph_val_univ (G : SimpleGraph V) :
    edgeGraph (Subtype.val : G.edgeSet → Sym2 V) univ = G := by
  rw [edgeGraph, image_univ, Subtype.range_coe, SimpleGraph.fromEdgeSet_edgeSet]

/-- The simple graph of a planar multigraph, obtained by omitting the loops and all but one of the
edges with the same ends, is planar. -/
theorem IsPlanar.isPlanarGraph (h : IsPlanar ends) (S : Set E) :
    IsPlanarGraph (edgeGraph ends S) := by
  obtain ⟨D⟩ := h
  have hj (x : (edgeGraph ends S).edgeSet) : ∃ e, ends e = x.1 := by
    obtain ⟨⟨a, b⟩, hx⟩ := x
    obtain ⟨⟨e, -, he⟩, -⟩ := edgeGraph_adj.1 hx
    exact ⟨e, he⟩
  choose j hj using hj
  exact ⟨D.restrict id j Function.injective_id
    (fun x y hxy => Subtype.ext ((hj x).symm.trans (hxy ▸ hj y)))
    fun e => (hj e).trans (Sym2.map_id' ▸ rfl)⟩

/-- **Subgraphs of planar graphs are planar**: `G'` has an injective homomorphism to a planar
graph. -/
theorem IsPlanarGraph.of_hom {V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (h : IsPlanarGraph G) (f : G' →g G) (hf : Function.Injective f) : IsPlanarGraph G' := by
  obtain ⟨D⟩ := h
  exact ⟨D.restrict f f.mapEdgeSet hf (SimpleGraph.Hom.mapEdgeSet.injective f hf) fun e => rfl⟩

namespace GraphDrawing

variable {X : Type w} [TopologicalSpace X] [Finite V] {G : SimpleGraph V}

/-- **Edges and regions of a simple graph.** If the drawing of a finite simple graph has at least
two regions, then every region is bordered by at least three edges, and `3 f ≤ 2 e` for the numbers
`f` of regions and `e` of edges. -/
theorem three_le_ncard_borders (h : X ≃ₜ ℂ)
    (D : GraphDrawing (Subtype.val : G.edgeSet → Sym2 V) X) (h2 : 2 ≤ (D.regions univ).ncard) :
    (∀ F ∈ D.regions univ, 3 ≤ {e | D.Borders e F}.ncard) ∧
      3 * (D.regions univ).ncard ≤ 2 * G.edgeSet.ncard := by
  have := D.mul_ncard_regions_le h (S := univ) (T := ∅) (g := 3) (toFinite _) (empty_subset _)
    (fun Y _ hY => by
      rw [empty_union]
      exact ncard_add_card_components_le_of_lt_egirth
        (lt_of_lt_of_le (by exact_mod_cast hY) SimpleGraph.three_le_egirth)) h2
  simpa only [sdiff_empty, mem_univ, true_and, ncard_univ, Nat.card_coe_set_eq] using this

/-- **`3 f ≤ 2 e`** for a drawing of a finite simple graph with `e ≥ 2` edges and `f` regions. -/
theorem three_mul_ncard_regions_le (h : X ≃ₜ ℂ)
    (D : GraphDrawing (Subtype.val : G.edgeSet → Sym2 V) X) (h2 : 2 ≤ G.edgeSet.ncard) :
    3 * (D.regions univ).ncard ≤ 2 * G.edgeSet.ncard := by
  by_cases hf : 2 ≤ (D.regions univ).ncard
  · exact (D.three_le_ncard_borders h hf).2
  · lia

end GraphDrawing

section Finite

variable [Finite V] {G : SimpleGraph V}

/-- **Minors of planar graphs have few edges**: a simple graph with `v ≥ 3` vertices that is a minor
of a finite planar graph has at most `3 v - 6` edges. -/
theorem IsPlanarGraph.ncard_edgeSet_minor_add_six_le (hG : IsPlanarGraph G) {W : Type*} [Finite W]
    {H : SimpleGraph W} (hH : IsMinorOf H G) (hW : 3 ≤ Nat.card W) :
    H.edgeSet.ncard + 6 ≤ 3 * Nat.card W := by
  obtain ⟨D⟩ := hG
  exact D.ncard_edgeSet_add_six_le euclideanPlaneHomeomorph (by rwa [edgeGraph_val_univ]) hW

/-- **A finite planar simple graph with `v ≥ 3` vertices has at most `3 v - 6` edges.** -/
theorem IsPlanarGraph.ncard_edgeSet_add_six_le (hG : IsPlanarGraph G) (hV : 3 ≤ Nat.card V) :
    G.edgeSet.ncard + 6 ≤ 3 * Nat.card V :=
  hG.ncard_edgeSet_minor_add_six_le (isMinorOf_refl G) hV

/-- A finite planar simple graph with `v ≥ 3` vertices and without triangles has at most `2 v - 4`
edges. -/
theorem IsPlanarGraph.ncard_edgeSet_add_four_le (hG : IsPlanarGraph G) (hg : 4 ≤ G.egirth)
    (hV : 3 ≤ Nat.card V) : G.edgeSet.ncard + 4 ≤ 2 * Nat.card V := by
  obtain ⟨D⟩ := hG
  exact D.ncard_edgeSet_add_four_le euclideanPlaneHomeomorph
    (by rw [edgeGraph_val_univ]; exact isMinorOf_refl G) hg hV

/-- **A nonempty finite planar simple graph has a vertex with at most five neighbours.** -/
theorem IsPlanarGraph.exists_neighborSet_le_five [Nonempty V] (hG : IsPlanarGraph G) :
    ∃ x, (G.neighborSet x).ncard ≤ 5 := by
  by_cases hV : 3 ≤ Nat.card V
  · exact exists_ncard_neighborSet_le_five (hG.ncard_edgeSet_add_six_le hV)
  · obtain ⟨x⟩ := ‹Nonempty V›
    exact ⟨x, (ncard_le_card _).trans (by lia)⟩

end Finite

/-! ### The five-colour theorem -/

/-- The five-colour theorem for graphs all of whose finite subgraphs are planar. -/
theorem colorable_five_of_forall_finite {G : SimpleGraph V}
    (hG : ∀ G' : G.Subgraph, G'.verts.Finite → IsPlanarGraph G'.coe) : G.Colorable 5 := by
  refine SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom fun G' hG' => ?_
  have : Finite G'.verts := hG'
  exact (colorable_five_of_isMinorOf (G := G'.coe)
    (fun H hH hW => (hG G' hG').ncard_edgeSet_minor_add_six_le hH hW) G'.coe
      (isMinorOf_refl _)).some

/-- **The five-colour theorem**: every planar simple graph, finite or infinite, has a
vertex-colouring with five colours. -/
theorem IsPlanarGraph.colorable_five {G : SimpleGraph V} (hG : IsPlanarGraph G) : G.Colorable 5 :=
  colorable_five_of_forall_finite fun G' _ => hG.of_hom G'.hom G'.hom_injective

/-- **The five-colour theorem for multigraphs**: every planar multigraph without loops, finite or
infinite, has a map from the vertices to a set of five colours such that the ends of every edge have
different colours. -/
theorem IsPlanar.exists_coloring_five (h : IsPlanar ends) (hl : ∀ e, ¬ (ends e).IsDiag) :
    ∃ c : V → Fin 5, ∀ e x y, ends e = s(x, y) → c x ≠ c y := by
  obtain ⟨c⟩ := (h.isPlanarGraph univ).colorable_five
  refine ⟨c, fun e x y he => c.valid (edgeGraph_adj.2 ⟨⟨e, mem_univ e, he⟩, fun hxy => hl e ?_⟩)⟩
  rw [he, hxy]
  exact Sym2.diag_isDiag y

/-! ### `K₅` and `K_{3,3}` -/

/-- **`K₅` is not a minor of a finite planar graph.** -/
theorem not_isMinorOf_completeGraph_five [Finite V] {G : SimpleGraph V} (hG : IsPlanarGraph G) :
    ¬ IsMinorOf (⊤ : SimpleGraph (Fin 5)) G := fun h => by
  have := hG.ncard_edgeSet_minor_add_six_le h (by simp)
  rw [← SimpleGraph.coe_edgeFinset, ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at this
  norm_num [Nat.choose] at this

/-- **`K₅` is not planar.** -/
theorem not_isPlanarGraph_completeGraph_five : ¬ IsPlanarGraph (⊤ : SimpleGraph (Fin 5)) :=
  fun h => not_isMinorOf_completeGraph_five h (isMinorOf_refl _)

/-- A graph with a colouring with two colours has no cycles of length less than four. -/
theorem four_le_egirth_of_coloring {G : SimpleGraph V} (c : G.Coloring Bool) : 4 ≤ G.egirth := by
  refine SimpleGraph.le_egirth.2 fun a p hp => ?_
  have h₁ := hp.three_le_length
  have h₂ : Even p.length := (c.even_length_iff_congr p).2 Iff.rfl
  have : p.length ≠ 3 := fun h => by rw [h] at h₂; exact absurd h₂ (by decide)
  exact_mod_cast (show 4 ≤ p.length by lia)

/-- **`K_{3,3}` is not planar.** -/
theorem not_isPlanarGraph_completeBipartite :
    ¬ IsPlanarGraph (completeBipartiteGraph (Fin 3) (Fin 3)) := fun h => by
  have := h.ncard_edgeSet_add_four_le
    (four_le_egirth_of_coloring (SimpleGraph.CompleteBipartiteGraph.bicoloring _ _)) (by simp)
  rw [ncard, SimpleGraph.encard_edgeSet_completeBipartiteGraph] at this
  simp at this

end TopComb
