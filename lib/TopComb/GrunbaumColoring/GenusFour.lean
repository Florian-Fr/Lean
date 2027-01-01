module

public import TopComb.GrunbaumColoring.GenusThree
public import TopComb.GrunbaumColoring.VertexJoins

/-!
# A cubic graph with 66 vertices in genus four without Tait colouring

* `TopComb.GrunbaumColoring.genusFourGraph`: the graph `G₄` of arXiv:2612.12823.
* `TopComb.GrunbaumColoring.isStarProduct_genusFourGraph`: it is a star product of the graph `G₃`
  and the Heawood graph.
* `TopComb.GrunbaumColoring.hasPolyhedralEmbedding_genusFourGraph`: it has a polyhedral embedding in
  the orientable surface of genus four.
* `TopComb.GrunbaumColoring.not_edgeColorable_genusFourGraph`: it has no Tait colouring.
* `TopComb.GrunbaumColoring.exists_genus_three_and_four`: **counterexamples to Grünbaum's conjecture
  in genus three and four** (Theorem 1 of arXiv:2612.12823).

## References

* A. Ulrigg, *Grünbaum's Edge-Coloring Conjecture Fails in Every Orientable Genus at Least Three*,
  arXiv:2612.12823v1, Theorem 1, Section 4 and Figure 9.
-/

@[expose] public section

namespace TopComb.GrunbaumColoring

/-- The embedding of `G₄` with 27 faces that is drawn in Figure 9 of arXiv:2612.12823. The vertex
`x` has the number `x + 1` in the figure. -/
def genusFourTable : CubicTable 66 27 where
  nb := entry 66
    [(9, 12, 63), (7, 13, 11), (8, 14, 10), (5, 30, 53), (6, 55, 50), (3, 12, 11), (4, 10, 9),
     (1, 10, 34), (2, 11, 33), (0, 6, 32), (2, 6, 7), (1, 5, 8), (0, 52, 5), (1, 19, 15),
     (2, 20, 16), (13, 21, 22), (14, 17, 29), (16, 21, 18), (17, 19, 23), (13, 31, 18),
     (14, 24, 21), (15, 17, 20), (15, 24, 25), (18, 24, 26), (20, 23, 22), (22, 28, 30),
     (23, 30, 27), (26, 28, 29), (25, 31, 27), (16, 27, 32), (3, 25, 26), (19, 32, 28),
     (9, 29, 31), (8, 39, 35), (7, 40, 36), (33, 41, 42), (34, 37, 49), (36, 41, 38),
     (37, 39, 43), (33, 51, 38), (34, 44, 41), (35, 37, 40), (35, 44, 45), (38, 44, 46),
     (40, 43, 42), (42, 48, 50), (43, 50, 47), (46, 48, 49), (45, 51, 47), (36, 47, 52),
     (4, 45, 46), (39, 52, 48), (12, 49, 51), (3, 56, 64), (55, 65, 57), (4, 54, 58),
     (53, 59, 57), (54, 56, 60), (55, 61, 59), (56, 58, 62), (57, 63, 61), (58, 60, 64),
     (59, 65, 63), (0, 60, 62), (53, 65, 61), (54, 62, 64)]
  back := entry 3
    [(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 2, 1), (0, 1, 1), (0, 2, 0),
     (0, 2, 0), (0, 2, 0), (2, 1, 1), (2, 2, 1), (1, 0, 1), (1, 0, 0), (1, 0, 0), (2, 0, 0),
     (2, 0, 0), (1, 1, 0), (2, 2, 0), (1, 0, 1), (1, 0, 2), (1, 1, 2), (2, 2, 0), (2, 1, 0),
     (1, 1, 1), (2, 0, 1), (2, 2, 0), (2, 2, 1), (1, 2, 1), (2, 2, 1), (1, 2, 1), (1, 2, 1),
     (2, 2, 1), (2, 0, 0), (2, 0, 0), (2, 0, 0), (2, 0, 0), (1, 1, 0), (2, 2, 0), (1, 0, 1),
     (1, 0, 2), (1, 1, 2), (2, 2, 0), (2, 1, 0), (1, 1, 1), (2, 0, 1), (2, 2, 0), (2, 2, 1),
     (1, 2, 1), (2, 2, 1), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 0, 0), (1, 0, 0), (1, 0, 0),
     (1, 0, 1), (2, 2, 0), (2, 0, 1), (1, 2, 0), (2, 1, 1), (1, 2, 2), (2, 1, 2), (2, 1, 2),
     (2, 2, 2), (1, 1, 1)]
  label := entry 27
    [(0, 12, 1), (20, 12, 21), (20, 23, 22), (1, 21, 23), (24, 0, 23), (21, 1, 25), (0, 24, 22),
     (12, 20, 24), (23, 20, 25), (12, 0, 22), (20, 22, 24), (20, 21, 25), (1, 12, 25),
     (21, 12, 26), (22, 23, 2), (21, 26, 3), (22, 2, 4), (4, 2, 26), (4, 26, 5), (26, 12, 5),
     (2, 23, 3), (3, 26, 2), (21, 3, 5), (4, 5, 23), (3, 23, 5), (21, 5, 6), (4, 23, 6),
     (4, 6, 7), (6, 5, 7), (22, 4, 7), (23, 21, 6), (5, 12, 7), (12, 22, 7), (23, 25, 8),
     (12, 24, 9), (23, 8, 10), (12, 9, 11), (11, 9, 8), (11, 8, 13), (8, 25, 13), (9, 24, 10),
     (10, 8, 9), (23, 10, 13), (11, 13, 24), (10, 24, 13), (23, 13, 14), (11, 24, 14),
     (11, 14, 15), (14, 13, 15), (12, 11, 15), (24, 23, 14), (13, 25, 15), (25, 12, 15),
     (1, 23, 16), (17, 0, 16), (23, 0, 17), (16, 23, 18), (17, 16, 18), (23, 17, 19),
     (18, 23, 19), (17, 18, 1), (19, 17, 1), (18, 19, 0), (0, 1, 18), (1, 16, 19), (16, 0, 19)]
  base := fun l => (
    [(0, 0), (0, 2), (14, 2), (15, 2), (16, 2), (18, 2), (25, 2), (27, 2), (33, 2), (34, 2),
     (35, 2), (36, 2), (0, 1), (38, 2), (45, 2), (47, 2), (53, 2), (54, 0), (56, 2), (58, 2),
     (1, 0), (1, 2), (2, 2), (2, 1), (4, 0), (5, 2), (13, 2)] : List (Fin 66 × Fin 3)).getD l (0, 0)
  steps := fun x k => (entry 1000
    [(0, 0, 0), (0, 6, 0), (3, 0, 0), (3, 6, 13), (0, 6, 7), (7, 2, 0), (7, 9, 6), (7, 5, 7),
     (1, 2, 6), (1, 8, 5), (4, 7, 8), (1, 8, 7), (1, 12, 1), (1, 5, 0), (1, 19, 0), (2, 5, 0),
     (2, 4, 0), (1, 3, 3), (2, 2, 0), (1, 4, 1), (1, 18, 2), (1, 4, 2), (3, 4, 5), (3, 7, 16),
     (3, 17, 6), (4, 4, 0), (4, 15, 3), (5, 2, 0), (1, 3, 1), (3, 6, 4), (14, 5, 4), (2, 3, 2),
     (2, 4, 3), (2, 5, 0), (8, 6, 0), (3, 5, 0), (9, 4, 0), (1, 3, 3), (2, 2, 0), (1, 4, 1),
     (1, 5, 2), (1, 4, 2), (4, 4, 5), (3, 7, 3), (3, 4, 6), (5, 4, 0), (4, 2, 3), (5, 2, 0),
     (1, 3, 1), (10, 6, 4), (1, 6, 4), (2, 3, 2), (2, 11, 3), (4, 12, 0), (0, 4, 3), (8, 5, 5),
     (1, 11, 0), (1, 2, 5), (9, 4, 0), (1, 10, 5), (2, 4, 7), (1, 3, 6), (2, 4, 2), (1, 8, 3),
     (5, 5, 2), (4, 3, 3)] x k : Fin 1000).val
  rank := fun x => (
    [0, 4, 4, 3, 3, 2, 2, 4, 4, 1, 3, 3, 1, 5, 5, 6, 4, 5, 5, 4, 6, 6, 6, 6, 7, 5, 5, 4, 4, 3, 4,
     3, 2, 5, 5, 6, 4, 5, 5, 4, 6, 6, 6, 6, 7, 5, 5, 4, 4, 3, 4, 3, 2, 4, 4, 4, 4, 3, 4, 3, 2, 3,
     2, 1, 4, 3] : List ℕ).getD x 0
  root := 0

/-- The cubic graph `G₄` with 66 vertices. The vertices `0, …, 52` are the vertices `1, …, 53` of
`G₃`, and `53, …, 65` come from the Heawood graph. -/
def genusFourGraph : SimpleGraph (Fin 66) := genusFourTable.graph

instance : DecidableRel genusFourGraph.Adj :=
  inferInstanceAs (DecidableRel genusFourTable.graph.Adj)

instance : DecidableRel heawoodGraph.Adj := inferInstanceAs (DecidableRel heawoodTable.graph.Adj)

theorem isValid_genusFourTable : genusFourTable.IsValid where
  nb_injective := by decide +kernel
  nb_ne := by decide +kernel
  nb_back := by decide +kernel
  label_step := by decide +kernel
  steps_step := by decide +kernel
  label_base := by decide +kernel
  label_injective := by decide +kernel
  share := by decide +kernel
  rank_nb := by decide +kernel

theorem isCubic_genusFourGraph : IsCubic genusFourGraph := isValid_genusFourTable.isCubic

/-- The graph `G₄` has a polyhedral embedding in the orientable surface of genus four. -/
theorem hasPolyhedralEmbedding_genusFourGraph : HasPolyhedralEmbedding genusFourGraph 4 :=
  isValid_genusFourTable.hasPolyhedralEmbedding (by norm_num)

/-- The vertices of the Heawood graph in `G₄`; the value at the vertex `13` has no meaning. -/
def heawoodToGenusFour (x : Fin 14) : Fin 66 := (
    [57, 61, 59, 65, 60, 56, 54, 62, 64, 58, 63, 53, 55, 0] : List (Fin 66)).getD x 0

/-- The graph `G₄` is a star product of `G₃` and the Heawood graph: the vertex `0` of `G₃` is
replaced by the Heawood graph without the vertex `13`, and the neighbours `1, 4, 5` of `0` are
joined to the neighbours `10, 11, 12` of `13`. -/
theorem isStarProduct_genusFourGraph :
    IsStarProduct genusThreeGraph 0 heawoodGraph 13 genusFourGraph := by
  refine ⟨fun x => if x = 1 then 10 else if x = 4 then 11 else 12,
    fun y => if y = 10 then 1 else if y = 11 then 4 else 5, fun x => ⟨x.val - 1, by omega⟩,
    heawoodToGenusFour, ?_⟩
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The graph `G₄` has no Tait colouring. -/
theorem not_edgeColorable_genusFourGraph : ¬ genusFourGraph.EdgeColorable 3 := fun h =>
  not_edgeColorable_genusThreeGraph
    (isStarProduct_genusFourGraph.edgeColorable_left isCubic_genusThreeGraph isCubic_heawoodGraph h)

/-- **Counterexamples to Grünbaum's conjecture in genus three and four** (Theorem 1 of
arXiv:2612.12823). There are cubic graphs `G₃` with 54 vertices and `G₄` with 66 vertices that have
polyhedral embeddings in the closed orientable surfaces of genus three and four, respectively, and
that have no Tait colouring. -/
theorem exists_genus_three_and_four :
    (∃ G₃ : SimpleGraph (Fin 54), IsCubic G₃ ∧ HasPolyhedralEmbedding G₃ 3 ∧
      ¬ G₃.EdgeColorable 3) ∧
    ∃ G₄ : SimpleGraph (Fin 66), IsCubic G₄ ∧ HasPolyhedralEmbedding G₄ 4 ∧
      ¬ G₄.EdgeColorable 3 :=
  ⟨⟨genusThreeGraph, isCubic_genusThreeGraph, hasPolyhedralEmbedding_genusThreeGraph,
      not_edgeColorable_genusThreeGraph⟩,
    genusFourGraph, isCubic_genusFourGraph, hasPolyhedralEmbedding_genusFourGraph,
      not_edgeColorable_genusFourGraph⟩

end TopComb.GrunbaumColoring
