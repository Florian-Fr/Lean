module

public import TopComb.GrunbaumColoring.DotProducts
public import TopComb.GrunbaumColoring.Snarks

/-!
# A cubic graph with 54 vertices in genus three without Tait colouring

* `TopComb.GrunbaumColoring.genusThreeGraph`: the graph `G₃` of arXiv:2612.12823.
* `TopComb.GrunbaumColoring.isDotProduct_genusThreeGraph`: it is obtained from the Blanuša snark by
  two successive dot products with the snark `Sn₇`.
* `TopComb.GrunbaumColoring.hasPolyhedralEmbedding_genusThreeGraph`: it has a polyhedral embedding
  in the orientable surface of genus three.
* `TopComb.GrunbaumColoring.not_edgeColorable_genusThreeGraph`: it has no Tait colouring.

## References

* A. Ulrigg, *Grünbaum's Edge-Coloring Conjecture Fails in Every Orientable Genus at Least Three*,
  arXiv:2612.12823v1, Section 4 and Figure 8.
-/

@[expose] public section

namespace TopComb.GrunbaumColoring

/-- The embedding of `G₃` with 23 faces that is drawn in Figure 8 of arXiv:2612.12823. The vertex
`x` has the number `x + 1` in the figure. -/
def genusThreeTable : CubicTable 54 23 where
  nb := entry 54
    [(1, 4, 5), (0, 10, 13), (8, 14, 12), (9, 15, 11), (0, 6, 31), (0, 51, 7), (4, 13, 12),
     (5, 11, 10), (2, 11, 35), (3, 12, 34), (1, 7, 33), (3, 7, 8), (2, 6, 9), (1, 53, 6),
     (2, 20, 16), (3, 21, 17), (14, 22, 23), (15, 18, 30), (17, 22, 19), (18, 20, 24),
     (14, 32, 19), (15, 25, 22), (16, 18, 21), (16, 25, 26), (19, 25, 27), (21, 24, 23),
     (23, 29, 31), (24, 31, 28), (27, 29, 30), (26, 32, 28), (17, 28, 33), (4, 26, 27),
     (20, 33, 29), (10, 30, 32), (9, 40, 36), (8, 41, 37), (34, 42, 43), (35, 38, 50),
     (37, 42, 39), (38, 40, 44), (34, 52, 39), (35, 45, 42), (36, 38, 41), (36, 45, 46),
     (39, 45, 47), (41, 44, 43), (43, 49, 51), (44, 51, 48), (47, 49, 50), (46, 52, 48),
     (37, 48, 53), (5, 46, 47), (40, 53, 49), (13, 50, 52)]
  back := entry 3
    [(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 0, 0), (2, 0, 0), (1, 2, 1), (2, 1, 1),
     (0, 2, 0), (0, 2, 0), (1, 2, 0), (2, 1, 1), (2, 2, 1), (2, 0, 1), (1, 0, 0), (1, 0, 0),
     (2, 0, 0), (2, 0, 0), (1, 1, 0), (2, 2, 0), (1, 0, 1), (1, 0, 2), (1, 1, 2), (2, 2, 0),
     (2, 1, 0), (1, 1, 1), (2, 0, 1), (2, 2, 0), (2, 2, 1), (1, 2, 1), (2, 2, 1), (2, 2, 1),
     (1, 2, 1), (2, 2, 1), (2, 0, 0), (2, 0, 0), (2, 0, 0), (2, 0, 0), (1, 1, 0), (2, 2, 0),
     (1, 0, 1), (1, 0, 2), (1, 1, 2), (2, 2, 0), (2, 1, 0), (1, 1, 1), (2, 0, 1), (2, 2, 0),
     (2, 2, 1), (1, 2, 1), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1)]
  label := entry 23
    [(1, 0, 12), (0, 1, 16), (18, 16, 17), (18, 12, 19), (12, 0, 17), (1, 12, 20), (17, 0, 21),
     (1, 20, 19), (16, 18, 20), (12, 18, 21), (16, 1, 19), (18, 19, 20), (18, 17, 21),
     (0, 16, 21), (17, 16, 22), (19, 12, 2), (17, 22, 3), (19, 2, 4), (4, 2, 22), (4, 22, 5),
     (22, 16, 5), (2, 12, 3), (3, 22, 2), (17, 3, 5), (4, 5, 12), (3, 12, 5), (17, 5, 6),
     (4, 12, 6), (4, 6, 7), (6, 5, 7), (19, 4, 7), (12, 17, 6), (5, 16, 7), (16, 19, 7),
     (12, 21, 8), (16, 20, 9), (12, 8, 10), (16, 9, 11), (11, 9, 8), (11, 8, 13), (8, 21, 13),
     (9, 20, 10), (10, 8, 9), (12, 10, 13), (11, 13, 20), (10, 20, 13), (12, 13, 14),
     (11, 20, 14), (11, 14, 15), (14, 13, 15), (16, 11, 15), (20, 12, 14), (13, 21, 15),
     (21, 16, 15)]
  base := fun l => (
    [(0, 1), (0, 0), (15, 2), (16, 2), (17, 2), (19, 2), (26, 2), (28, 2), (34, 2), (35, 2),
     (36, 2), (37, 2), (0, 2), (39, 2), (46, 2), (48, 2), (1, 2), (2, 2), (2, 0), (3, 2), (5, 2),
     (6, 2), (14, 2)] : List (Fin 54 × Fin 3)).getD l (0, 0)
  steps := fun x k => (entry 1000
    [(0, 0, 0), (1, 4, 0), (0, 6, 0), (3, 8, 0), (1, 4, 6), (1, 15, 0), (7, 3, 0), (2, 9, 6),
     (7, 5, 7), (9, 2, 6), (1, 3, 5), (4, 7, 8), (1, 8, 7), (2, 12, 1), (1, 5, 0), (1, 7, 0),
     (2, 5, 0), (2, 4, 0), (1, 3, 3), (2, 2, 0), (1, 4, 1), (1, 6, 2), (1, 4, 2), (3, 4, 5),
     (3, 7, 4), (3, 5, 6), (4, 4, 0), (4, 3, 3), (5, 2, 0), (1, 3, 1), (3, 6, 4), (2, 5, 4),
     (2, 3, 2), (2, 4, 3), (10, 5, 0), (8, 6, 0), (11, 5, 0), (9, 4, 0), (1, 3, 3), (2, 2, 0),
     (1, 4, 1), (1, 5, 2), (1, 4, 2), (12, 4, 5), (3, 7, 3), (3, 4, 6), (13, 4, 0), (4, 2, 3),
     (5, 2, 0), (1, 3, 1), (10, 6, 4), (1, 14, 4), (2, 3, 2), (2, 11, 3)] x k : Fin 1000).val
  rank := fun x => (
    [0, 1, 4, 4, 1, 1, 2, 2, 4, 4, 2, 3, 3, 2, 5, 5, 5, 5, 6, 5, 5, 6, 6, 4, 4, 5, 3, 3, 4, 4, 4,
     2, 4, 3, 5, 5, 5, 5, 6, 5, 5, 6, 6, 4, 4, 5, 3, 3, 4, 4, 4, 2, 4, 3] : List ℕ).getD x 0
  root := 0

/-- The cubic graph `G₃` with 54 vertices. The vertices `0, …, 13` come from the Blanuša snark, and
`14, …, 33` and `34, …, 53` are two copies of the snark `Sn₇` without two edges. -/
def genusThreeGraph : SimpleGraph (Fin 54) := genusThreeTable.graph

instance : DecidableRel genusThreeGraph.Adj :=
  inferInstanceAs (DecidableRel genusThreeTable.graph.Adj)

theorem isValid_genusThreeTable : genusThreeTable.IsValid where
  nb_injective := by decide +kernel
  nb_ne := by decide +kernel
  nb_back := by decide +kernel
  label_step := by decide +kernel
  steps_step := by decide +kernel
  label_base := by decide +kernel
  label_injective := by decide +kernel
  share := by decide +kernel
  rank_nb := by decide +kernel

theorem isCubic_genusThreeGraph : IsCubic genusThreeGraph := isValid_genusThreeTable.isCubic

/-- The graph `G₃` has a polyhedral embedding in the orientable surface of genus three. -/
theorem hasPolyhedralEmbedding_genusThreeGraph : HasPolyhedralEmbedding genusThreeGraph 3 :=
  isValid_genusThreeTable.hasPolyhedralEmbedding (by norm_num)

/-! ### The two dot products -/

/-- The dot product with 36 vertices of the snark `Sn₇` and the Blanuša snark `B` at the edge
`{3, 13}` of `B`. The vertices `0, …, 19` come from `Sn₇`, and the vertices `20, …, 35` are the
vertices of `B` without `3` and `13`, in their order. -/
def dotGraph : SimpleGraph (Fin 36) := edgeListGraph
    [(0, 2), (0, 6), (1, 3), (1, 7), (2, 8), (2, 9), (3, 4), (3, 16), (4, 5), (4, 8), (5, 6),
     (5, 10), (6, 18), (7, 8), (7, 11), (9, 11), (9, 12), (10, 11), (10, 13), (12, 15), (12, 17),
     (13, 14), (13, 17), (14, 15), (14, 16), (15, 18), (16, 19), (18, 19), (20, 26), (21, 27),
     (22, 28), (20, 29), (23, 29), (20, 30), (24, 30), (25, 30), (24, 31), (26, 31), (22, 32),
     (24, 32), (27, 32), (21, 33), (23, 33), (28, 33), (25, 34), (27, 34), (28, 34), (23, 35),
     (25, 35), (26, 35), (0, 21), (1, 22), (17, 29), (19, 31)]

instance : DecidableRel dotGraph.Adj := inferInstanceAs (DecidableRel (edgeListGraph _).Adj)

/-- The vertices of `B` in `dotGraph`; the values at `3` and `13` have no meaning. -/
def blanusaToDot (x : Fin 18) : Fin 36 := (
    [20, 21, 22, 0, 23, 24, 25, 26, 27, 28, 29, 30, 31, 0, 32, 33, 34, 35] : List (Fin 36)).getD x 0

/-- The vertices of `dotGraph` in `G₃`; the values at `25` and `34` have no meaning. -/
def dotToGenusThree (x : Fin 36) : Fin 54 := (
    [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 0, 2, 3, 6,
     7, 0, 1, 8, 9, 4, 5, 10, 11, 12, 0, 13] : List (Fin 54)).getD x 0

/-- The graph `dotGraph` is a dot product of `Sn₇` and `B`. -/
theorem isDotProduct_dotGraph :
    IsDotProduct snarkTwenty 0 1 17 19 blanusaSnark 13 3 1 2 10 12 dotGraph (Fin.castLE (by decide))
      blanusaToDot where
  edges := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  neighbors_u := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  neighbors_v := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  inj_i := by decide +kernel
  inj_j := by decide +kernel
  disjoint := by decide +kernel
  cover := by decide +kernel
  adj_i := by decide +kernel
  adj_j := by decide +kernel
  adj_ij := by decide +kernel

/-- The graph `G₃` is a dot product of `Sn₇` and `dotGraph`, at the edge of `dotGraph` that
corresponds to the edge `{6, 16}` of `B`. -/
theorem isDotProduct_genusThreeGraph :
    IsDotProduct snarkTwenty 0 1 17 19 dotGraph 34 25 28 27 30 35 genusThreeGraph (Fin.natAdd 34)
      dotToGenusThree where
  edges := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  neighbors_u := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  neighbors_v := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  inj_i := by decide +kernel
  inj_j := by decide +kernel
  disjoint := by decide +kernel
  cover := by decide +kernel
  adj_i := by decide +kernel
  adj_j := by decide +kernel
  adj_ij := by decide +kernel

/-- The graph `G₃` has no Tait colouring. -/
theorem not_edgeColorable_genusThreeGraph : ¬ genusThreeGraph.EdgeColorable 3 :=
  isDotProduct_genusThreeGraph.not_edgeColorable isCubic_snarkTwenty
    (isDotProduct_dotGraph.isCubic isCubic_snarkTwenty isCubic_blanusaSnark)
    not_edgeColorable_snarkTwenty (isDotProduct_dotGraph.not_edgeColorable isCubic_snarkTwenty
      isCubic_blanusaSnark not_edgeColorable_snarkTwenty not_edgeColorable_blanusaSnark)

end TopComb.GrunbaumColoring
