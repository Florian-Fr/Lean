module

public import TopComb.GrunbaumColoring.CubicTables
public import TopComb.GrunbaumColoring.TaitSearch

/-!
# Two snarks and the Heawood graph

* `TopComb.GrunbaumColoring.blanusaSnark`: a snark of Blanuša with 18 vertices.
* `TopComb.GrunbaumColoring.snarkTwenty`: the snark `Sn₇` with 20 vertices of Orbanić, Pisanski,
  Randić and Servatius.
* `TopComb.GrunbaumColoring.not_edgeColorable_blanusaSnark`,
  `TopComb.GrunbaumColoring.not_edgeColorable_snarkTwenty`: these graphs have no Tait colouring.
* `TopComb.GrunbaumColoring.heawoodGraph`,
  `TopComb.GrunbaumColoring.hasPolyhedralEmbedding_heawoodGraph`: the Heawood graph has a polyhedral
  embedding in the torus.

## References

* A. Ulrigg, *Grünbaum's Edge-Coloring Conjecture Fails in Every Orientable Genus at Least Three*,
  arXiv:2612.12823v1, Section 4.
* A. Orbanić, T. Pisanski, M. Randić, B. Servatius, *Blanuša double*, Math. Commun. 9 (2004),
  91–103.
-/

@[expose] public section

namespace TopComb.GrunbaumColoring

/-- The Blanuša snark `B` with 18 vertices and the graph6 code `Q???C@?GCoOoDO[?CcAO_?k?J??`; the
vertices have the numbers `0, …, 17` in the order of the code. -/
def blanusaSnark : SimpleGraph (Fin 18) := edgeListGraph
    [(0, 7), (1, 8), (2, 9), (0, 10), (3, 10), (4, 10), (0, 11), (5, 11), (6, 11), (3, 12),
     (5, 12), (7, 12), (1, 13), (2, 13), (3, 13), (2, 14), (5, 14), (8, 14), (1, 15), (4, 15),
     (9, 15), (6, 16), (8, 16), (9, 16), (4, 17), (6, 17), (7, 17)]

instance : DecidableRel blanusaSnark.Adj := inferInstanceAs (DecidableRel (edgeListGraph _).Adj)

/-- The snark `Sn₇` with 20 vertices. The vertex `x` has the number `x + 1` in Figure 20 of the
paper of Orbanić, Pisanski, Randić and Servatius. -/
def snarkTwenty : SimpleGraph (Fin 20) := edgeListGraph
    [(0, 1), (17, 19), (0, 2), (0, 6), (1, 3), (1, 7), (2, 8), (2, 9), (3, 4), (3, 16), (4, 5),
     (4, 8), (5, 6), (5, 10), (6, 18), (7, 8), (7, 11), (9, 11), (9, 12), (10, 11), (10, 13),
     (12, 15), (12, 17), (13, 14), (13, 17), (14, 15), (14, 16), (15, 18), (16, 19), (18, 19)]

instance : DecidableRel snarkTwenty.Adj := inferInstanceAs (DecidableRel (edgeListGraph _).Adj)

theorem isCubic_blanusaSnark : IsCubic blanusaSnark := isCubic_of_card (by decide +kernel)

theorem isCubic_snarkTwenty : IsCubic snarkTwenty := isCubic_of_card (by decide +kernel)

/-- The Blanuša snark has no Tait colouring. -/
theorem not_edgeColorable_blanusaSnark : ¬ blanusaSnark.EdgeColorable 3 :=
  not_edgeColorable_of_noTaitColoring
    [(6, 17), (6, 16), (6, 11), (5, 11), (0, 11), (4, 17), (7, 17), (0, 7), (7, 12), (0, 10),
     (5, 12), (3, 12), (3, 10), (4, 10), (4, 15), (5, 14), (3, 13), (8, 14), (8, 16), (1, 8),
     (1, 13), (1, 15), (2, 14), (2, 13), (9, 15), (9, 16), (2, 9)]
    (by decide +kernel) (by decide +kernel)

/-- The snark `Sn₇` has no Tait colouring. -/
theorem not_edgeColorable_snarkTwenty : ¬ snarkTwenty.EdgeColorable 3 :=
  not_edgeColorable_of_noTaitColoring
    [(18, 19), (17, 19), (16, 19), (12, 17), (13, 17), (9, 12), (12, 15), (15, 18), (14, 15),
     (14, 16), (13, 14), (6, 18), (3, 16), (10, 13), (5, 6), (0, 6), (5, 10), (4, 5), (3, 4),
     (10, 11), (4, 8), (1, 3), (0, 1), (1, 7), (9, 11), (7, 11), (7, 8), (2, 9), (2, 8), (0, 2)]
    (by decide +kernel) (by decide +kernel)

/-! ### The Heawood graph -/

/-- An embedding of the Heawood graph in the torus with seven hexagonal faces, the dual of the
triangulation with seven vertices. The vertices `0, …, 12` are placed as in Figure 6 of
arXiv:2612.12823, and `13` is the vertex `h`. -/
def heawoodTable : CubicTable 14 7 where
  nb := entry 14
    [(4, 5, 6), (4, 9, 8), (5, 9, 7), (6, 7, 8), (0, 10, 1), (0, 11, 2), (0, 3, 12), (2, 10, 3),
     (1, 3, 11), (1, 2, 12), (4, 13, 7), (5, 8, 13), (6, 9, 13), (10, 12, 11)]
  back := entry 3
    [(0, 0, 0), (2, 0, 0), (2, 1, 0), (1, 2, 1), (0, 0, 0), (1, 0, 0), (2, 0, 0), (2, 2, 1),
     (2, 2, 1), (1, 1, 1), (1, 0, 1), (1, 2, 2), (2, 2, 1), (1, 2, 2)]
  label := entry 7
    [(0, 3, 1), (3, 2, 5), (1, 4, 2), (5, 1, 6), (3, 0, 2), (1, 3, 4), (0, 1, 5), (1, 2, 6),
     (3, 5, 6), (5, 2, 4), (2, 0, 6), (4, 3, 6), (0, 5, 4), (6, 0, 4)]
  base := fun l => (
    [(0, 0), (6, 1), (4, 2), (0, 1), (13, 2), (12, 1), (10, 2)] :
      List (Fin 14 × Fin 3)).getD l (0, 0)
  steps := fun x k => (entry 1000
    [(0, 0, 1), (2, 5, 4), (3, 3, 3), (2, 5, 4), (1, 5, 0), (2, 5, 4), (1, 0, 1), (4, 2, 5),
     (3, 3, 3), (5, 4, 2), (1, 4, 0), (5, 4, 2), (2, 0, 1), (1, 3, 0)] x k : Fin 1000).val
  rank := fun x => (
    [0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 2, 3] : List ℕ).getD x 0
  root := 0

/-- The Heawood graph. -/
def heawoodGraph : SimpleGraph (Fin 14) := heawoodTable.graph

theorem isValid_heawoodTable : heawoodTable.IsValid where
  nb_injective := by decide +kernel
  nb_ne := by decide +kernel
  nb_back := by decide +kernel
  label_step := by decide +kernel
  steps_step := by decide +kernel
  label_base := by decide +kernel
  label_injective := by decide +kernel
  share := by decide +kernel
  rank_nb := by decide +kernel

theorem isCubic_heawoodGraph : IsCubic heawoodGraph := isValid_heawoodTable.isCubic

/-- The Heawood graph has a polyhedral embedding in the torus. -/
theorem hasPolyhedralEmbedding_heawoodGraph : HasPolyhedralEmbedding heawoodGraph 1 :=
  isValid_heawoodTable.hasPolyhedralEmbedding (by norm_num)

end TopComb.GrunbaumColoring
