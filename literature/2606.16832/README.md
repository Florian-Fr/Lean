# KKM theorems and discrete geometry beyond matroids

Pablo Soberón, *KKM theorems and discrete geometry beyond matroids*, preprint (2026).

Source: arXiv:2606.16832 — https://arxiv.org/abs/2606.16832

Formalized in this collection; the authors of the paper were not involved.

Colorful versions of theorems of Helly, Carathéodory, Komiya and Dolnikov, and of their forms with a
matroid, are proved for selection structures: pairs of families of sets with a connectivity
property. Chessboards, matchings and connected graphs give new examples. Theorems 2, 5 to 15, the
real cases of Theorems 17 and 18, Lemmas 1, 3 and 5, Corollary 1 and Examples 1 to 3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Example 1 | `TopComb.SelectionStructures.isSelectionStructure_matroidComplex` | proved | Matroids. |
| Example 2 | `TopComb.SelectionStructures.isSelectionStructure_rainbowComplex` | proved | Colors. |
| Example 3 | `TopComb.SelectionStructures.isSelectionStructure_graphComplex` | proved | Connected graphs. |
| Lemma 3 | `TopComb.SelectionStructures.isVertexDecomposable_parallelExpansion` | proved | Parallel expansions of pure vertex-decomposable complexes are vertex-decomposable. |
| Theorem 2 | `TopComb.SelectionStructures.IsSelectionStructure.exists_facet_mem_convexHull` | proved | A theorem of Komiya for selection structures. |
| Theorem 5 | `TopComb.SelectionStructures.IsSelectionStructure.exists_zero_mem_convexHull` | proved | A theorem of Carathéodory for selection structures. |
| Theorem 6 | `TopComb.SelectionStructures.IsSelectionStructure.exists_iInter_eq_empty_of_convex` | proved | A theorem of Helly for selection structures. |
| Theorem 8 | `TopComb.SelectionStructures.isSelectionStructure_chessboard` | proved | Chessboards that contain a stair. |
| Corollary 1 | `TopComb.SelectionStructures.exists_rooks_zero_mem_convexHull` | proved | A theorem of Carathéodory for positions of rooks. |
| Theorem 9 | `TopComb.SelectionStructures.isSelectionStructure_matchingComplex` | proved | Matchings of uniform hypergraphs. |
| Theorem 10 | `TopComb.SelectionStructures.IsSelectionStructure.exists_facet_mem_convexHull_of_labelling` | proved | The form of Theorem 2 for labelings of a triangulation. |
| Theorem 11 | `TopComb.SelectionStructures.exists_isBase_mem_convexHull` | proved | A theorem of McGinnis for matroids. |
| Theorem 12 | `TopComb.SelectionStructures.IsSelectionStructure.exists_notMem_of_isCollapsible` | proved | A theorem of Helly for collapsible complexes. |
| Theorem 13 | `TopComb.SelectionStructures.exists_mem_eRk_compl_le_of_convex` | proved | A theorem of Kalai and Meshulam for convex sets. |
| Theorem 14 | `TopComb.SelectionStructures.IsSelectionStructure.exists_notMem_of_isLeray` | proved | A theorem of Helly for Leray complexes. |
| Theorem 15 | `TopComb.SelectionStructures.exists_notMem_of_isAcyclicBelow` | proved | The form with a condition on homology. |
| Theorem 17, real case | `TopComb.SelectionStructures.IsSelectionStructure.exists_transversal` | proved-weaker | A theorem of Goodman and Pollack on transversals for selection structures. The paper has the real and the complex case. |
| Theorem 7 | `TopComb.SelectionStructures.IsSelectionStructure.exists_transversal_of_partition` | proved | A theorem of Dolnikov for selection structures. This is the real case of Theorem 18. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.SelectionStructures.isSelectionStructure_matroidComplex` | [Lean file](../../lib/TopComb/SelectionStructures/Matroid.lean) | [Audit](../../lib/Audit/SelectionStructures.lean) |
| `TopComb.SelectionStructures.isSelectionStructure_rainbowComplex` | [Lean file](../../lib/TopComb/SelectionStructures/Matroid.lean) | [Audit](../../lib/Audit/SelectionStructures.lean) |
| `TopComb.SelectionStructures.isSelectionStructure_graphComplex` | [Lean file](../../lib/TopComb/SelectionStructures/Graph.lean) | [Audit](../../lib/Audit/SelectionStructures.lean) |
| `TopComb.SelectionStructures.isVertexDecomposable_parallelExpansion` | [Lean file](../../lib/TopComb/SelectionStructures/ExpansionDecomposable.lean) | [Audit](../../lib/Audit/SelectionStructures.lean) |
| `TopComb.SelectionStructures.IsSelectionStructure.exists_facet_mem_convexHull` | [Lean file](../../lib/TopComb/SelectionStructures/Komiya.lean) | [Audit](../../lib/Audit/SelectionStructures.lean) |
| `TopComb.SelectionStructures.IsSelectionStructure.exists_zero_mem_convexHull` | [Lean file](../../lib/TopComb/SelectionStructures/Caratheodory.lean) | [Audit](../../lib/Audit/SelectionStructures.lean) |
| `TopComb.SelectionStructures.IsSelectionStructure.exists_iInter_eq_empty_of_convex` | [Lean file](../../lib/TopComb/SelectionStructures/Helly.lean) | [Audit](../../lib/Audit/SelectionStructures.lean) |
| `TopComb.SelectionStructures.isSelectionStructure_chessboard` | [Lean file](../../lib/TopComb/SelectionStructures/Chessboard.lean) | [Audit](../../lib/Audit/SelectionStructures.lean) |
| `TopComb.SelectionStructures.exists_rooks_zero_mem_convexHull` | [Lean file](../../lib/TopComb/SelectionStructures/ChessboardCaratheodory.lean) | [Audit](../../lib/Audit/SelectionStructures.lean) |
| `TopComb.SelectionStructures.isSelectionStructure_matchingComplex` | [Lean file](../../lib/TopComb/SelectionStructures/MatchingUniform.lean) | [Audit](../../lib/Audit/SelectionStructures.lean) |
| `TopComb.SelectionStructures.IsSelectionStructure.exists_facet_mem_convexHull_of_labelling` | [Lean file](../../lib/TopComb/SelectionStructures/Komiya.lean) | [Audit](../../lib/Audit/SelectionStructures.lean) |
| `TopComb.SelectionStructures.exists_isBase_mem_convexHull` | [Lean file](../../lib/TopComb/SelectionStructures/KomiyaMatroid.lean) | [Audit](../../lib/Audit/SelectionStructures.lean) |
| `TopComb.SelectionStructures.IsSelectionStructure.exists_notMem_of_isCollapsible` | [Lean file](../../lib/TopComb/SelectionStructures/Helly.lean) | [Audit](../../lib/Audit/SelectionStructures.lean) |
| `TopComb.SelectionStructures.exists_mem_eRk_compl_le_of_convex` | [Lean file](../../lib/TopComb/SelectionStructures/HellyMatroid.lean) | [Audit](../../lib/Audit/SelectionStructures.lean) |
| `TopComb.SelectionStructures.IsSelectionStructure.exists_notMem_of_isLeray` | [Lean file](../../lib/TopComb/SelectionStructures/Helly.lean) | [Audit](../../lib/Audit/SelectionStructures.lean) |
| `TopComb.SelectionStructures.exists_notMem_of_isAcyclicBelow` | [Lean file](../../lib/TopComb/SelectionStructures/Helly.lean) | [Audit](../../lib/Audit/SelectionStructures.lean) |
| `TopComb.SelectionStructures.IsSelectionStructure.exists_transversal` | [Lean file](../../lib/TopComb/SelectionStructures/Transversal.lean) | [Audit](../../lib/Audit/SelectionStructures.lean) |
| `TopComb.SelectionStructures.IsSelectionStructure.exists_transversal_of_partition` | [Lean file](../../lib/TopComb/SelectionStructures/TransversalDolnikov.lean) | [Audit](../../lib/Audit/SelectionStructures.lean) |

## Differences from the paper

In the definition of a stair the numbers a and b are exchanged in the inequality, as in the figure
of the paper.

Lemma 3 is for pure complexes, and every color occurs in Example 2.

Theorem 8 is proved by induction on stairs, without vertex decomposability.

Theorem 17 is proved with vector fields on a Grassmannian.


## Not formalized

- The complex cases of Theorems 17 and 18.
- Theorem 16, which is a tool of the paper, and Theorem 19.
- The comparison with matroids in Section 7.2.

## Sources consulted

- arXiv:2606.16832v2 (full text)
