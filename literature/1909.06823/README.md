# Topological bounds for graph representations over any field

Meysam Alishahi, Frédéric Meunier, *Topological bounds for graph representations over any field*,
arXiv (2019).

Source: arXiv:1909.06823 — https://arxiv.org/abs/1909.06823

Formalized in this collection; the authors of the paper were not involved.

The topological lower bounds for the chromatic number of a graph are also lower bounds for its
orthogonality dimension over every field. Similar bounds hold for the minrank of the complement of
the graph and for representations of the graph over matroids. Theorem 1, Corollaries 2 and 3, Lemmas
4 and 5 and the comparison of the lower bounds in Section 2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, the subgraph | `TopComb.GraphRepresentations.IsIndependentRep.exists_complete_bipartite` | proved | Let G be a finite graph with an edge and t = Xind(Hom(K_2, G)) + 2. For every independent representation of G over a matroid there is a complete bipartite subgraph with sides of sizes ⌊t/2⌋ and ⌈t/2⌉ such that the elements of the vertices on each side are independent. |
| Theorem 1, the rank | `TopComb.GraphRepresentations.IsIndependentRep.half_crossIndex_add_two_le_rank` | proved | A matroid with an independent representation of G has rank at least Xind(Hom(K_2, G))/2 + 2. |
| Corollary 2 | `TopComb.GraphRepresentations.crossIndex_add_two_le_orthogonalityDim` | proved | The orthogonality dimension of a finite graph G with a vertex over any field is at least Xind(Hom(K_2, G)) + 2. |
| Corollary 3 | `TopComb.GraphRepresentations.half_crossIndex_add_two_le_minrank_compl` | proved | The minrank over any field of the complement of a finite graph G with an edge is at least Xind(Hom(K_2, G))/2 + 2. |
| Lemma 4 | `TopComb.CrossIndex.exists_alternating_chain` | proved | Fan's lemma for the cross-index of a free Z_2-poset. |
| Lemma 5 | `TopComb.GraphRepresentations.minrank_compl_eq` | proved | The least dimension of an independent representation of G over a field is the minrank of the complement of G over the field. |
| Section 2, colorability defect | `TopComb.CrossIndex.colorabilityDefect_le_crossIndex` | proved | If G is the Kneser graph of a family of nonempty sets, then the 2-colorability defect of the family is at most Xind(Hom(K_2, G)) + 2. |
| Section 2, Bárány's bound | `TopComb.CrossIndex.le_crossIndex_of_hemispheres` | proved | Bárány's lower bound for the chromatic number of a Kneser graph is at most Xind(Hom(K_2, G)) + 2. |
| Section 2, topological index | `TopComb.CrossIndex.indexLE_crossLevels` | proved | The Z_2-index of the space Hom(K_2, G) is at most the cross-index. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.GraphRepresentations.IsIndependentRep.exists_complete_bipartite` | [Lean file](../../lib/TopComb/Combinatorics/GraphRepresentations.lean) | [Audit](../../lib/Audit/GraphRepresentations.lean) |
| `TopComb.GraphRepresentations.IsIndependentRep.half_crossIndex_add_two_le_rank` | [Lean file](../../lib/TopComb/Combinatorics/GraphRepresentations.lean) | [Audit](../../lib/Audit/GraphRepresentations.lean) |
| `TopComb.GraphRepresentations.crossIndex_add_two_le_orthogonalityDim` | [Lean file](../../lib/TopComb/Combinatorics/GraphRepresentations.lean) | [Audit](../../lib/Audit/GraphRepresentations.lean) |
| `TopComb.GraphRepresentations.half_crossIndex_add_two_le_minrank_compl` | [Lean file](../../lib/TopComb/Combinatorics/GraphRepresentations.lean) | [Audit](../../lib/Audit/GraphRepresentations.lean) |
| `TopComb.CrossIndex.exists_alternating_chain` | [Lean file](../../lib/TopComb/Index/CrossIndex.lean) | [Audit](../../lib/Audit/GraphRepresentations.lean) |
| `TopComb.GraphRepresentations.minrank_compl_eq` | [Lean file](../../lib/TopComb/Combinatorics/GraphRepresentations.lean) | [Audit](../../lib/Audit/GraphRepresentations.lean) |
| `TopComb.CrossIndex.colorabilityDefect_le_crossIndex` | [Lean file](../../lib/TopComb/Index/CrossIndexBounds.lean) | [Audit](../../lib/Audit/GraphRepresentations.lean) |
| `TopComb.CrossIndex.le_crossIndex_of_hemispheres` | [Lean file](../../lib/TopComb/Index/CrossIndexBounds.lean) | [Audit](../../lib/Audit/GraphRepresentations.lean) |
| `TopComb.CrossIndex.indexLE_crossLevels` | [Lean file](../../lib/TopComb/Index/CrossIndexBounds.lean) | [Audit](../../lib/Audit/GraphRepresentations.lean) |

## Differences from the paper

All graphs are finite. The cross-index is defined for finite free Z_2-posets, as the least number of
levels ±1, ..., ±m minus 1.

The orthogonality dimension is defined with the form Σ y_i σ(z_i) for an automorphism σ of the
field. The identity gives the standard form, and the conjugation gives the Hermitian form over the
complex numbers.

The comparison with the colorability defect and with Bárány's bound is cited in the paper. The
formal proof derives both from the Borsuk-Ulam theorem by one weighted map from the poset.


## Not formalized

- Propositions 6 and 8 and Corollary 7, on the complexity of deciding the existence of colorful
  complete bipartite subgraphs and of a condition on representations, are not formalized.

## Sources consulted

- arXiv:1909.06823v2 (full text)
