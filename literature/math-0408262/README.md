# A simple proof for folds on both sides in complexes of graph homomorphisms

Dmitry N. Kozlov, *A simple proof for folds on both sides in complexes of graph homomorphisms*,
Proc. Amer. Math. Soc. 134 (2006), no. 5, 1265–1270.

Source: arXiv:math/0408262 — https://arxiv.org/abs/math/0408262

Formalized in this collection; the authors of the paper were not involved.

If a vertex v of a graph G folds to another vertex, then the complexes of homomorphisms from G and
to G collapse to those for G - v. The proof uses closure operators on posets. Theorem 2.1 and
Theorem 3.3 with all its parts.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.1 | `TopComb.Nerve.collapsesTo_range_of_descending` | proved | For a descending closure operator φ on a finite poset P the order complex of P collapses to the order complex of φ(P). |
| Theorem 2.1, ascending | `TopComb.Nerve.collapsesTo_range_of_ascending` | proved | The same for ascending closure operators. |
| Theorem 3.3, first argument | `TopComb.collapsesTo_orderComplex_homCell_of_fold` | proved | The barycentric subdivision of Hom(G, H) collapses to that of Hom(G - v, H). |
| Theorem 3.3, second argument | `TopComb.reflTransGen_elementaryCellCollapse_homCell_of_fold` | proved | The complex Hom(H, G) collapses to Hom(H, G - v) by elementary collapses of its cells. |
| Theorem 3.3, the map i_H | `TopComb.homotopicRel_comap_of_fold` | proved | The restriction Hom(G, H) → Hom(G - v, H) is a strong deformation retraction. |
| Theorem 3.3, the map f^H | `TopComb.homotopicRel_map_of_fold` | proved | The map Hom(H, G) → Hom(H, G - v) given by the folding homomorphism is a strong deformation retraction. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Nerve.collapsesTo_range_of_descending` | [Lean file](../../lib/TopComb/Nerve/ClosureCollapse.lean) | [Audit](../../lib/Audit/FoldDeformation.lean) |
| `TopComb.Nerve.collapsesTo_range_of_ascending` | [Lean file](../../lib/TopComb/Nerve/ClosureCollapse.lean) | [Audit](../../lib/Audit/FoldDeformation.lean) |
| `TopComb.collapsesTo_orderComplex_homCell_of_fold` | [Lean file](../../lib/TopComb/Hom/FoldDeformation.lean) | [Audit](../../lib/Audit/FoldDeformation.lean) |
| `TopComb.reflTransGen_elementaryCellCollapse_homCell_of_fold` | [Lean file](../../lib/TopComb/Hom/FoldDeformation.lean) | [Audit](../../lib/Audit/FoldDeformation.lean) |
| `TopComb.homotopicRel_comap_of_fold` | [Lean file](../../lib/TopComb/Hom/FoldDeformation.lean) | [Audit](../../lib/Audit/FoldDeformation.lean) |
| `TopComb.homotopicRel_map_of_fold` | [Lean file](../../lib/TopComb/Hom/FoldDeformation.lean) | [Audit](../../lib/Audit/FoldDeformation.lean) |

## Differences from the paper

The graphs and posets are finite.

The strong deformation retractions move along segments in the realizations by probability vectors;
they are not derived from the collapses.


## Not formalized

- The remarks on other complexes and on the history.

## Sources consulted

- arXiv:math/0408262v2 (full text)
