# Simple homotopy types of Hom-complexes, neighborhood complexes, Lovász complexes, and atom crosscut complexes

Dmitry N. Kozlov, *Simple homotopy types of Hom-complexes, neighborhood complexes, Lovász complexes,
and atom crosscut complexes*, Topology and its Applications 153 (2006), no. 14, 2445–2454.

Source: arXiv:math/0503613 — https://arxiv.org/abs/math/0503613

Formalized in this collection; the authors of the paper were not involved.

For every finite graph G, the complex Hom(K₂, G), the neighbourhood complex and the Lovász complex
have the same simple homotopy type. The atom crosscut complex of a finite lattice has the simple
homotopy type of the order complex of the proper part of the lattice. Theorems 4.4, 5.2, 6.4 and
7.2, Corollary 5.5 and Proposition 6.2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 4.4 | `TopComb.collapsesTo_loComplex` | proved | The barycentric subdivision of the neighbourhood complex of a finite graph collapses onto the Lovász complex. |
| Theorem 4.4, last clause | `TopComb.sameSimpleHomotopyType_loComplex` | proved | The neighbourhood complex and the Lovász complex have the same simple homotopy type. |
| Theorem 5.2 (a) | `TopComb.collapsesTo_orderComplex_of_isAtomistic` | proved | If every element of a finite lattice is a join of atoms, the barycentric subdivision of the atom crosscut complex collapses onto the order complex of the proper part. |
| Theorem 5.2 (b) | `TopComb.collapsesTo_joinsOfAtoms` | proved | For every finite lattice, the barycentric subdivision of the atom crosscut complex and the order complex of the proper part both collapse onto the order complex of the proper joins of atoms. |
| Theorem 5.2, last clause | `TopComb.sameSimpleHomotopyType_crosscutComplex` | proved | The atom crosscut complex and the order complex of the proper part have the same simple homotopy type. |
| Corollary 5.5 | `TopComb.collapsesTo_partitions_of_disconnectedGraphs` | proved | The barycentric subdivision of the complex of disconnected graphs on n vertices collapses onto the order complex of the proper part of the partition lattice. |
| Proposition 6.2 | `TopComb.CellPoset.collapsesTo_iff_exists_isAcyclic` | proved | A finite CW complex collapses onto a subcomplex if and only if there is an acyclic matching of regular pairs whose critical cells are those of the subcomplex. |
| Theorem 6.4 | `TopComb.collapsesTo_orderComplex_of_bounded_below` | proved | The complex of the sets with a lower bound different from 0 collapses onto the order complex of the proper part of the lattice. |
| Theorem 7.2 | `TopComb.sameSimpleHomotopyType_hom_edge` | proved | For every finite graph G, possibly with loops, Hom(K₂, G) and the neighbourhood complex have the same simple homotopy type. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.collapsesTo_loComplex` | [Lean file](../../lib/TopComb/Hom/NeighborhoodCollapses.lean) | [Audit](../../lib/Audit/NeighborhoodCollapses.lean) |
| `TopComb.sameSimpleHomotopyType_loComplex` | [Lean file](../../lib/TopComb/Hom/NeighborhoodCollapses.lean) | [Audit](../../lib/Audit/NeighborhoodCollapses.lean) |
| `TopComb.collapsesTo_orderComplex_of_isAtomistic` | [Lean file](../../lib/TopComb/Hom/NeighborhoodCollapses.lean) | [Audit](../../lib/Audit/NeighborhoodCollapses.lean) |
| `TopComb.collapsesTo_joinsOfAtoms` | [Lean file](../../lib/TopComb/Hom/NeighborhoodCollapses.lean) | [Audit](../../lib/Audit/NeighborhoodCollapses.lean) |
| `TopComb.sameSimpleHomotopyType_crosscutComplex` | [Lean file](../../lib/TopComb/Hom/NeighborhoodCollapses.lean) | [Audit](../../lib/Audit/NeighborhoodCollapses.lean) |
| `TopComb.collapsesTo_partitions_of_disconnectedGraphs` | [Lean file](../../lib/TopComb/Hom/NeighborhoodCollapses.lean) | [Audit](../../lib/Audit/NeighborhoodCollapses.lean) |
| `TopComb.CellPoset.collapsesTo_iff_exists_isAcyclic` | [Lean file](../../lib/TopComb/Morse/CollapseSequence.lean) | [Audit](../../lib/Audit/NeighborhoodCollapses.lean) |
| `TopComb.collapsesTo_orderComplex_of_bounded_below` | [Lean file](../../lib/TopComb/Hom/NeighborhoodCollapses.lean) | [Audit](../../lib/Audit/NeighborhoodCollapses.lean) |
| `TopComb.sameSimpleHomotopyType_hom_edge` | [Lean file](../../lib/TopComb/Hom/NeighborhoodCollapses.lean) | [Audit](../../lib/Audit/NeighborhoodCollapses.lean) |

## Differences from the paper

The polyhedral complex Hom(K₂, G) is represented by its barycentric subdivision.

Theorem 7.2 is proved with the projection (A, B) ↦ A, whose fibres are collapsible, in place of the
crosscut complex of the cells of Hom(K₂, G).

In Theorem 5.2 (b) the poset consists of the joins of atoms that are different from the least and
the greatest element of the lattice.


## Not formalized

- The collapses for general crosscuts in Section 5, and the conjectures there.

## Sources consulted

- arXiv:math/0503613v3 (full text)
