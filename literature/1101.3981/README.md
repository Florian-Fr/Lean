# Critical groups of simplicial complexes

Art M. Duval, Caroline J. Klivans, Jeremy L. Martin, *Critical groups of simplicial complexes*,
Annals of Combinatorics 17 (2013), 53–70.

Source: arXiv:1101.3981 — https://arxiv.org/abs/1101.3981

Formalized in this collection; the authors of the paper were not involved.

The critical group of a finite simplicial complex in dimension i is the group of integral i-cycles
modulo the image of the Laplacian. It is the cokernel of a reduced Laplacian, its order is a
weighted number of spanning trees in dimension i + 1, and for a sphere of dimension d with n facets
the critical group in dimension d - 1 is cyclic of order n. Theorems 3.4, 4.1 and 4.6, Corollary
4.2, and Corollary 4.4 with an adjusted range of the product.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.4 | `TopComb.Laplacian.nonempty_criticalGroup_equiv` | proved | If a spanning tree in dimension i has no reduced integral homology in degree i - 1, then the critical group in dimension i is the cokernel of the Laplacian without the rows and columns of the tree. |
| Theorem 3.4, dimension zero | `TopComb.Laplacian.nonempty_criticalGroup_one_equiv` | proved | The critical group in dimension zero is the cokernel of the Laplacian without the row and column of a vertex. |
| Theorem 4.1, eigenvalues | `TopComb.Laplacian.eigenvalueProduct_mul` | proved | The product of the nonzero eigenvalues of the Laplacian in dimension i - 1, multiplied by the square of the order of the homology in degree i - 2, is the product of the weighted numbers of spanning trees in dimensions i and i - 1. |
| Theorem 4.1, reduced Laplacian | `TopComb.Laplacian.simplicial_matrix_tree` | proved | The determinant of the reduced Laplacian is a weighted number of spanning trees up to factors given by the homology. |
| Corollary 4.2 | `TopComb.Laplacian.card_criticalGroup` | proved | Under the condition of Theorem 3.4 the order of the critical group in dimension i is the weighted number of spanning trees in dimension i + 1. |
| Corollary 4.2, dimension zero | `TopComb.Laplacian.card_criticalGroup_one` | proved | The order of the critical group in dimension zero is the number of spanning trees in dimension one. |
| Finiteness | `TopComb.Laplacian.finite_criticalGroup` | proved | Under the condition of Theorem 3.4 the critical group in dimension i is finite if there is a spanning tree in dimension i + 1. |
| Existence of spanning trees | `TopComb.Laplacian.exists_isSpanningTree` | proved | If the reduced integral homology in degree i - 1 is finite, then there is a spanning tree in dimension i. |
| Corollary 4.4 | `TopComb.Laplacian.card_criticalGroup_eq_prod` | proved | If the reduced integral homology also vanishes in all degrees below i, then the order of the critical group in dimension i is the alternating product of the products of nonzero eigenvalues with the indices 0, …, i + 1. |
| Theorem 4.6 | `TopComb.Laplacian.nonempty_criticalGroup_equiv_zmod_of_homeomorph_sphere` | proved | For every triangulation of the sphere of dimension d with n facets the critical group in dimension d - 1 is cyclic of order n. |
| Theorem 4.6 for pseudomanifolds | `TopComb.Laplacian.nonempty_criticalGroup_equiv_zmod` | proved | The same holds for closed pseudomanifolds of dimension d without reduced integral homology in degree d - 1. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Laplacian.nonempty_criticalGroup_equiv` | [Lean file](../../lib/TopComb/CriticalGroups/Basic.lean) | [Audit](../../lib/Audit/CriticalGroups.lean) |
| `TopComb.Laplacian.nonempty_criticalGroup_one_equiv` | [Lean file](../../lib/TopComb/CriticalGroups/Basic.lean) | [Audit](../../lib/Audit/CriticalGroups.lean) |
| `TopComb.Laplacian.eigenvalueProduct_mul` | [Lean file](../../lib/TopComb/CriticalGroups/Order.lean) | [Audit](../../lib/Audit/CriticalGroups.lean) |
| `TopComb.Laplacian.simplicial_matrix_tree` | [Lean file](../../lib/TopComb/Laplacian/MatrixTree.lean) | [Audit](../../lib/Audit/CriticalGroups.lean) |
| `TopComb.Laplacian.card_criticalGroup` | [Lean file](../../lib/TopComb/CriticalGroups/Order.lean) | [Audit](../../lib/Audit/CriticalGroups.lean) |
| `TopComb.Laplacian.card_criticalGroup_one` | [Lean file](../../lib/TopComb/CriticalGroups/Order.lean) | [Audit](../../lib/Audit/CriticalGroups.lean) |
| `TopComb.Laplacian.finite_criticalGroup` | [Lean file](../../lib/TopComb/CriticalGroups/Order.lean) | [Audit](../../lib/Audit/CriticalGroups.lean) |
| `TopComb.Laplacian.exists_isSpanningTree` | [Lean file](../../lib/TopComb/CriticalGroups/Order.lean) | [Audit](../../lib/Audit/CriticalGroups.lean) |
| `TopComb.Laplacian.card_criticalGroup_eq_prod` | [Lean file](../../lib/TopComb/CriticalGroups/Order.lean) | [Audit](../../lib/Audit/CriticalGroups.lean) |
| `TopComb.Laplacian.nonempty_criticalGroup_equiv_zmod_of_homeomorph_sphere` | [Lean file](../../lib/TopComb/CriticalGroups/Spheres.lean) | [Audit](../../lib/Audit/CriticalGroups.lean) |
| `TopComb.Laplacian.nonempty_criticalGroup_equiv_zmod` | [Lean file](../../lib/TopComb/CriticalGroups/Spheres.lean) | [Audit](../../lib/Audit/CriticalGroups.lean) |

## Differences from the paper

Theorem 3.4 is proved with the pairing of chains and cycles, in place of the normal form of Smith.
The complex need not be pure, and only the conditions on the spanning tree are used.

Theorem 4.6 is proved by an explicit isomorphism, the pairing with a cycle that has coefficients 1
and -1 on the facets, in place of a count of spanning trees.

In Corollary 4.4 the product extends over the indices 0 to i + 1, and the reduced integral homology
is assumed to vanish in all degrees below i. For i = 0 the formula is the quotient of the products
with the indices 1 and 0.


## Not formalized

- Remarks 3.5, 4.5 and 4.7 and the examples, in particular the critical groups of a simplex.
- The interpretations by discrete flows and Chow groups in Sections 5 and 6, which contain no
  theorems.

## Sources consulted

- arXiv:1101.3981v2 (full text)
