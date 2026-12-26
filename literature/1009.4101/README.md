# A new perspective on k-triangulations

Christian Stump, *A new perspective on k-triangulations*, arXiv preprint; to appear in J. Combin.
Theory Ser. A (2010).

Source: arXiv:1009.4101 — https://arxiv.org/abs/1009.4101

Formalized in this collection; the authors of the paper were not involved.

The complex of the sets of diagonals of a convex polygon without k + 1 pairwise crossing ones is a
subword complex of a symmetric group. The identification with a subword complex (Theorem 2.1) and
the resulting structure of the complex (Statement 1.3 and Corollary 2.2, Theorem 1.1).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.1 | `TopComb.multitriangulationComplex_eq_subwordComplex` | proved | For n = 2k + r + 2 the complex of the sets of k-relevant diagonals of the n-gon without k + 1 pairwise crossing ones is the subword complex of the word of all these diagonals for the longest element of the symmetric group on n − 2k elements. |
| Theorem 1.1 (A. Dress, J. Koolen and V. Moulton; T. Nakamigawa), equal cardinality | `TopComb.isPure_multitriangulationComplex` | proved | All maximal sets of k-relevant diagonals without k + 1 pairwise crossing ones have the same number of elements. |
| Statement 1.3 (J. Jonsson) and Corollary 2.2, shelling | `TopComb.isVertexDecomposable_multitriangulationComplex` | proved | The complex is vertex decomposable for n ≥ 2k + 2. |
| Statement 1.3 (J. Jonsson) and Corollary 2.2, sphere | `TopComb.isCombinatorialSphere_multitriangulationComplex` | proved | For k ≥ 1 and n ≥ 2k + 2 the complex is a combinatorial sphere of dimension k(n − 2k − 1) − 1. In particular every maximal face has k(n − 2k − 1) elements. |
| Statement 1.3 and Corollary 2.2, as a homeomorphism | `TopComb.nonempty_homeomorph_sphere_multitriangulationComplex` | proved | The polyhedron is homeomorphic to the unit sphere of this dimension. |
| The number of vertices, Section 1 | `TopComb.card_relevantDiagonals` | proved | The number of the k-relevant diagonals. |
| The case k = 1 | `TopComb.map_mem_multitriangulationComplex_one_iff` | proved | For k = 1 the faces are the dissections of the polygon. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.multitriangulationComplex_eq_subwordComplex` | [Lean file](../../lib/TopComb/SubwordComplexes/Multitriangulations.lean) | [Audit](../../lib/Audit/SubwordComplexes.lean) |
| `TopComb.isPure_multitriangulationComplex` | [Lean file](../../lib/TopComb/SubwordComplexes/Multitriangulations.lean) | [Audit](../../lib/Audit/SubwordComplexes.lean) |
| `TopComb.isVertexDecomposable_multitriangulationComplex` | [Lean file](../../lib/TopComb/SubwordComplexes/Multitriangulations.lean) | [Audit](../../lib/Audit/SubwordComplexes.lean) |
| `TopComb.isCombinatorialSphere_multitriangulationComplex` | [Lean file](../../lib/TopComb/SubwordComplexes/Multitriangulations.lean) | [Audit](../../lib/Audit/SubwordComplexes.lean) |
| `TopComb.nonempty_homeomorph_sphere_multitriangulationComplex` | [Lean file](../../lib/TopComb/SubwordComplexes/Multitriangulations.lean) | [Audit](../../lib/Audit/SubwordComplexes.lean) |
| `TopComb.card_relevantDiagonals` | [Lean file](../../lib/TopComb/SubwordComplexes/Multitriangulations.lean) | [Audit](../../lib/Audit/SubwordComplexes.lean) |
| `TopComb.map_mem_multitriangulationComplex_one_iff` | [Lean file](../../lib/TopComb/SubwordComplexes/Multitriangulations.lean) | [Audit](../../lib/Audit/SubwordComplexes.lean) |

## Differences from the paper

The paper uses the symmetric group on n − k elements, the permutation that reverses the last n − 2k
values, and a word that contains all diagonals of a staircase shape. Lean uses the symmetric group
on n − 2k elements, its longest element, and the word of the k-relevant diagonals only.

The complex consists of the k-relevant diagonals. The other diagonals lie in every maximal set.

The polygon has at least 2k + 2 vertices. For n = 2k + 1 there are no k-relevant diagonals.


## Not formalized

- Theorem 1.2 (J. Jonsson; C. Krattenthaler) and Corollary 2.3: the number of k-triangulations as a
  determinant of Catalan numbers.
- Theorem 3.2: the bijection between k-triangulations and reduced pipe dreams.
- Corollary 3.3: the number of k-triangulations as the value of a Schubert polynomial.

## Sources consulted

- https://arxiv.org/abs/1009.4101v2 (full text; Theorems 1.1, 1.2, 1.5, 1.6, 2.1 and 3.2, Statement
  1.3, Corollaries 2.2, 2.3 and 3.3)
