# Computing Persistent Relative Homology

Christian Lentz, Gregory Henselman-Petrusek, Lori Ziegelmeier, *Computing Persistent Relative
Homology*, preprint (2026).

Source: arXiv:2602.03163 — https://arxiv.org/abs/2602.03163

Formalized in this collection; the authors of the paper were not involved.

A nested pair of filtrations has relative homology at every scale, and the inclusions make it a
persistence module. The paper computes its barcode together with a relative cycle for every bar. Two
matrix factorizations give one basis of the chain space that is adapted to the relative cycles and
to the relative boundaries at all scales. The end points of the bars are read from the pivots. The
algorithm with two matrix factorizations in Section 8: Theorems 6 to 14, with Lemmas 2 and 3 and the
existence of the factorizations.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 14 | `TopComb.RelativePersistence.Reduction.decomposition` | proved | The intervals that the algorithm returns form an interval decomposition of the persistent relative homology. |
| Theorem 14, representatives | `TopComb.RelativePersistence.Reduction.decomposition_basis` | proved | At every time in a bar, the basis vector of the bar is the class of one and the same column of the final product. |
| Theorem 14 and Algorithm 1 | `TopComb.RelativePersistence.exists_barcode` | proved | Every nested pair of filtrations of a finite based chain space admits the two factorizations, with the order on the cells that the algorithm prescribes, and their output is an interval decomposition with representatives. |
| Theorem 14, ranks | `TopComb.RelativePersistence.Reduction.rank` | proved | The rank of the map from time s to time t is the number of returned bars that contain both times. |
| Theorem 14, independence | `TopComb.RelativePersistence.Reduction.barcode_equiv` | proved | The returned barcode does not depend on the choices in the two factorizations. |
| Theorem 6 | `TopComb.RelativePersistence.FirstStage.cycles_eq` | proved | The columns of S whose birth is at most t span the relative cycles at time t. |
| Theorem 7 | `TopComb.RelativePersistence.FirstStage.boundaries_eq` | proved | The columns of T whose time is at most t span the relative boundaries at time t. |
| Theorem 8 | `TopComb.RelativePersistence.Reduction.boundaries_eq` | proved | The columns of the final product contain bases of all spaces of relative boundaries. |
| Theorem 9 | `TopComb.RelativePersistence.Reduction.cycles_eq` | proved | The columns of the final product contain bases of all spaces of relative cycles. |
| Theorem 9, permutation | `TopComb.RelativePersistence.Reduction.pivot_iff` | proved | The nonzero entries of the second matching matrix are given by one permutation. |
| Theorem 10 | `TopComb.RelativePersistence.Reduction.boundary_time` | proved | The time at which a column of the final product becomes a relative boundary is the time of the corresponding column of T. |
| Theorem 11 | `TopComb.RelativePersistence.Reduction.cycle_time` | proved | The time at which a column of the final product becomes a relative cycle is the time of the corresponding column of S. |
| Theorem 12 | `TopComb.RelativePersistence.FirstStage.birth_isLeast` | proved | The birth that is read from the first factorization is the first time at which the column of S is a relative cycle. |
| Theorem 12, columns with a pivot | `TopComb.RelativePersistence.FirstStage.birth_of_pivot` | proved | If the column of M has a pivot, the birth is the maximum of the two entry times. |
| Theorem 12, zero columns | `TopComb.RelativePersistence.FirstStage.birth_of_zero` | proved | If the column of M is zero, the birth is the entry time of the cell in the larger filtration. |
| Theorem 13 | `TopComb.RelativePersistence.FirstStage.death_isLeast` | proved | The death that is read from the first factorization is the first time at which the column of T is a relative boundary. |
| Theorem 13, rows with a pivot | `TopComb.RelativePersistence.FirstStage.death_of_pivot` | proved | If the row of M has a pivot, the death is the minimum of the two entry times. |
| Theorem 13, zero rows | `TopComb.RelativePersistence.FirstStage.death_of_zero` | proved | If the row of M is zero, the death is the entry time of the cell in the smaller filtration. |
| Lemma 2 | `TopComb.RelativePersistence.UMatch.compatible` | proved | A factorization of the matrix that compares two bases gives one basis that is adapted to both filtrations. |
| Lemma 3(a) | `TopComb.RelativePersistence.UMatch.disjoint` | proved | For a square matrix with square zero, no index is the row of one pivot and the column of another. |
| Lemma 3(b) | `TopComb.RelativePersistence.UMatch.range_eq` | proved | The columns of T at the pivot rows span the image. |
| Lemma 3(c) | `TopComb.RelativePersistence.UMatch.ker_eq` | proved | The columns of S at the columns without pivot span the kernel. |
| Definition 1, existence | `TopComb.RelativePersistence.exists_matrix_umatch` | proved | Every matrix over a field has a factorization TM = DS with a matching matrix M and invertible upper triangular matrices T and S with ones on the diagonal. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.RelativePersistence.Reduction.decomposition` | [Lean file](../../lib/TopComb/RelativePersistence/Main.lean) | [Audit](../../lib/Audit/RelativePersistence.lean) |
| `TopComb.RelativePersistence.Reduction.decomposition_basis` | [Lean file](../../lib/TopComb/RelativePersistence/Main.lean) | [Audit](../../lib/Audit/RelativePersistence.lean) |
| `TopComb.RelativePersistence.exists_barcode` | [Lean file](../../lib/TopComb/RelativePersistence/Main.lean) | [Audit](../../lib/Audit/RelativePersistence.lean) |
| `TopComb.RelativePersistence.Reduction.rank` | [Lean file](../../lib/TopComb/RelativePersistence/Main.lean) | [Audit](../../lib/Audit/RelativePersistence.lean) |
| `TopComb.RelativePersistence.Reduction.barcode_equiv` | [Lean file](../../lib/TopComb/RelativePersistence/Main.lean) | [Audit](../../lib/Audit/RelativePersistence.lean) |
| `TopComb.RelativePersistence.FirstStage.cycles_eq` | [Lean file](../../lib/TopComb/RelativePersistence/FirstStage.lean) | [Audit](../../lib/Audit/RelativePersistence.lean) |
| `TopComb.RelativePersistence.FirstStage.boundaries_eq` | [Lean file](../../lib/TopComb/RelativePersistence/FirstStage.lean) | [Audit](../../lib/Audit/RelativePersistence.lean) |
| `TopComb.RelativePersistence.Reduction.boundaries_eq` | [Lean file](../../lib/TopComb/RelativePersistence/SecondStage.lean) | [Audit](../../lib/Audit/RelativePersistence.lean) |
| `TopComb.RelativePersistence.Reduction.cycles_eq` | [Lean file](../../lib/TopComb/RelativePersistence/SecondStage.lean) | [Audit](../../lib/Audit/RelativePersistence.lean) |
| `TopComb.RelativePersistence.Reduction.pivot_iff` | [Lean file](../../lib/TopComb/RelativePersistence/SecondStage.lean) | [Audit](../../lib/Audit/RelativePersistence.lean) |
| `TopComb.RelativePersistence.Reduction.boundary_time` | [Lean file](../../lib/TopComb/RelativePersistence/SecondStage.lean) | [Audit](../../lib/Audit/RelativePersistence.lean) |
| `TopComb.RelativePersistence.Reduction.cycle_time` | [Lean file](../../lib/TopComb/RelativePersistence/SecondStage.lean) | [Audit](../../lib/Audit/RelativePersistence.lean) |
| `TopComb.RelativePersistence.FirstStage.birth_isLeast` | [Lean file](../../lib/TopComb/RelativePersistence/FirstStage.lean) | [Audit](../../lib/Audit/RelativePersistence.lean) |
| `TopComb.RelativePersistence.FirstStage.birth_of_pivot` | [Lean file](../../lib/TopComb/RelativePersistence/FirstStage.lean) | [Audit](../../lib/Audit/RelativePersistence.lean) |
| `TopComb.RelativePersistence.FirstStage.birth_of_zero` | [Lean file](../../lib/TopComb/RelativePersistence/FirstStage.lean) | [Audit](../../lib/Audit/RelativePersistence.lean) |
| `TopComb.RelativePersistence.FirstStage.death_isLeast` | [Lean file](../../lib/TopComb/RelativePersistence/FirstStage.lean) | [Audit](../../lib/Audit/RelativePersistence.lean) |
| `TopComb.RelativePersistence.FirstStage.death_of_pivot` | [Lean file](../../lib/TopComb/RelativePersistence/FirstStage.lean) | [Audit](../../lib/Audit/RelativePersistence.lean) |
| `TopComb.RelativePersistence.FirstStage.death_of_zero` | [Lean file](../../lib/TopComb/RelativePersistence/FirstStage.lean) | [Audit](../../lib/Audit/RelativePersistence.lean) |
| `TopComb.RelativePersistence.UMatch.compatible` | [Lean file](../../lib/TopComb/RelativePersistence/Matching.lean) | [Audit](../../lib/Audit/RelativePersistence.lean) |
| `TopComb.RelativePersistence.UMatch.disjoint` | [Lean file](../../lib/TopComb/RelativePersistence/Matching.lean) | [Audit](../../lib/Audit/RelativePersistence.lean) |
| `TopComb.RelativePersistence.UMatch.range_eq` | [Lean file](../../lib/TopComb/RelativePersistence/Matching.lean) | [Audit](../../lib/Audit/RelativePersistence.lean) |
| `TopComb.RelativePersistence.UMatch.ker_eq` | [Lean file](../../lib/TopComb/RelativePersistence/Matching.lean) | [Audit](../../lib/Audit/RelativePersistence.lean) |
| `TopComb.RelativePersistence.exists_matrix_umatch` | [Lean file](../../lib/TopComb/RelativePersistence/Matrix.lean) | [Audit](../../lib/Audit/RelativePersistence.lean) |

## Differences from the paper

Theorem 14 is new in the paper. The formal proof follows the paper. For Theorems 6 and 7 the paper
quotes a theorem from earlier work on these factorizations, and the formal proof shows the two
statements directly. The existence of the factorizations, which the paper quotes, is proved by
column reduction.

The input is a finite based vector space with a boundary map of square zero and two nested
filtrations by coordinate subspaces. The cellular chain complex of a space and the comparison with
its singular relative homology are not constructed.

The formal statements concern the total chain space. A bar carries no homological degree.

The times form an arbitrary linear order with one additional last time, which corresponds to α_{N+1}
in the paper.

In Theorem 12 the case of a zero column is a separate statement, in accordance with the text of the
paper.

Lemma 2 is proved for a family of columns of arbitrary finite size, without the condition m ≤ n.


## Not formalized

- The algorithm with mapping cones: Section 6, Proposition 15 and Theorem 16.
- Example 5 and the comparison with cokernels of maps on persistent homology.
- The bounds for the running time and the variant with row operations in Appendix A.
- The implementation and its examples in Section 9.

## Sources consulted

- arXiv:2602.03163v2 (full text)
