# Tight infinite matrices

Ron Aharoni, He Guo, *Tight infinite matrices*, arXiv (2023).

Source: arXiv:2301.10312 — https://arxiv.org/abs/2301.10312

Formalized in this collection; the authors of the paper were not involved.

If a possibly infinite system of homogeneous linear equations has only the trivial solution, where
every equation has finitely many variables, then there is an injection from the variables to the
equations such that every variable occurs in its equation. The same method gives a theorem on
matchings in infinite bipartite graphs. All numbered theorems, lemmas and corollaries, Fact 1.5, and
Examples 1.2 and 4.8.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.4 | `TopComb.InfiniteMatrices.IsTight.isLoaded` | proved | For a tight matrix A, with rows of finite support and index sets of any size, there is an injection φ from the columns to the rows with A(φ(j), j) ≠ 0 for all j. |
| Theorem 1.4, second form | `TopComb.InfiniteMatrices.exists_injective_matrix_ne_zero` | proved | The same statement for a matrix given by its entries. |
| Example 1.2, independent columns | `TopComb.InfiniteMatrices.linearIndependent_columns_unitDiff` | proved | The matrix with rows e_0 - e_(i+1) has linearly independent columns. |
| Example 1.2, not tight | `TopComb.InfiniteMatrices.not_isTight_unitDiff` | proved | This matrix is not tight. |
| Example 1.2, not loaded | `TopComb.InfiniteMatrices.not_isLoaded_unitDiff` | proved | This matrix is not loaded. |
| Fact 1.5 | `TopComb.exists_injective_mem_fundCircuit` | proved | For a base B and an independent set H of a finitary matroid there is an injection from H to B that maps every h to an element of the smallest subset of B that spans h. |
| Theorem 1.7 | `TopComb.InfiniteMatrices.exists_solution_of_forall_finset` | proved | A system of linear equations with finitely many variables in each equation is solvable if every finite subsystem is solvable. |
| Lemma 2.1 | `TopComb.InfiniteMatrices.isStubborn_iff` | proved | No solution of Ax = 0 has x_j = 1 if and only if the unit vector e_j is a linear combination of rows. |
| Theorem 2.2 | `TopComb.InfiniteMatrices.isTight_tfae` | proved | A matrix is tight if and only if its rows span the vectors of finite support, and if and only if it has a left inverse with rows of finite support. |
| Corollary 2.3 | `TopComb.InfiniteMatrices.IsTight.lift_mk_le` | proved | A tight matrix has at least as many rows as columns. |
| Lemma 2.4 | `TopComb.InfiniteMatrices.mk_le_mk_of_span_eq_top` | proved | In the space of vectors of finite support a linearly independent set is at most as large as a spanning set. |
| Theorem 2.5, all J | `TopComb.InfiniteMatrices.isProudlyRowDiagonalizable_iff` | proved | For J ⊆ ℕ a matrix is proudly row-diagonalizable if and only if it is tight and the space of linear relations between its rows has at least dimension \|ℕ \ J\|. |
| Theorem 2.5, J = ℕ or J finite | `TopComb.InfiniteMatrices.isProudlyRowDiagonalizable_iff_isTight` | proved | In these cases a matrix is proudly row-diagonalizable if and only if it is tight. |
| Theorem 2.5, finite I | `TopComb.InfiniteMatrices.isTight_iff_exists_rowReduces` | proved | For finite I a matrix is tight if and only if finitely many row operations lead to a proudly diagonal matrix. |
| Theorem 2.5, example, tight | `TopComb.InfiniteMatrices.isTight_shift` | proved | The matrix with rows e_1, e_2, … and columns J = {1, 2, …} ⊆ ℕ is tight. |
| Theorem 2.5, example, row reduction | `TopComb.InfiniteMatrices.not_isProudlyRowDiagonalizable_shift` | proved | This matrix is not proudly row-diagonalizable. |
| Theorem 4.2 | `TopComb.InfiniteMatrices.IsTight.isEspousable` | proved | The bipartite graph of a tight matrix has a matching that covers all columns. |
| Theorem 4.4 | `TopComb.InfiniteMatchings.isEspousable_iff_isUnobstructed_of_countable` | proved | A bipartite graph with a countable side M has a matching that covers M if and only if it has no Podewski–Steffens obstruction. |
| Lemma 4.5 | `TopComb.InfiniteMatchings.IsUnobstructed.exists_remove` | proved | From an unobstructed graph every vertex of M can be removed together with a suitable neighbor such that the rest is unobstructed. |
| Theorem 4.6 | `TopComb.InfiniteMatchings.isEspousable_iff_isUnobstructed` | proved | The equivalence of Theorem 4.4 if every vertex of the other side W has countably many neighbors. |
| Example 4.8, tight | `TopComb.InfiniteMatrices.isTight_staircase` | proved | The matrix of the example is tight. |
| Example 4.8, impediment | `TopComb.InfiniteMatrices.exists_isImpediment_staircase` | proved | The graph of this matrix has an impediment. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.InfiniteMatrices.IsTight.isLoaded` | [Lean file](../../lib/TopComb/InfiniteMatrices/Loaded.lean) | [Audit](../../lib/Audit/TightInfiniteMatrices.lean) |
| `TopComb.InfiniteMatrices.exists_injective_matrix_ne_zero` | [Lean file](../../lib/TopComb/InfiniteMatrices/Loaded.lean) | [Audit](../../lib/Audit/TightInfiniteMatrices.lean) |
| `TopComb.InfiniteMatrices.linearIndependent_columns_unitDiff` | [Lean file](../../lib/TopComb/InfiniteMatrices/AssociatedGraph.lean) | [Audit](../../lib/Audit/TightInfiniteMatrices.lean) |
| `TopComb.InfiniteMatrices.not_isTight_unitDiff` | [Lean file](../../lib/TopComb/InfiniteMatrices/AssociatedGraph.lean) | [Audit](../../lib/Audit/TightInfiniteMatrices.lean) |
| `TopComb.InfiniteMatrices.not_isLoaded_unitDiff` | [Lean file](../../lib/TopComb/InfiniteMatrices/AssociatedGraph.lean) | [Audit](../../lib/Audit/TightInfiniteMatrices.lean) |
| `TopComb.exists_injective_mem_fundCircuit` | [Lean file](../../lib/TopComb/MatroidGeometry/FundamentalCircuitTransversal.lean) | [Audit](../../lib/Audit/TightInfiniteMatrices.lean) |
| `TopComb.InfiniteMatrices.exists_solution_of_forall_finset` | [Lean file](../../lib/TopComb/InfiniteMatrices/Tight.lean) | [Audit](../../lib/Audit/TightInfiniteMatrices.lean) |
| `TopComb.InfiniteMatrices.isStubborn_iff` | [Lean file](../../lib/TopComb/InfiniteMatrices/Tight.lean) | [Audit](../../lib/Audit/TightInfiniteMatrices.lean) |
| `TopComb.InfiniteMatrices.isTight_tfae` | [Lean file](../../lib/TopComb/InfiniteMatrices/Tight.lean) | [Audit](../../lib/Audit/TightInfiniteMatrices.lean) |
| `TopComb.InfiniteMatrices.IsTight.lift_mk_le` | [Lean file](../../lib/TopComb/InfiniteMatrices/Loaded.lean) | [Audit](../../lib/Audit/TightInfiniteMatrices.lean) |
| `TopComb.InfiniteMatrices.mk_le_mk_of_span_eq_top` | [Lean file](../../lib/TopComb/InfiniteMatrices/Tight.lean) | [Audit](../../lib/Audit/TightInfiniteMatrices.lean) |
| `TopComb.InfiniteMatrices.isProudlyRowDiagonalizable_iff` | [Lean file](../../lib/TopComb/InfiniteMatrices/RowReduction.lean) | [Audit](../../lib/Audit/TightInfiniteMatrices.lean) |
| `TopComb.InfiniteMatrices.isProudlyRowDiagonalizable_iff_isTight` | [Lean file](../../lib/TopComb/InfiniteMatrices/RowReduction.lean) | [Audit](../../lib/Audit/TightInfiniteMatrices.lean) |
| `TopComb.InfiniteMatrices.isTight_iff_exists_rowReduces` | [Lean file](../../lib/TopComb/InfiniteMatrices/RowReduction.lean) | [Audit](../../lib/Audit/TightInfiniteMatrices.lean) |
| `TopComb.InfiniteMatrices.isTight_shift` | [Lean file](../../lib/TopComb/InfiniteMatrices/RowReduction.lean) | [Audit](../../lib/Audit/TightInfiniteMatrices.lean) |
| `TopComb.InfiniteMatrices.not_isProudlyRowDiagonalizable_shift` | [Lean file](../../lib/TopComb/InfiniteMatrices/RowReduction.lean) | [Audit](../../lib/Audit/TightInfiniteMatrices.lean) |
| `TopComb.InfiniteMatrices.IsTight.isEspousable` | [Lean file](../../lib/TopComb/InfiniteMatrices/AssociatedGraph.lean) | [Audit](../../lib/Audit/TightInfiniteMatrices.lean) |
| `TopComb.InfiniteMatchings.isEspousable_iff_isUnobstructed_of_countable` | [Lean file](../../lib/TopComb/InfiniteMatchings/PodewskiSteffens.lean) | [Audit](../../lib/Audit/TightInfiniteMatrices.lean) |
| `TopComb.InfiniteMatchings.IsUnobstructed.exists_remove` | [Lean file](../../lib/TopComb/InfiniteMatchings/PodewskiSteffens.lean) | [Audit](../../lib/Audit/TightInfiniteMatrices.lean) |
| `TopComb.InfiniteMatchings.isEspousable_iff_isUnobstructed` | [Lean file](../../lib/TopComb/InfiniteMatchings/PodewskiSteffens.lean) | [Audit](../../lib/Audit/TightInfiniteMatrices.lean) |
| `TopComb.InfiniteMatrices.isTight_staircase` | [Lean file](../../lib/TopComb/InfiniteMatrices/AssociatedGraph.lean) | [Audit](../../lib/Audit/TightInfiniteMatrices.lean) |
| `TopComb.InfiniteMatrices.exists_isImpediment_staircase` | [Lean file](../../lib/TopComb/InfiniteMatrices/AssociatedGraph.lean) | [Audit](../../lib/Audit/TightInfiniteMatrices.lean) |

## Differences from the paper

The entries of the matrices are in a division ring; the paper has real matrices.

Theorem 2.5 is stated for J = ℕ and for finite J, and for general J with a condition on the linear
relations between the rows. An example shows that a condition is needed.

For finite I the sequence of matrices in the definition of reducibility is replaced by finitely many
row operations.

Fact 1.5 is proved for finitary matroids; the paper has finite rank.

Theorems 1.4 and 4.6 are derived from one statement on matchings that are constructed step by step,
with the lemma of Zorn.

Lemma 4.5 and Theorem 1.7, which the paper cites, are proved.


## Not formalized

- The description of critical waves by alternating paths.
- The comparison with the obstructions of Nash-Williams and Wojciechowski.
- Challenge 4.7, which asks for a direct proof.

## Sources consulted

- arXiv:2301.10312v1 (full text)
