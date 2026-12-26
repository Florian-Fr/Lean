# Simplicial matrix-tree theorems

Art M. Duval, Caroline J. Klivans, Jeremy L. Martin, *Simplicial matrix-tree theorems*, Trans. Amer.
Math. Soc. 361 (2009), no. 11, 6073–6114 (2008).

Source: arXiv:0802.2576 — https://arxiv.org/abs/0802.2576

Formalized in this collection; the authors of the paper were not involved.

The matrix-tree theorem for simplicial complexes of every dimension, and the weighted enumeration of
the spanning trees of shifted complexes. The simplicial matrix-tree theorem and its weighted version
(Theorems 1.3 and 1.4).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorems 1.3(2) and 1.4(2) | `TopComb.Laplacian.simplicial_matrix_tree` | proved | The determinant of the reduced weighted Laplacian counts the spanning trees T with the weight ∏ x_t times the square of the order of their top torsion homology, for complexes of dimension at least two. |
| Theorems 1.3(2) and 1.4(2), all dimensions | `TopComb.Laplacian.det_reducedLaplacian` | proved | The same with the constant for the removed faces written as the order of a torsion group. |
| Theorems 1.3(1) and 1.4(1) | `TopComb.Laplacian.card_sq_mul_coeff_charpoly` | proved | A coefficient of the characteristic polynomial of the Laplacian, which is up to sign the product of the nonzero eigenvalues, in terms of the spanning trees in two successive dimensions. |
| Propositions 4.1 and 4.2 | `TopComb.Laplacian.natAbs_det_minor` | proved | The maximal minors of the boundary matrix as orders of homology groups. The minor vanishes if the group is infinite. |
| Proposition 3.5 (compare) | `TopComb.Laplacian.IsSpanningTree.card_le` | proved-weaker | Spanning trees have the largest number of faces among the sets of faces without cycles. |
| Formula (5) (G. Kalai) | `TopComb.Laplacian.sum_sq_card_redHom_simplex` | proved | The weighted number of the spanning trees of the simplex on N vertices is N^C(N − 2, d). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Laplacian.simplicial_matrix_tree` | [Lean file](../../lib/TopComb/Laplacian/MatrixTree.lean) | [Audit](../../lib/Audit/CombinatorialLaplacian.lean) |
| `TopComb.Laplacian.det_reducedLaplacian` | [Lean file](../../lib/TopComb/Laplacian/MatrixTree.lean) | [Audit](../../lib/Audit/CombinatorialLaplacian.lean) |
| `TopComb.Laplacian.card_sq_mul_coeff_charpoly` | [Lean file](../../lib/TopComb/Laplacian/TreeEigenvalues.lean) | [Audit](../../lib/Audit/CombinatorialLaplacian.lean) |
| `TopComb.Laplacian.natAbs_det_minor` | [Lean file](../../lib/TopComb/Laplacian/MatrixTree.lean) | [Audit](../../lib/Audit/CombinatorialLaplacian.lean) |
| `TopComb.Laplacian.IsSpanningTree.card_le` | [Lean file](../../lib/TopComb/Laplacian/TreeEigenvalues.lean) | [Audit](../../lib/Audit/CombinatorialLaplacian.lean) |
| `TopComb.Laplacian.sum_sq_card_redHom_simplex` | [Lean file](../../lib/TopComb/Laplacian/Kalai.lean) | [Audit](../../lib/Audit/CombinatorialLaplacian.lean) |

## Differences from the paper

The paper multiplies the columns of the boundary matrix by variables x_F, so that a tree has the
weight ∏ x_F². Lean has the weight ∏ x_t with elements of any commutative ring.

A set of faces of dimension d is a spanning tree in Lean if it carries no nonzero cycle and the
homology in degree d − 1 is finite.

The product of the nonzero eigenvalues is replaced by the corresponding coefficient of the
characteristic polynomial. The formulas are multiplied out, so that no division occurs.


## Not formalized

- Theorem 1.5: the eigenvalues of the algebraic finely weighted Laplacian of a shifted complex.
- Theorem 1.6: the weighted number of spanning trees of a shifted complex as a product.
- Corollaries 8.9, 8.10 and 9.2 on shifted complexes, and the consequences for threshold graphs,
  matroids and colorful complexes.

## Sources consulted

- https://arxiv.org/abs/0802.2576v2 (full text; Theorems 1.3, 1.4, 1.5 and 1.6, Propositions 3.5,
  4.1 and 4.2, Corollaries 8.9, 8.10 and 9.2)
