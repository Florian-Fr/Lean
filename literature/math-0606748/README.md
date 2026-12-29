# An explicit construction for neighborly centrally symmetric polytopes

Julian Pfeifle, *An explicit construction for neighborly centrally symmetric polytopes*, arXiv
(2006).

Source: arXiv:math/0606748 — https://arxiv.org/abs/math/0606748

Formalized in this collection; the authors of the paper were not involved.

A centrally symmetric polytope is k-neighborly if every set of k vertices without antipodal pairs is
the vertex set of a face. The paper constructs from every Hadamard matrix of order d ≥ 4 a centrally
symmetric polytope of dimension d with 4d vertices that is ⌊√d/2⌋-neighborly. Theorem 1, the
characterizations in Lemma 2, Proposition 3 and Theorem 5, and Proposition 6.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.Polytopes.isCsNeighborly_hadamardPolytope` | proved | For a Hadamard matrix of order d ≥ 4 with columns h_j and k = ⌊√d/2⌋ the convex hull of the points ±e_i and ±h_j/(2k) is a centrally symmetric polytope of dimension d with 4d vertices, and it is j-neighborly for all j ≤ k. |
| Theorem 1, the choice of the factor | `TopComb.Polytopes.isCsNeighborly_hadamardPolytope_of_le` | proved | The same holds for the points ±e_i and ±α h_j for every α with 2k/d ≤ α ≤ 1/(2k). |
| Section 1, an infinite series | `TopComb.Polytopes.isCsNeighborly_hadamardPolytope_sylvesterMatrix` | proved | For d = 2^e with e ≥ 2 the Hadamard matrix of Sylvester gives such a polytope. |
| Section 1, Hadamard matrices of order 2^e | `TopComb.isHadamard_sylvesterMatrix` | proved | The iterated Kronecker products of the matrix with rows (1, 1) and (1, -1) are Hadamard matrices. |
| Lemma 2 (Linial and Novik) | `TopComb.Polytopes.isNeighborlyCsTransform_iff_not_isDominant` | proved | Let 1 ≤ k ≤ m = n + d. A family of m points of ℝ^n is a cs-transform of the vertex set of a k-neighborly centrally symmetric polytope of dimension d with 2m vertices if and only if it has no dominant subsets of size k. |
| Lemma 2, without the choice of a transform | `TopComb.Polytopes.isCsNeighborly_csHull_iff` | proved | For 1 ≤ k ≤ m the convex hull of ±v_1, ..., ±v_m has 2m vertices and is k-neighborly if and only if in every linear dependence x ≠ 0 of the v_i the sum of any k of the numbers \|x_i\| is less than half of the sum of all of them. |
| Proposition 3, with the interior of the projected cube | `TopComb.Polytopes.isNeighborlyCsTransform_iff_image_subset_interior` | proved | Points w_1, ..., w_m that span ℝ^n are such a transform if and only if the orthogonal projection to the space L of the vectors (⟨w_i, u⟩) maps the convex hull of the sign vectors with k nonzero entries into the interior, relative to L, of the projection of the cube [-1/2, 1/2]^m. |
| Theorem 5, for a given matrix | `TopComb.Polytopes.isNeighborlyCsTransform_transformRows_iff` | proved | For a real d × n matrix A the columns of (I, A) and their negatives are the 2(n + d) vertices of a k-neighborly polytope if and only if there is a matrix M' with entries of absolute value less than 1/2 that satisfies (E + M)A = F + N and whose rows come from the linear combinations of the paper. |
| Theorem 5, existence | `TopComb.Polytopes.exists_isCsNeighborly_iff_exists_matrix` | proved | For 1 ≤ k ≤ n + d a k-neighborly centrally symmetric polytope of dimension d with 2(n + d) vertices exists if and only if there are matrices A and M' with these properties. |
| Section 2, the normal form of transforms | `TopComb.Polytopes.exists_transformRows_eq` | proved | Up to the numbering and linear isomorphisms every cs-transform consists of the rows of the matrix with the blocks -A and I. |
| Section 2, the number of rows | `TopComb.Polytopes.card_signRow` | proved | There are 2^k C(m, k) sign vectors of length m with exactly k nonzero entries. |
| Proposition 6 | `TopComb.Polytopes.transpose_mul_signRowBlock` | proved | The blocks satisfy E_l^T E_l = 2^k C(d - 1, l - 1) C(d, k - l) I and E_l^T F_{k-l} = 0. |
| A larger range of k (not in the paper) | `TopComb.Polytopes.isCsNeighborly_hadamardPolytope_sqrt` | proved | For α = 1/√d the polytope is j-neighborly for all j ≤ k, for every k ≥ 1 with k < (1 + √d)/2. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Polytopes.isCsNeighborly_hadamardPolytope` | [Lean file](../../lib/TopComb/Polytopes/HadamardPolytopes.lean) | [Audit](../../lib/Audit/CsNeighborlyPolytopes.lean) |
| `TopComb.Polytopes.isCsNeighborly_hadamardPolytope_of_le` | [Lean file](../../lib/TopComb/Polytopes/HadamardPolytopes.lean) | [Audit](../../lib/Audit/CsNeighborlyPolytopes.lean) |
| `TopComb.Polytopes.isCsNeighborly_hadamardPolytope_sylvesterMatrix` | [Lean file](../../lib/TopComb/Polytopes/HadamardPolytopes.lean) | [Audit](../../lib/Audit/CsNeighborlyPolytopes.lean) |
| `TopComb.isHadamard_sylvesterMatrix` | [Lean file](../../lib/TopComb/LinAlg/SylvesterMatrices.lean) | [Audit](../../lib/Audit/CsNeighborlyPolytopes.lean) |
| `TopComb.Polytopes.isNeighborlyCsTransform_iff_not_isDominant` | [Lean file](../../lib/TopComb/Polytopes/CsTransforms.lean) | [Audit](../../lib/Audit/CsNeighborlyPolytopes.lean) |
| `TopComb.Polytopes.isCsNeighborly_csHull_iff` | [Lean file](../../lib/TopComb/Polytopes/CsNeighborly.lean) | [Audit](../../lib/Audit/CsNeighborlyPolytopes.lean) |
| `TopComb.Polytopes.isNeighborlyCsTransform_iff_image_subset_interior` | [Lean file](../../lib/TopComb/Polytopes/CsTransforms.lean) | [Audit](../../lib/Audit/CsNeighborlyPolytopes.lean) |
| `TopComb.Polytopes.isNeighborlyCsTransform_transformRows_iff` | [Lean file](../../lib/TopComb/Polytopes/CsMatrixEquation.lean) | [Audit](../../lib/Audit/CsNeighborlyPolytopes.lean) |
| `TopComb.Polytopes.exists_isCsNeighborly_iff_exists_matrix` | [Lean file](../../lib/TopComb/Polytopes/CsMatrixEquation.lean) | [Audit](../../lib/Audit/CsNeighborlyPolytopes.lean) |
| `TopComb.Polytopes.exists_transformRows_eq` | [Lean file](../../lib/TopComb/Polytopes/CsMatrixEquation.lean) | [Audit](../../lib/Audit/CsNeighborlyPolytopes.lean) |
| `TopComb.Polytopes.card_signRow` | [Lean file](../../lib/TopComb/Polytopes/SignVectorMatrices.lean) | [Audit](../../lib/Audit/CsNeighborlyPolytopes.lean) |
| `TopComb.Polytopes.transpose_mul_signRowBlock` | [Lean file](../../lib/TopComb/Polytopes/SignVectorMatrices.lean) | [Audit](../../lib/Audit/CsNeighborlyPolytopes.lean) |
| `TopComb.Polytopes.isCsNeighborly_hadamardPolytope_sqrt` | [Lean file](../../lib/TopComb/Polytopes/HadamardPolytopes.lean) | [Audit](../../lib/Audit/CsNeighborlyPolytopes.lean) |

## Differences from the paper

Proposition 3 is stated with the interior, relative to L, of the projection of the cube in place of
the projection itself, in accordance with the strict inequality that precedes the proposition in the
paper. For n = d = k = 1 and two points equal to 1 the two projections coincide, and there is no
polytope of dimension 1 with four vertices.

In Theorem 5 the entries of M' have absolute value less than 1/2, and the coefficient of the last
row in the linear combination is positive. The printed conditions are ≤ 1/2 and ≥ 0. The same
example shows the difference.

Lemma 2, Proposition 3 and Theorem 5 assume 1 ≤ k ≤ m. The points of a transform are an indexed
family and may coincide.

The proof of Theorem 1 uses the criterion by linear dependences and does not construct the matrix M'
of the paper.

The paper cites Lemma 2 from Linial and Novik; here it is proved. Proposition 3 and Theorem 5 are
derived from the same statement on the open cube, without polar sets. Proposition 6 is proved with
reflections in place of Kronecker products.


## Not formalized

- Lemma 4 on polar sets and sections, a step of the proof of Theorem 5 in the paper that the formal
  proof does not use.
- The description of the convex hull of the sign vectors with k nonzero entries as the intersection
  of a cube and a multiple of the crosspolytope, a side remark.
- The discussion of special Hadamard matrices and of generalized inverses in Section 4.

## Sources consulted

- arXiv:math/0606748v1 (full text)
