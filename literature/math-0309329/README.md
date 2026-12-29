# Vertices of Gelfand-Tsetlin polytopes

Jesús A. De Loera, Tyrrell B. McAllister, *Vertices of Gelfand-Tsetlin polytopes*, Discrete &
Computational Geometry 32 (2004), no. 4, 459–470.

Source: arXiv:math/0309329 — https://arxiv.org/abs/math/0309329

Formalized in this collection; the authors of the paper were not involved.

The minimal face of a Gelfand–Tsetlin polytope that contains a given pattern has the dimension of
the kernel of the tiling matrix of the pattern. For integral weights all vertices are integral if n
≤ 4, and for every n ≥ 5 there are vertices that are not integral. Vertices with denominator k occur
for all n ≥ 2k + 1. Theorems 1.5 and 1.7, Corollary 1.6, Propositions 2.3 and 2.4, and Proposition
2.5 for n ≥ 3. The polynomial counting function of Proposition 2.6 is not included.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.5 | `TopComb.GelfandTsetlin.finrank_ker_tilingMatrix` | proved | The dimension of the kernel of the tiling matrix of a pattern is the dimension of the minimal face of the Gelfand–Tsetlin polytope that contains the pattern. |
| Corollary 1.6, kernel | `TopComb.GelfandTsetlin.mem_extremePoints_iff_ker_eq_bot` | proved | A pattern is a vertex if and only if its tiling matrix has trivial kernel. |
| Corollary 1.6, determinants | `TopComb.GelfandTsetlin.mem_extremePoints_iff_exists_det_ne_zero` | proved | A pattern with s free tiles is a vertex if and only if some s × s submatrix of its tiling matrix has a nonzero determinant. |
| Theorem 1.7 | `TopComb.GelfandTsetlin.forall_vertices_integral_iff` | proved | The vertices of the Gelfand–Tsetlin polytopes for all integral weights are integral if and only if n ≤ 4. |
| Proposition 2.3 | `TopComb.GelfandTsetlin.exists_intCast_eq_of_le_four` | proved | For n ≤ 4 and integral weights all entries of the vertices are integers. |
| Proposition 2.4 | `TopComb.GelfandTsetlin.exists_mem_extremePoints_den_eq` | proved | For n = 2k + 1 and the weights (k, …, k, k - 1, 0, …, 0) and (k - 1, …, k - 1, 1, …, 1) the polytope has a vertex with an entry of denominator k. |
| Proposition 2.4 for larger arrays | `TopComb.GelfandTsetlin.exists_mem_extremePoints_den_eq_of_le` | proved | For every n ≥ 2k + 1 some Gelfand–Tsetlin polytope with integral weights has a vertex with an entry of denominator k. |
| Nonintegral vertices | `TopComb.GelfandTsetlin.exists_nonintegral_vertex` | proved | For every n ≥ 5 some Gelfand–Tsetlin polytope with integral weights has a vertex that is not integral. |
| Common denominators | `TopComb.GelfandTsetlin.exists_le_factorial_mul_eq_intCast` | proved | Every vertex for integral weights has a common denominator that is at most (n - 1)!. |
| Proposition 2.5 | `TopComb.GelfandTsetlin.exists_rat_den_lt` | proved | For n ≥ 3 the denominators of the entries of the vertices are less than the power of n - 1 with exponent n(n + 1)/2 - n - 1. |
| Minimal faces | `TopComb.mem_vectorSpan_minimalFace_iff` | proved | A vector is a direction of the minimal face of a point of a polytope if and only if one can move from the point in this and in the opposite direction inside of the polytope. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.GelfandTsetlin.finrank_ker_tilingMatrix` | [Lean file](../../lib/TopComb/GelfandTsetlin/Basic.lean) | [Audit](../../lib/Audit/GelfandTsetlinPolytopes.lean) |
| `TopComb.GelfandTsetlin.mem_extremePoints_iff_ker_eq_bot` | [Lean file](../../lib/TopComb/GelfandTsetlin/Basic.lean) | [Audit](../../lib/Audit/GelfandTsetlinPolytopes.lean) |
| `TopComb.GelfandTsetlin.mem_extremePoints_iff_exists_det_ne_zero` | [Lean file](../../lib/TopComb/GelfandTsetlin/Basic.lean) | [Audit](../../lib/Audit/GelfandTsetlinPolytopes.lean) |
| `TopComb.GelfandTsetlin.forall_vertices_integral_iff` | [Lean file](../../lib/TopComb/GelfandTsetlin/NonintegralVertices.lean) | [Audit](../../lib/Audit/GelfandTsetlinPolytopes.lean) |
| `TopComb.GelfandTsetlin.exists_intCast_eq_of_le_four` | [Lean file](../../lib/TopComb/GelfandTsetlin/Vertices.lean) | [Audit](../../lib/Audit/GelfandTsetlinPolytopes.lean) |
| `TopComb.GelfandTsetlin.exists_mem_extremePoints_den_eq` | [Lean file](../../lib/TopComb/GelfandTsetlin/NonintegralVertices.lean) | [Audit](../../lib/Audit/GelfandTsetlinPolytopes.lean) |
| `TopComb.GelfandTsetlin.exists_mem_extremePoints_den_eq_of_le` | [Lean file](../../lib/TopComb/GelfandTsetlin/NonintegralVertices.lean) | [Audit](../../lib/Audit/GelfandTsetlinPolytopes.lean) |
| `TopComb.GelfandTsetlin.exists_nonintegral_vertex` | [Lean file](../../lib/TopComb/GelfandTsetlin/NonintegralVertices.lean) | [Audit](../../lib/Audit/GelfandTsetlinPolytopes.lean) |
| `TopComb.GelfandTsetlin.exists_le_factorial_mul_eq_intCast` | [Lean file](../../lib/TopComb/GelfandTsetlin/Vertices.lean) | [Audit](../../lib/Audit/GelfandTsetlinPolytopes.lean) |
| `TopComb.GelfandTsetlin.exists_rat_den_lt` | [Lean file](../../lib/TopComb/GelfandTsetlin/Vertices.lean) | [Audit](../../lib/Audit/GelfandTsetlinPolytopes.lean) |
| `TopComb.mem_vectorSpan_minimalFace_iff` | [Lean file](../../lib/TopComb/GelfandTsetlin/Basic.lean) | [Audit](../../lib/Audit/GelfandTsetlinPolytopes.lean) |

## Differences from the paper

Theorem 1.5 and Corollary 1.6 are proved for real weights.

For n ≤ 4 the tilings are not listed. A function of the values of the entries that vanishes on the
integers gives a direction in which a pattern with an entry that is not an integer can be moved.

The bound for the denominators comes from the estimate of a determinant by the product of its row
sums, and it gives the stronger bound (n - 1)!. The strict inequality of Proposition 2.5 is stated
for n ≥ 3.

In the pattern for Proposition 2.4 the diagonal entries in the rows j ≤ k + 1 are (k - j + 1)(k -
1)/k, as the row sums for the given weights require.


## Not formalized

- Proposition 2.6: the number of integral patterns for the weights mλ and mμ is a polynomial in m.
- Lemma 2.2, an auxiliary criterion for tilings of nonintegral vertices, which is not used in the
  proofs here.

## Sources consulted

- arXiv:math/0309329v2 (full text)
