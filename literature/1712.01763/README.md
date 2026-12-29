# Intersection patterns of linear subspaces with the hypercube

Nolmar Melo, Andreas Winter, *Intersection patterns of linear subspaces with the hypercube*, J.
Combin. Theory Ser. A 164 (2019), 60–71.

Source: arXiv:1712.01763 — https://arxiv.org/abs/1712.01763

Formalized in this collection; the authors of the paper were not involved.

A k-dimensional subspace of n-dimensional space contains at most 2^k points with all coordinates 0
or 1. If it contains fewer, then it contains at most three quarters of this number, and at most one
half if it is the graph of a linear isometry or contraction. Constructions show that every positive
number occurs for some k and n. Theorems 3.1 and 4.1, Propositions 2.1 and 2.3 to 2.8, Proposition
2.2 with the exception of one step for isometries, Proposition 4.2, and the sets for k = 3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.1, all n | `TopComb.CubeIntersections.isGreatest_iUnion_subspaceSizes_sdiff` | proved | For k ≥ 2 the second largest number of vertices of a cube in a k-dimensional affine subspace is 2^k - 2^(k-2). |
| Theorem 3.1, fixed n | `TopComb.CubeIntersections.isGreatest_subspaceSizes_sdiff` | proved | The same for the cube {0, 1}^n, for every n > k. |
| Largest number | `TopComb.CubeIntersections.isGreatest_iUnion_subspaceSizes` | proved | The largest number of vertices of a cube in a k-dimensional affine subspace is 2^k. |
| Theorem 4.1, contractions, all n | `TopComb.CubeIntersections.isGreatest_iUnion_contractionSizes_sdiff` | proved | For k ≥ 1 the largest number for contractions is 2^k and the second largest is 2^(k-1). |
| Theorem 4.1, contractions, fixed n | `TopComb.CubeIntersections.isGreatest_contractionSizes_sdiff` | proved | The same for every n > k. |
| Theorem 4.1, isometries, all n | `TopComb.CubeIntersections.isGreatest_iUnion_isometrySizes_sdiff` | proved | For k ≥ 1 the largest number for isometries is 2^k and the second largest is 2^(k-1). |
| Theorem 4.1, isometries, fixed n | `TopComb.CubeIntersections.isGreatest_isometrySizes_sdiff` | proved | The same for every n ≥ 2k. |
| Section 1, linear subspaces | `TopComb.CubeIntersections.mem_subspaceSizes_iff_submodule` | proved | Affine and linear subspaces of dimension k contain the same numbers of vertices. |
| Section 1, linear maps | `TopComb.CubeIntersections.mem_subspaceSizes_iff_linearMap` | proved | These are the numbers of vertices of {0, 1}^k that linear maps from ℝ^k to ℝ^(n-k) take to vertices. |
| Section 2, inclusion for isometries | `TopComb.CubeIntersections.isometrySizes_subset_contractionSizes` | proved | Every number for isometries is a number for contractions. |
| Section 2, inclusion for contractions | `TopComb.CubeIntersections.contractionSizes_subset_subspaceSizes` | proved | Every number for contractions is a number for subspaces. |
| Section 2, every positive number | `TopComb.CubeIntersections.mem_subspaceSizes_of_le` | proved | For 1 ≤ t ≤ k + 1 and n > k some k-dimensional subspace of ℝ^n contains exactly t vertices. |
| Section 2, every positive number, existence | `TopComb.CubeIntersections.exists_mem_subspaceSizes` | proved | Every positive number occurs for some n and k. |
| Section 2, powers of two for isometries | `TopComb.CubeIntersections.two_pow_mem_isometrySizes` | proved | The numbers 1, 2, …, 2^k occur for isometries if n ≥ 2k. |
| Section 2, powers of two for contractions | `TopComb.CubeIntersections.two_pow_mem_contractionSizes` | proved | The numbers 1, 2, …, 2^k occur for contractions if n > k. |
| Proposition 2.1, first number | `TopComb.CubeIntersections.add_one_mem_subspaceSizes` | proved | The number k + 1 occurs in ℝ^(k+1). |
| Proposition 2.1, second number | `TopComb.CubeIntersections.two_mul_sub_one_mem_subspaceSizes` | proved | The number 2k - 1 occurs in ℝ^(k+2) for k ≥ 1. |
| Proposition 2.1, third number | `TopComb.CubeIntersections.two_pow_add_one_mem_subspaceSizes` | proved | The number 2^(k-1) + 1 occurs in ℝ^(2k-1) for k ≥ 1. |
| Proposition 2.2, subspaces | `TopComb.CubeIntersections.subspaceSizes_mono` | proved | The numbers for (n, k) occur for (n′, k′) if k ≤ k′ and n - k ≤ n′ - k′, where n > k. |
| Proposition 2.2, contractions | `TopComb.CubeIntersections.contractionSizes_mono` | proved | The same for contractions. |
| Proposition 2.2, isometries | `TopComb.CubeIntersections.isometrySizes_mono` | proved-weaker | The same for isometries, with the exception of the step from (2k + 1, k) to (2k + 2, k + 1). |
| Proposition 2.3 | `TopComb.CubeIntersections.mul_mem_subspaceSizes` | proved | The product of a number for (n, k) and a number for (n′, k′) occurs for (n + n′, k + k′). |
| Proposition 2.4, knapsack problems | `TopComb.CubeIntersections.knapsack_mem_subspaceSizes` | proved | The number of solutions of a knapsack problem with ℓ weights that are not all zero occurs for ℓ - 1 ≤ k < n if there is a solution. |
| Proposition 2.4, binomial coefficients | `TopComb.CubeIntersections.choose_mem_subspaceSizes` | proved | The binomial coefficient C(ℓ, r), r ≤ ℓ, occurs for ℓ - 1 ≤ k < n. |
| Proposition 2.5 | `TopComb.CubeIntersections.choose_add_one_mem_subspaceSizes` | proved | The number C(ℓ, r) + 1 occurs for ℓ ≤ k < n. |
| Proposition 2.6, two powers | `TopComb.CubeIntersections.two_pow_add_two_pow_mem_subspaceSizes` | proved | For r < t < k the number 2^t + 2^r occurs for all n ≥ k + t. |
| Proposition 2.6, two powers plus one | `TopComb.CubeIntersections.two_pow_add_two_pow_add_one_mem_subspaceSizes` | proved | For r < t ≤ k - 2 the number 2^t + 2^r + 1 occurs for all n ≥ k + t. |
| Proposition 2.7 | `TopComb.CubeIntersections.sum_two_pow_mem_subspaceSizes` | proved | A sum of j + 1 distinct powers of two with exponents at most k - j occurs for all large n. |
| Proposition 2.8, linear maps | `TopComb.CubeIntersections.exists_cubeCount_eq_add_one` | proved | If every nonzero vertex has an image with a positive coordinate, then a linear map on a space of one dimension more takes exactly one vertex more to a vertex, with the same positivity property. |
| Proposition 2.8, numbers | `TopComb.CubeIntersections.cubeCount_add_one_mem_subspaceSizes` | proved | The number t + 1 then occurs for (n + 1, k + 1). |
| Section 2, k = 3 | `TopComb.CubeIntersections.iUnion_subspaceSizes_three` | proved | The numbers for k = 3 are exactly 1, 2, 3, 4, 5, 6 and 8. |
| Section 4, k = 3 | `TopComb.CubeIntersections.isometrySizes_six_three` | proved | The numbers for isometries and for contractions for k = 3 are exactly 1, 2, 3, 4 and 8. |
| Proposition 4.2 | `TopComb.CubeIntersections.add_one_mem_isometrySizes` | proved | For k ≥ 3 and n ≥ 3k - 2 the number k + 1 occurs for isometries. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.CubeIntersections.isGreatest_iUnion_subspaceSizes_sdiff` | [Lean file](../../lib/TopComb/CubeIntersections/Gap.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.isGreatest_subspaceSizes_sdiff` | [Lean file](../../lib/TopComb/CubeIntersections/Gap.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.isGreatest_iUnion_subspaceSizes` | [Lean file](../../lib/TopComb/CubeIntersections/Gap.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.isGreatest_iUnion_contractionSizes_sdiff` | [Lean file](../../lib/TopComb/CubeIntersections/Gap.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.isGreatest_contractionSizes_sdiff` | [Lean file](../../lib/TopComb/CubeIntersections/Gap.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.isGreatest_iUnion_isometrySizes_sdiff` | [Lean file](../../lib/TopComb/CubeIntersections/Gap.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.isGreatest_isometrySizes_sdiff` | [Lean file](../../lib/TopComb/CubeIntersections/Gap.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.mem_subspaceSizes_iff_submodule` | [Lean file](../../lib/TopComb/CubeIntersections/Basic.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.mem_subspaceSizes_iff_linearMap` | [Lean file](../../lib/TopComb/CubeIntersections/Basic.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.isometrySizes_subset_contractionSizes` | [Lean file](../../lib/TopComb/CubeIntersections/Basic.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.contractionSizes_subset_subspaceSizes` | [Lean file](../../lib/TopComb/CubeIntersections/Basic.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.mem_subspaceSizes_of_le` | [Lean file](../../lib/TopComb/CubeIntersections/Constructions.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.exists_mem_subspaceSizes` | [Lean file](../../lib/TopComb/CubeIntersections/Constructions.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.two_pow_mem_isometrySizes` | [Lean file](../../lib/TopComb/CubeIntersections/Monotonicity.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.two_pow_mem_contractionSizes` | [Lean file](../../lib/TopComb/CubeIntersections/Monotonicity.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.add_one_mem_subspaceSizes` | [Lean file](../../lib/TopComb/CubeIntersections/Constructions.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.two_mul_sub_one_mem_subspaceSizes` | [Lean file](../../lib/TopComb/CubeIntersections/Constructions.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.two_pow_add_one_mem_subspaceSizes` | [Lean file](../../lib/TopComb/CubeIntersections/Constructions.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.subspaceSizes_mono` | [Lean file](../../lib/TopComb/CubeIntersections/Monotonicity.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.contractionSizes_mono` | [Lean file](../../lib/TopComb/CubeIntersections/Monotonicity.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.isometrySizes_mono` | [Lean file](../../lib/TopComb/CubeIntersections/Isometries.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.mul_mem_subspaceSizes` | [Lean file](../../lib/TopComb/CubeIntersections/Monotonicity.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.knapsack_mem_subspaceSizes` | [Lean file](../../lib/TopComb/CubeIntersections/Constructions.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.choose_mem_subspaceSizes` | [Lean file](../../lib/TopComb/CubeIntersections/Constructions.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.choose_add_one_mem_subspaceSizes` | [Lean file](../../lib/TopComb/CubeIntersections/Constructions.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.two_pow_add_two_pow_mem_subspaceSizes` | [Lean file](../../lib/TopComb/CubeIntersections/Constructions.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.two_pow_add_two_pow_add_one_mem_subspaceSizes` | [Lean file](../../lib/TopComb/CubeIntersections/Constructions.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.sum_two_pow_mem_subspaceSizes` | [Lean file](../../lib/TopComb/CubeIntersections/Constructions.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.exists_cubeCount_eq_add_one` | [Lean file](../../lib/TopComb/CubeIntersections/Constructions.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.cubeCount_add_one_mem_subspaceSizes` | [Lean file](../../lib/TopComb/CubeIntersections/Constructions.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.iUnion_subspaceSizes_three` | [Lean file](../../lib/TopComb/CubeIntersections/Gap.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.isometrySizes_six_three` | [Lean file](../../lib/TopComb/CubeIntersections/Gap.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |
| `TopComb.CubeIntersections.add_one_mem_isometrySizes` | [Lean file](../../lib/TopComb/CubeIntersections/Isometries.lean) | [Audit](../../lib/Audit/CubeIntersections.lean) |

## Differences from the paper

Theorem 4.1 is stated for k ≥ 1, since for k = 0 there is only one number.

In Proposition 2.4 the weights are arbitrary real numbers, not all zero, and the equation has a
solution.

In Proposition 2.5 the case r = 0 requires k ≥ 1.

Propositions 2.6 and 2.7 have explicit bounds for n.

For the monotonicity in k one coordinate of the image is replaced by a generic convex combination
with the new coordinate, which also works for contractions; for isometries generic unit vectors
orthogonal to the image are added.


## Not formalized

- Proposition 2.2 for isometries in the step from (2k + 1, k) to (2k + 2, k + 1).
- Conjectures 3.2 and 3.3 and the results of C. Groenland and T. Johnston that are quoted at the
  end.
- The lists of numbers for k = 4 and k = 5.

## Sources consulted

- arXiv:1712.01763v2 (full text)
