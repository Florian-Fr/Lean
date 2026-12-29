# Geometrical and statistical properties of systems of linear inequalities with applications in pattern recognition

Thomas M. Cover, *Geometrical and statistical properties of systems of linear inequalities with
applications in pattern recognition*, IEEE Transactions on Electronic Computers EC-14(3), 326–334
(1965).

Source: doi:10.1109/PGEC.1965.264137 — https://doi.org/10.1109/PGEC.1965.264137

Formalized in this collection; the authors of the paper were not involved.

Counts the dichotomies of N vectors in general position in dimension d that are separated by a
hyperplane through the origin, and derives the separating capacity 2d, the probability that a
further vector is ambiguous, and the number of extreme vectors of a random separable dichotomy.
Theorems 1, 2, 2′, 3, 4 (for N ≥ d and w ≠ 0) and 6, the separating capacity of Section V with the
expected values in displays (22) and (27), and the number of extreme vectors of Section VII with its
limit.

Formalization: papers/2407.02589 and lib/TopComb/Combinatorics.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `Youden.Cover.card_linearSeparations` | proved | N vectors in general position in dimension d, that is, such that every d or fewer of them are linearly independent, have C(N,d) = 2∑_{k<d} binom(N−1,k) dichotomies that are separated by a hyperplane through the origin. Every N and d are allowed. |
| Theorem 3, surfaces without prescribed points | `Youden.Cover.card_surfaceSeparations` | proved-weaker | If the images of N points under φ are in general position in dimension d, then C(N,d) dichotomies are separated by a surface on which a linear functional of φ vanishes. This is the case k = 0 of `Youden.Cover.card_surfaceSeparations_of_mem`. |
| Table I, affine hyperplanes | `Youden.Cover.thm7_affine` | proved | N points in general position in dimension d, that is, such that every d+1 or fewer of them are affinely independent, are divided by hyperplanes in ∑_{k≤d} binom(N−1,k) ways. Lean counts a dichotomy once, without regard to the order of its two classes; the number of the paper is twice this number. |
| Section V, half of the dichotomies at 2d vectors | `TopComb.two_mul_separableCount_two_mul` | proved | C(2d,d) = 2^(2d−1): exactly half of the dichotomies of 2d vectors are separable, for d ≥ 1. |
| Section V, separating capacity, below | `TopComb.tendsto_separableCount_div_of_lt_two` | proved | If d → ∞ and N/d tends to a limit below 2, the fraction of separable dichotomies tends to 1. |
| Section V, separating capacity, above | `TopComb.tendsto_separableCount_div_of_two_lt` | proved | If d → ∞ and N/d tends to a limit above 2, the fraction of separable dichotomies tends to 0. |
| Theorem 6 | `Youden.Cover.card_ambiguous` | proved | Let N+1 vectors be in general position in dimension d ≥ 1. For C(N,d−1) dichotomies of the first N vectors, the last vector can be added to either class such that the dichotomy stays separable. The probability of the paper is the quotient by C(N,d) of Theorem 1. |
| Section VI, probability of ambiguity, β ≤ 2 | `TopComb.tendsto_separableCount_pred_div_of_le_two` | proved | C(N,d−1)/C(N,d) → 1 if N/d → β ≤ 2. |
| Section VI, probability of ambiguity, β > 2 | `TopComb.tendsto_separableCount_pred_div_of_two_lt` | proved | C(N,d−1)/C(N,d) → 1/(β−1) if N/d → β > 2. |
| Section VII, extreme vectors | `Youden.Cover.card_extreme` | proved | Each of N vectors in general position in dimension d ≥ 1 is extreme in 2C(N−1,d−1) separable dichotomies. |
| Section VII, expected number of extreme vectors | `Youden.Cover.sum_card_extreme` | proved | The numbers of extreme vectors of the separable dichotomies of N vectors have the sum 2N·C(N−1,d−1). The expected number of the paper is the quotient by C(N,d). |
| Theorem 2 | `Youden.Cover.natCard_regions` | proved | N hyperplanes through the origin of a real vector space of dimension d, given by functionals of which any d or fewer are linearly independent, have a complement with C(N,d) connected components. |
| Theorem 2′ | `Youden.Cover.card_orthants` | proved | A subspace of ℝᴺ of dimension d meets C(N,d) open orthants if its intersection with any k ≤ d coordinate hyperplanes has dimension d − k. |
| Theorem 2′, general position | `Youden.Cover.subspaceGeneralPosition_iff` | proved | The condition on the subspace holds if and only if any d or fewer of the coordinates are linearly independent functionals on it. |
| Theorem 3 | `Youden.Cover.card_surfaceSeparations_of_mem` | proved | Let the images of k points under φ be linearly independent, and let the orthogonal projections of the images of N further points to the orthogonal complement of the first images be in general position. Then C(N,d−k) dichotomies of the N points are separated by a surface w·φ(x) = 0 that contains the k points. |
| Theorem 4, for N ≥ d and w ≠ 0 | `Youden.Cover.card_signFunctions` | proved | For N ≥ d vectors in general position in ℝᵈ the number of functions x_i ↦ sgn(w·x_i) with values 1, 0, −1, for w ≠ 0, is 2∑_{k<d}∑_{m<d−k} binom(N,k) binom(N−k−1,m). |
| Theorem 4, with the vector w = 0 | `Youden.Cover.card_signFunctions_add_one` | proved | For N ≥ d and all vectors w the number is larger by one. |
| Display (15) | `Youden.Cover.card_signFunctions_of_le` | proved | For N ≤ d and all vectors w all 3^N functions occur. |
| Section V, display (21) | `TopComb.separableCount_div_sub_succ` | proved | C(N,d)/2^N − C(N+1,d)/2^(N+1) = binom(N−1,d−1)/2^N for N, d ≥ 1. |
| Section V, expected value 2d, display (22) | `TopComb.hasSum_mul_separableCount_sub` | proved | The sum of N·(C(N,d)/2^N − C(N+1,d)/2^(N+1)) over all N is 2d. |
| Section V, expected dimension, display (27) | `TopComb.sum_mul_separableCount_sub_pred` | proved | The sum of d·(C(N,d) − C(N,d−1))/2^N over 1 ≤ d ≤ N is (N+1)/2. |
| Section VII, expected number of extreme vectors, display (39) | `Youden.Cover.sum_card_extreme_div` | proved | The average number of extreme vectors over all separable dichotomies of N ≥ 1 vectors is 2N·C(N−1,d−1)/C(N,d), for d ≥ 1. |
| Section VII, limit, display (40) | `TopComb.tendsto_averageExtreme` | proved | If d → ∞ and N/d → β, the average number of extreme vectors divided by 2d tends to min(β/2, 1). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `Youden.Cover.card_linearSeparations` | [Lean file](../../papers/2407.02589/Youden/CoverAmbiguous.lean) | [Audit](../../papers/2407.02589/Audit.lean) |
| `Youden.Cover.card_surfaceSeparations` | [Lean file](../../papers/2407.02589/Youden/CoverAmbiguous.lean) | [Audit](../../papers/2407.02589/Audit.lean) |
| `Youden.Cover.thm7_affine` | [Lean file](../../papers/2407.02589/Youden/Cover.lean) | [Audit](../../papers/2407.02589/Audit.lean) |
| `TopComb.two_mul_separableCount_two_mul` | [Lean file](../../lib/TopComb/Combinatorics/SeparatingCapacity.lean) | [Audit](../../lib/Audit/SeparatingCapacity.lean) |
| `TopComb.tendsto_separableCount_div_of_lt_two` | [Lean file](../../lib/TopComb/Combinatorics/SeparatingCapacity.lean) | [Audit](../../lib/Audit/SeparatingCapacity.lean) |
| `TopComb.tendsto_separableCount_div_of_two_lt` | [Lean file](../../lib/TopComb/Combinatorics/SeparatingCapacity.lean) | [Audit](../../lib/Audit/SeparatingCapacity.lean) |
| `Youden.Cover.card_ambiguous` | [Lean file](../../papers/2407.02589/Youden/CoverAmbiguous.lean) | [Audit](../../papers/2407.02589/Audit.lean) |
| `TopComb.tendsto_separableCount_pred_div_of_le_two` | [Lean file](../../lib/TopComb/Combinatorics/SeparatingCapacity.lean) | [Audit](../../lib/Audit/SeparatingCapacity.lean) |
| `TopComb.tendsto_separableCount_pred_div_of_two_lt` | [Lean file](../../lib/TopComb/Combinatorics/SeparatingCapacity.lean) | [Audit](../../lib/Audit/SeparatingCapacity.lean) |
| `Youden.Cover.card_extreme` | [Lean file](../../papers/2407.02589/Youden/CoverAmbiguous.lean) | [Audit](../../papers/2407.02589/Audit.lean) |
| `Youden.Cover.sum_card_extreme` | [Lean file](../../papers/2407.02589/Youden/CoverAmbiguous.lean) | [Audit](../../papers/2407.02589/Audit.lean) |
| `Youden.Cover.natCard_regions` | [Lean file](../../papers/2407.02589/Youden/CoverSurfaces.lean) | [Audit](../../papers/2407.02589/AuditCoverSurfaces.lean) |
| `Youden.Cover.card_orthants` | [Lean file](../../papers/2407.02589/Youden/CoverSurfaces.lean) | [Audit](../../papers/2407.02589/AuditCoverSurfaces.lean) |
| `Youden.Cover.subspaceGeneralPosition_iff` | [Lean file](../../papers/2407.02589/Youden/CoverSurfaces.lean) | [Audit](../../papers/2407.02589/AuditCoverSurfaces.lean) |
| `Youden.Cover.card_surfaceSeparations_of_mem` | [Lean file](../../papers/2407.02589/Youden/CoverSurfaces.lean) | [Audit](../../papers/2407.02589/AuditCoverSurfaces.lean) |
| `Youden.Cover.card_signFunctions` | [Lean file](../../papers/2407.02589/Youden/CoverSurfaces.lean) | [Audit](../../papers/2407.02589/AuditCoverSurfaces.lean) |
| `Youden.Cover.card_signFunctions_add_one` | [Lean file](../../papers/2407.02589/Youden/CoverSurfaces.lean) | [Audit](../../papers/2407.02589/AuditCoverSurfaces.lean) |
| `Youden.Cover.card_signFunctions_of_le` | [Lean file](../../papers/2407.02589/Youden/CoverSurfaces.lean) | [Audit](../../papers/2407.02589/AuditCoverSurfaces.lean) |
| `TopComb.separableCount_div_sub_succ` | [Lean file](../../lib/TopComb/Combinatorics/SeparatingCapacityMoments.lean) | [Audit](../../lib/Audit/SeparatingCapacityMoments.lean) |
| `TopComb.hasSum_mul_separableCount_sub` | [Lean file](../../lib/TopComb/Combinatorics/SeparatingCapacityMoments.lean) | [Audit](../../lib/Audit/SeparatingCapacityMoments.lean) |
| `TopComb.sum_mul_separableCount_sub_pred` | [Lean file](../../lib/TopComb/Combinatorics/SeparatingCapacityMoments.lean) | [Audit](../../lib/Audit/SeparatingCapacityMoments.lean) |
| `Youden.Cover.sum_card_extreme_div` | [Lean file](../../papers/2407.02589/Youden/CoverSurfaces.lean) | [Audit](../../papers/2407.02589/AuditCoverSurfaces.lean) |
| `TopComb.tendsto_averageExtreme` | [Lean file](../../lib/TopComb/Combinatorics/SeparatingCapacityMoments.lean) | [Audit](../../lib/Audit/SeparatingCapacityMoments.lean) |

## Differences from the paper

Probabilistic statements are given as counts for a fixed family of vectors in general position. In
the paper all dichotomies, or all separable dichotomies, are equally likely.

A vector is extreme in Lean if the dichotomy stays separable when this vector changes sides. The
paper introduces the extreme vectors by the solution cone and notes that the two descriptions agree.

Theorem 4 counts the functions x_i ↦ sgn(w·x_i) with values 1, 0, −1 by Q(N,d) = 2∑_{k<d}∑_{m<d−k}
binom(N,k) binom(N−k−1,m), for all w. For N ≥ d this is the number of the functions with w ≠ 0; the
vector w = 0 gives one function more. For N < d there are 3^N functions, as display (15) says. All
three numbers are formalized.

The largest number of separable vectors in a random sequence and the smallest dimension in which N
vectors are separable are given by the probabilities of the paper, as numbers, not as random
variables.


## Not formalized

- The normal limit of the fraction of separable dichotomies, display (23).
- The bounds for the number of Boolean functions in Section III, displays (18) and (19).

## Sources consulted

- IEEE Transactions on Electronic Computers EC-14 (June 1965), 326–334 (the printed paper; read in
  full)
