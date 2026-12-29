# Ramsey Theory, Integer Partitions and a New Proof of the Erdos-Szekeres Theorem

Guy Moshkovitz, Asaf Shapira, *Ramsey Theory, Integer Partitions and a New Proof of the
Erdos-Szekeres Theorem*, Advances in Mathematics 262 (2014), 1107-1129 (2012).

Source: arXiv:1206.4001 — https://arxiv.org/abs/1206.4001

Formalized in this collection; the authors of the paper were not involved.

Color the k-element subsets of the ordered set {1, …, N} with q colors. The least N for which there
is always a monochromatic monotone path with n edges is one more than the number of partitions of
order k. For k = 3 these are the (q - 1)-dimensional integer partitions with n rows in each
direction and entries at most n. All five theorems and the three corollaries of the paper, the
characterization for every number of colors, and the consequence for cups and caps.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.monotonePathNumber_three` | proved | For q, n ≥ 1 the number N_3(q,n) is P_{q-1}(n) + 1, where P_d(n) is the number of d-dimensional partitions of size n × ⋯ × n with entries in {0, …, n}. |
| Theorem 2 | `TopComb.two_rpow_le_partitionCount` | proved | For n ≥ 1 the number P_d(n) is at least 2 to the power (2/3) n^d / √(d + 1). |
| Theorem 3 | `TopComb.monotonePathNumber_le_expTower` | proved | For k ≥ 3 and q, n ≥ 1 the number N_k(q,n) is at most t_{k-2}(N_3(q,n)), where t_j(x) is the tower of exponents of height j - 1 with x at the top. |
| Theorem 4 | `TopComb.exists_expTower_le_monotonePathNumber` | proved | There is an absolute constant n_0 such that N_k(q,n) is at least t_{k-2}(N_3(q,n)/(3n^q)) for all k ≥ 3, q ≥ 2 and n ≥ n_0. |
| Theorem 5 and equation (10) | `TopComb.monotonePathNumber_eq` | proved | For k ≥ 2 and q, n ≥ 1 the number N_k(q,n) is one more than the number of partitions of order k. The partitions of order 2 are the points of [n]^q, and the partitions of order k + 1 are the down-sets of the set of partitions of order k. |
| Theorem 5, colorings | `TopComb.exists_coloring_iff` | proved | For k ≥ 2 the k-element subsets of a set of N vertices have a coloring with q colors without a monochromatic monotone path with n edges if and only if N is at most the number of partitions of order k. |
| Corollary 1, lower bound | `TopComb.two_rpow_le_monotonePathNumber_three` | proved | For q, n ≥ 1 the number N_3(q,n) is at least 2 to the power (2/3) n^(q-1) / √q. |
| Corollary 1, upper bound | `TopComb.monotonePathNumber_three_le` | proved | For q ≥ 2 and n ≥ 1 the number N_3(q,n) is at most 2 to the power 2n^(q-1). |
| Corollary 2 | `TopComb.exists_monotonePathNumber_two_eq` | proved | For every k ≥ 3 there is a sequence ε(n) with limit 0 such that N_k(2,n) = t_{k-1}((2 - ε(n))n) for all large n. |
| Corollary 3 | `TopComb.exists_expTower_le_monotonePathNumber_le` | proved | For all k ≥ 3, q ≥ 2 and sufficiently large n the number N_k(q,n) is between t_{k-1}(n^(q-1)/(2√q)) and t_{k-1}(2n^(q-1)). The bound for n does not depend on k and q. |
| Section 2.1, cups and caps | `TopComb.exists_cup_or_cap_of_monotonePathNumber` | proved | A set of more than C(2n,n) points in the plane with different first coordinates, no three of them on a line, contains n + 2 points that form a cup or n + 2 points that form a cap. |
| Pairs | `TopComb.monotonePathNumber_two` | proved | For q, n ≥ 1 the number N_2(q,n) is n^q + 1. |
| Observation 2.1 | `TopComb.card_lowerSet_eq_partitionCount` | proved | The number of down-sets of [n]^(d+1) is P_d(n). |
| Equation (2) | `TopComb.partitionCount_one` | proved | The number P_1(n) is the binomial coefficient C(2n,n). |
| Equation (4) | `TopComb.partitionCount_le` | proved | For d ≥ 1 the number P_d(n) is at most C(2n,n) to the power n^(d-1). |
| Lemma 2.6 | `TopComb.exists_le_card_layer` | proved | For d, n ≥ 1 there is a number k such that at least (2/3) n^(d-1) / √d points of {0, …, n-1}^d have coordinate sum k. |
| Lemma 3.5 | `TopComb.two_rpow_le_monotonePathNumber` | proved | For k ≥ 4 and q, n ≥ 1 the number N_k(q,n) is at least 2 to the power N_{k-1}(q,n)/N_{k-2}(q,n). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.monotonePathNumber_three` | [Lean file](../../lib/TopComb/Combinatorics/MonotonePathTowerBounds.lean) | [Audit](../../lib/Audit/MonotonePathNumbers.lean) |
| `TopComb.two_rpow_le_partitionCount` | [Lean file](../../lib/TopComb/Combinatorics/HighDimensionalPartitions.lean) | [Audit](../../lib/Audit/MonotonePathNumbers.lean) |
| `TopComb.monotonePathNumber_le_expTower` | [Lean file](../../lib/TopComb/Combinatorics/MonotonePathTowerBounds.lean) | [Audit](../../lib/Audit/MonotonePathNumbers.lean) |
| `TopComb.exists_expTower_le_monotonePathNumber` | [Lean file](../../lib/TopComb/Combinatorics/MonotonePathTowerBounds.lean) | [Audit](../../lib/Audit/MonotonePathNumbers.lean) |
| `TopComb.monotonePathNumber_eq` | [Lean file](../../lib/TopComb/Combinatorics/MonotonePathColorings.lean) | [Audit](../../lib/Audit/MonotonePathNumbers.lean) |
| `TopComb.exists_coloring_iff` | [Lean file](../../lib/TopComb/Combinatorics/MonotonePathColorings.lean) | [Audit](../../lib/Audit/MonotonePathNumbers.lean) |
| `TopComb.two_rpow_le_monotonePathNumber_three` | [Lean file](../../lib/TopComb/Combinatorics/MonotonePathTowerBounds.lean) | [Audit](../../lib/Audit/MonotonePathNumbers.lean) |
| `TopComb.monotonePathNumber_three_le` | [Lean file](../../lib/TopComb/Combinatorics/MonotonePathTowerBounds.lean) | [Audit](../../lib/Audit/MonotonePathNumbers.lean) |
| `TopComb.exists_monotonePathNumber_two_eq` | [Lean file](../../lib/TopComb/Combinatorics/MonotonePathTowerBounds.lean) | [Audit](../../lib/Audit/MonotonePathNumbers.lean) |
| `TopComb.exists_expTower_le_monotonePathNumber_le` | [Lean file](../../lib/TopComb/Combinatorics/MonotonePathTowerBounds.lean) | [Audit](../../lib/Audit/MonotonePathNumbers.lean) |
| `TopComb.exists_cup_or_cap_of_monotonePathNumber` | [Lean file](../../lib/TopComb/Combinatorics/MonotonePathTowerBounds.lean) | [Audit](../../lib/Audit/MonotonePathNumbers.lean) |
| `TopComb.monotonePathNumber_two` | [Lean file](../../lib/TopComb/Combinatorics/MonotonePathTowerBounds.lean) | [Audit](../../lib/Audit/MonotonePathNumbers.lean) |
| `TopComb.card_lowerSet_eq_partitionCount` | [Lean file](../../lib/TopComb/Combinatorics/HighDimensionalPartitions.lean) | [Audit](../../lib/Audit/MonotonePathNumbers.lean) |
| `TopComb.partitionCount_one` | [Lean file](../../lib/TopComb/Combinatorics/HighDimensionalPartitions.lean) | [Audit](../../lib/Audit/MonotonePathNumbers.lean) |
| `TopComb.partitionCount_le` | [Lean file](../../lib/TopComb/Combinatorics/HighDimensionalPartitions.lean) | [Audit](../../lib/Audit/MonotonePathNumbers.lean) |
| `TopComb.exists_le_card_layer` | [Lean file](../../lib/TopComb/Combinatorics/HighDimensionalPartitions.lean) | [Audit](../../lib/Audit/MonotonePathNumbers.lean) |
| `TopComb.two_rpow_le_monotonePathNumber` | [Lean file](../../lib/TopComb/Combinatorics/MonotonePathTowerBounds.lean) | [Audit](../../lib/Audit/MonotonePathNumbers.lean) |

## Differences from the paper

The theorems with q, n ≥ 2 in the paper are proved for q, n ≥ 1 where the statement holds in this
range.

The proof of Theorem 5 treats all k at once, by an induction on the size of the sets that passes
from a partially ordered set to its down-sets.

The lower bound in Theorem 4 uses an induction for the quotients N_k/N_{k-1} in place of the lemma
on differences of towers.

The lower bound for the largest layer in Lemma 2.6 compares second moments in place of the
inequality of Chebyshev.


## Not formalized

- The formula of MacMahon for P_2(n), which the paper cites, and the remarks and open problems of
  Section 4.
- The auxiliary inequality (7), N_k(q,n) ≤ N_{k-2}(P_{q-1}(n), 2), and Lemma 3.6 on differences of
  towers.

## Sources consulted

- arXiv:1206.4001v1 (full text)
