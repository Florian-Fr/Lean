# Maximal persistence in random clique complexes

Ayat Ababneh, Matthew Kahle, *Maximal persistence in random clique complexes*, arXiv (2022).

Source: arXiv:2209.05713 — https://arxiv.org/abs/2209.05713

Formalized in this collection; the authors of the paper were not involved.

Each edge of the complete graph on n vertices arrives at an independent uniform random time in the
unit interval. The clique complexes of the growing graph form a filtration. The persistence of a
homology class is the quotient of its death time and its birth time. The paper shows for every fixed
degree k ≥ 1 that the largest persistence in degree k is n to the power 1/(k(k+1)) + o(1) with high
probability. Theorem 4.1 in both forms, the lower bound over every field, and the two descriptions
of the maximal persistence in Section 4.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 4.1, power bounds | `TopComb.CliquePersistence.maximalPersistence_bounds` | proved | For every k ≥ 1 and ε > 0 the maximal persistence in rational homology of degree k lies between n^(c−ε) and n^(c+ε) with probability tending to 1, where c = 1/(k(k+1)). |
| Theorem 4.1, logarithmic form | `TopComb.CliquePersistence.log_maximalPersistence_tendsto` | proved | The logarithm of the maximal persistence divided by log n converges in probability to 1/(k(k+1)). |
| Theorem 4.1, lower bound over every field | `TopComb.CliquePersistence.highProb_lower` | proved | The lower bound n^(c−ε) holds with high probability for homology with coefficients in any field. |
| Theorem 4.1, upper bound | `TopComb.CliquePersistence.highProb_upper` | proved | The upper bound n^(c+ε) holds with high probability for rational homology. |
| Section 4, points of the persistence diagram | `TopComb.CliquePersistence.ae_isGreatest_endpointRatios` | proved | Almost surely the maximal persistence is the largest quotient of death time and birth time over the points of the persistence diagram, or zero if there are no points. |
| Section 4, inclusion maps | `TopComb.CliquePersistence.persists_iff_inclusion_ne_zero` | proved | The inclusion of the complex at one time into the complex at a later time is nonzero on homology exactly if some cycle at the first time is not a boundary at the second time. |
| Section 4, random variable | `TopComb.CliquePersistence.measurable_maximalPersistence` | proved | The maximal persistence is a measurable function of the arrival times. |
| Section 4, random filtration | `TopComb.CliquePersistence.map_graphAt` | proved | The graph of all edges that arrive by time p has the distribution of the random graph G(n, p). |
| Theorem 2.2 (1) | `TopComb.CliquePersistence.whp_sparse_vanishing` | proved | For α > 1/k, with high probability the clique complexes of all subgraphs of G(n, n^(−α)) have no homology in degree k, over any field. |
| Theorem 2.3, powers of n | `TopComb.CliquePersistence.whp_dense_vanishing` | proved-weaker | For 0 ≤ α < 1/(k+1), the clique complex of G(n, n^(−α)) has no rational homology in degree k with high probability. |
| Section 4, special persistent cycles | `TopComb.CliquePersistence.highProb_persists` | proved | With high probability there is a cycle at time n^(−α) that is not a boundary at time n^(−β), if 1/(k+1) < β < 1/k and α < 1/k is close enough to 1/k. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.CliquePersistence.maximalPersistence_bounds` | [Lean file](../../lib/TopComb/CliquePersistence/Main.lean) | [Audit](../../lib/Audit/CliquePersistence.lean) |
| `TopComb.CliquePersistence.log_maximalPersistence_tendsto` | [Lean file](../../lib/TopComb/CliquePersistence/Main.lean) | [Audit](../../lib/Audit/CliquePersistence.lean) |
| `TopComb.CliquePersistence.highProb_lower` | [Lean file](../../lib/TopComb/CliquePersistence/Lower.lean) | [Audit](../../lib/Audit/CliquePersistence.lean) |
| `TopComb.CliquePersistence.highProb_upper` | [Lean file](../../lib/TopComb/CliquePersistence/Upper.lean) | [Audit](../../lib/Audit/CliquePersistence.lean) |
| `TopComb.CliquePersistence.ae_isGreatest_endpointRatios` | [Lean file](../../lib/TopComb/CliquePersistence/Diagram.lean) | [Audit](../../lib/Audit/CliquePersistence.lean) |
| `TopComb.CliquePersistence.persists_iff_inclusion_ne_zero` | [Lean file](../../lib/TopComb/CliquePersistence/Persistence.lean) | [Audit](../../lib/Audit/CliquePersistence.lean) |
| `TopComb.CliquePersistence.measurable_maximalPersistence` | [Lean file](../../lib/TopComb/CliquePersistence/Measurable.lean) | [Audit](../../lib/Audit/CliquePersistence.lean) |
| `TopComb.CliquePersistence.map_graphAt` | [Lean file](../../lib/TopComb/CliquePersistence/Process.lean) | [Audit](../../lib/Audit/CliquePersistence.lean) |
| `TopComb.CliquePersistence.whp_sparse_vanishing` | [Lean file](../../lib/TopComb/CliquePersistence/Sparse.lean) | [Audit](../../lib/Audit/CliquePersistence.lean) |
| `TopComb.CliquePersistence.whp_dense_vanishing` | [Lean file](../../lib/TopComb/CliquePersistence/Dense.lean) | [Audit](../../lib/Audit/CliquePersistence.lean) |
| `TopComb.CliquePersistence.highProb_persists` | [Lean file](../../lib/TopComb/CliquePersistence/TwoTimes.lean) | [Audit](../../lib/Audit/CliquePersistence.lean) |

## Differences from the paper

The displayed bounds of Theorem 4.1 have the exponents −1/k(k+1) ± ε. The formal statement has the
exponents 1/(k(k+1)) ± ε, in agreement with the second form of the theorem, with the abstract and
with the proof. A quotient of death time and birth time is at least 1.

The maximum over pairs of times with a nonzero inclusion map is not attained, because a class
vanishes at its death time. The formal definition uses the supremum and assigns zero to the empty
set. It agrees almost surely with the maximum over the points of the persistence diagram.

For the upper bound the paper uses that homology vanishes at one early time and at one late time.
The formal proof uses vanishing at all times up to n^(−1/k−t) and at k later times in geometric
progression. This covers all pairs of times at once, also those after the late time.

For the lower bound the paper estimates the variance of the number of special persistent cycles. The
formal proof takes the existence of an early cross-polytope from a second moment theorem in the
library. A union bound shows that with high probability no early cross-polytope is filled in before
the late time.

The vanishing theorem for the late times is proved for powers of n with spectral estimates and the
criterion of Garland. The paper cites the sharp threshold.


## Not formalized

- The sharper statement after Theorem 4.1, which has no number: L ≤ M ≤ U with high probability if L
  is of smaller order than n^(1/(k(k+1))) and U is of larger order than n^(1/(k(k+1))) (log
  n)^(1/(k+1)).
- The theorems on random clique complexes that Section 2 cites, except for the two cases listed
  above.
- The conjectures and numerical experiments in Section 5.

## Sources consulted

- arXiv:2209.05713v1 (full text)
