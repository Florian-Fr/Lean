# Tverberg partitions as weak epsilon-nets

Pablo Soberón, *Tverberg partitions as weak epsilon-nets*, Combinatorica 39 (2019), 447–458 (2017).

Source: arXiv:1711.11496 — https://arxiv.org/abs/1711.11496

Formalized in this collection; the authors of the paper were not involved.

A fixed number of partitions of a large point set into r parts is sufficient so that every subset
with at least the share ε of the points inherits a Tverberg partition from one of them. The least
number is the integer part of ln(1/ε)/ln(r/(r-1)) plus one, independently of the dimension. The
proof chooses the partitions at random. Theorems 1.3, 2.3, 4.2 and 4.4.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.3 | `TopComb.isLeast_card_epsilon_tverberg` | proved | The least number of partitions into r parts such that every subset with at least the share ε of the points of a large set inherits a Tverberg partition is ⌊ln(1/ε)/ln(r/(r-1))⌋ + 1. |
| Theorem 1.3, existence | `TopComb.exists_epsilon_tverberg` | proved | The partitions exist for large families of points if ((r-1)/r)^m < ε. |
| Theorem 1.3, lower bound | `TopComb.exists_subset_forall_iInter_convexHull_eq_empty` | proved | For any m partitions of any finite set X some subset with at least ((r-1)/r)^m \|X\| points inherits no Tverberg partition. |
| Theorem 2.3 | `TopComb.isLeast_card_epsilon_transversals` | proved | The same number is the least number of transversals for the colorful Carathéodory theorem, for all dimensions together. |
| Theorem 2.3, existence | `TopComb.exists_epsilon_transversals` | proved | The transversals exist for large families if ((r-1)/r)^m < ε. |
| Theorem 2.3, lower bound | `TopComb.exists_forall_zero_notMem_convexHull` | proved | In dimension at least r - 1 copies of a simplex show that ((r-1)/r)^m < ε is necessary. |
| Theorem 2.3, low dimensions | `TopComb.exists_epsilon_transversals_of_finrank` | proved | In dimension n the condition (n/(n+1))^m < ε is sufficient for sets of any size. |
| Theorem 4.2 | `TopComb.exists_epsilon_colorful_tverberg` | proved | The colored version with ⌊ln ε/ln(1-p)⌋ + 1 partitions, where p is the probability that a random permutation of r elements has a fixed point. |
| Theorem 4.2, given number of partitions | `TopComb.exists_epsilon_colorful_tverberg_of_pow_lt` | proved | The colored version for m partitions with (1-p)^m < ε. |
| Theorem 4.4 | `TopComb.exists_epsilon_colorful_transversals` | proved | The colored version for blocks of r × r points. |
| Section 4, random permutations | `TopComb.card_forall_ne_le_numDerangements` | proved | At most as many permutations agree nowhere with a given map as there are derangements. |
| Section 3, random choice | `TopComb.exists_selections` | proved | The probabilistic statement on selections that pass polynomially many tests on every large subset. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.isLeast_card_epsilon_tverberg` | [Lean file](../../lib/TopComb/Tverberg/EpsilonPartitions.lean) | [Audit](../../lib/Audit/TverbergEpsilonPartitions.lean) |
| `TopComb.exists_epsilon_tverberg` | [Lean file](../../lib/TopComb/Tverberg/EpsilonPartitions.lean) | [Audit](../../lib/Audit/TverbergEpsilonPartitions.lean) |
| `TopComb.exists_subset_forall_iInter_convexHull_eq_empty` | [Lean file](../../lib/TopComb/Tverberg/EpsilonPartitions.lean) | [Audit](../../lib/Audit/TverbergEpsilonPartitions.lean) |
| `TopComb.isLeast_card_epsilon_transversals` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/EpsilonTransversals.lean) | [Audit](../../lib/Audit/TverbergEpsilonPartitions.lean) |
| `TopComb.exists_epsilon_transversals` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/EpsilonTransversals.lean) | [Audit](../../lib/Audit/TverbergEpsilonPartitions.lean) |
| `TopComb.exists_forall_zero_notMem_convexHull` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/EpsilonTransversals.lean) | [Audit](../../lib/Audit/TverbergEpsilonPartitions.lean) |
| `TopComb.exists_epsilon_transversals_of_finrank` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/EpsilonTransversals.lean) | [Audit](../../lib/Audit/TverbergEpsilonPartitions.lean) |
| `TopComb.exists_epsilon_colorful_tverberg` | [Lean file](../../lib/TopComb/Tverberg/EpsilonPartitions.lean) | [Audit](../../lib/Audit/TverbergEpsilonPartitions.lean) |
| `TopComb.exists_epsilon_colorful_tverberg_of_pow_lt` | [Lean file](../../lib/TopComb/Tverberg/EpsilonPartitions.lean) | [Audit](../../lib/Audit/TverbergEpsilonPartitions.lean) |
| `TopComb.exists_epsilon_colorful_transversals` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/EpsilonTransversals.lean) | [Audit](../../lib/Audit/TverbergEpsilonPartitions.lean) |
| `TopComb.card_forall_ne_le_numDerangements` | [Lean file](../../lib/TopComb/Combinatorics/SelectionsMeetingTests.lean) | [Audit](../../lib/Audit/TverbergEpsilonPartitions.lean) |
| `TopComb.exists_selections` | [Lean file](../../lib/TopComb/Combinatorics/SelectionsMeetingTests.lean) | [Audit](../../lib/Audit/TverbergEpsilonPartitions.lean) |

## Differences from the paper

Theorem 2.3 is stated for all dimensions n together. The lower bound is proved for every n ≥ r - 1.
For n + 1 < r the condition (n/(n+1))^m < ε is sufficient, so that the least number for a single
small n can be smaller.

All selections are chosen at once and a union bound over sequences of half-spaces is used, in place
of the successive choice in the paper. The exponential moment is estimated directly, in place of the
inequality of Hoeffding.

The number of the relevant half-spaces is bounded by the lemma of Sauer and Shelah.

Theorem 4.4 is stated for a given number m with (1-p)^m < ε.


## Not formalized

- The remark on the order of magnitude of the size of X for which the theorem holds is not
  formalized.
- The two conjectures quoted in Section 4 are open problems.

## Sources consulted

- arXiv:1711.11496v2 (full text)
