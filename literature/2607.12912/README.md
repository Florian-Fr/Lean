# The chromatic number of 3-stable Kneser graphs

Wei-Chia Chen, Alex Parker, Shira Zerbib, *The chromatic number of 3-stable Kneser graphs*, preprint
(2026).

Source: arXiv:2607.12912 — https://arxiv.org/abs/2607.12912

Formalized in this collection; the authors of the paper were not involved.

The Kneser graph of the 3-stable k-subsets of an n-cycle has chromatic number n - 3k + 3 for k ≥ 4
and n ≥ k³ + 3k², and for k = 3 and all n ≥ 9. These are cases of a conjecture of F. Meunier.
Theorems 1.5 and 1.6, the results of Section 4, and the bound of Theorem 1.10 for s = 3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.5 | `TopComb.chromaticNumber_threeStable_of_large` | proved | For k ≥ 3 and n ≥ k³ + 3k² the graph on the 3-stable k-subsets of [n] in which disjoint sets are adjacent has chromatic number n - 3k + 3. |
| Theorem 1.5, families | `TopComb.familyChromatic_two_threeStable_of_large` | proved | The same in terms of the least number of intersecting families that cover the 3-stable k-subsets. |
| Theorem 1.6 | `TopComb.chromaticNumber_threeStable_triples` | proved | For n ≥ 9 the graph on the 3-stable 3-subsets of [n] has chromatic number n - 6. |
| Theorem 1.6, families | `TopComb.familyChromatic_two_threeStable_triples` | proved | The same in terms of the least number of intersecting families that cover the 3-stable 3-subsets. |
| Theorem 1.10, the bound for s = 3 | `TopComb.StableKneser.card_le_of_intersecting_triples` | proved-weaker | For n ≥ 15 an intersecting family of 3-stable 3-subsets of [n] without a common point has at most 3n - 28 members. |
| Lemma 4.1 | `TopComb.StableKneser.familyChromatic_threeStable_of_card` | proved | The chromatic number is n - 3k + 3 if every intersecting family of 3-stable k-sets without a common point has less than the (n - 3k + 2)-th part of all 3-stable k-sets. |
| Theorem 4.2 | `TopComb.familyChromatic_isVectorStable_three` | proved | For the k-subsets of [n] that are stable for the vector (3, …, 3, 2) the chromatic number is n - 3k + 3, if n ≥ 3k - 1. |
| Theorem 4.2, other vectors | `TopComb.familyChromatic_isVectorStable` | proved | For a vector (s₁, …, s_{k-1}, 2) with all s_i ≥ 2 the chromatic number is n - (s₁ + ⋯ + s_{k-1}). |
| Proposition 4.3 | `TopComb.StableKneser.mul_card_stableSets` | proved | There are (n/k)·C(n - (s - 1)k - 1, k - 1) subsets of [n] with k elements that are s-stable, for all s ≥ 1 and n ≥ sk. |
| Proof of Theorem 1.5, bound for families | `TopComb.StableKneser.factorial_mul_card_le` | proved | For k ≥ 3 and n ≥ k³ an intersecting family of k-subsets of [n] without a common point has at most (k + 1) n^(k-2)/(k - 2)! members. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.chromaticNumber_threeStable_of_large` | [Lean file](../../lib/TopComb/Kneser/ThreeStableLarge.lean) | [Audit](../../lib/Audit/ThreeStableKneser.lean) |
| `TopComb.familyChromatic_two_threeStable_of_large` | [Lean file](../../lib/TopComb/Kneser/ThreeStableLarge.lean) | [Audit](../../lib/Audit/ThreeStableKneser.lean) |
| `TopComb.chromaticNumber_threeStable_triples` | [Lean file](../../lib/TopComb/Kneser/ThreeStableTriples.lean) | [Audit](../../lib/Audit/ThreeStableKneser.lean) |
| `TopComb.familyChromatic_two_threeStable_triples` | [Lean file](../../lib/TopComb/Kneser/ThreeStableTriples.lean) | [Audit](../../lib/Audit/ThreeStableKneser.lean) |
| `TopComb.StableKneser.card_le_of_intersecting_triples` | [Lean file](../../lib/TopComb/Kneser/ThreeStableTriplesBound.lean) | [Audit](../../lib/Audit/ThreeStableKneser.lean) |
| `TopComb.StableKneser.familyChromatic_threeStable_of_card` | [Lean file](../../lib/TopComb/Kneser/StableReduction.lean) | [Audit](../../lib/Audit/ThreeStableKneser.lean) |
| `TopComb.familyChromatic_isVectorStable_three` | [Lean file](../../lib/TopComb/Kneser/StableVector.lean) | [Audit](../../lib/Audit/ThreeStableKneser.lean) |
| `TopComb.familyChromatic_isVectorStable` | [Lean file](../../lib/TopComb/Kneser/StableVector.lean) | [Audit](../../lib/Audit/ThreeStableKneser.lean) |
| `TopComb.StableKneser.mul_card_stableSets` | [Lean file](../../lib/TopComb/Kneser/StableCount.lean) | [Audit](../../lib/Audit/ThreeStableKneser.lean) |
| `TopComb.StableKneser.factorial_mul_card_le` | [Lean file](../../lib/TopComb/Kneser/NonStarBound.lean) | [Audit](../../lib/Audit/ThreeStableKneser.lean) |

## Differences from the paper

Theorem 1.5 is proved for k ≥ 3 in place of k ≥ 4, and the results of Section 4 for k ≥ 1.

Theorem 4.2, which the paper quotes from A. Daneshpajouh and J. Osztényi, is proved with odd maps
from spheres.

The proof of Theorem 1.5 uses a bound of the same order as Theorem 1.11, for all intersecting
families of k-sets without a common point.

For 9 ≤ n ≤ 14 the proof of Theorem 1.6 uses weights on the sets and a finite search that the kernel
of Lean evaluates, in place of a SAT solver.


## Not formalized

- Theorem 1.10 for other values of s, and its cases of equality.
- Theorem 1.11 with the bound of the paper.
- The topological approach of Section 6 for k = 2.

## Sources consulted

- arXiv:2607.12912v1 (full text)
