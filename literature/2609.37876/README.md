# The topological Bárány–Larman conjecture for prime numbers

Pablo Soberón, *The topological Bárány–Larman conjecture for prime numbers*, preprint (2026).

Source: arXiv:2609.37876 — https://arxiv.org/abs/2609.37876

Formalized in this collection; the authors of the paper were not involved.

Given d + 1 colors with r points each in d-dimensional space, the points can be divided into r sets
with one point of each color whose convex hulls have a common point, if r is a prime number. This
holds more generally for continuous maps. For four parts a version of the optimal colored Tverberg
theorem does not hold. Theorem 1, the case of prime numbers of Conjecture 1, Lemmas 1 to 3 and the
example of thirteen points.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.exists_rainbow_faces_of_prime` | proved | For a prime p and d + 1 colors with at least p vertices each, a continuous map of the rainbow complex to ℝ^d has p disjoint rainbow faces whose images have a common point. |
| Theorem 1, partitions | `TopComb.exists_rainbow_partition_of_prime` | proved | With exactly p vertices of each color all vertices are used. |
| Conjecture 1 for prime numbers | `TopComb.exists_rainbow_partition_of_prime_finset` | proved | The affine form for pairwise disjoint sets of points. |
| Conjecture 1 for prime numbers, families | `TopComb.exists_rainbow_perm_of_prime` | proved | The affine form for families of points that may coincide. |
| Lemma 1 | `TopComb.optimal_colored_tverberg_skel` | proved | The optimal colored Tverberg theorem for maps of the d-skeleton. |
| Lemma 2 | `TopComb.exists_map_doubledColor_skel` | proved | The map that removes one color. |
| Lemma 3 | `TopComb.exists_points_forall_not_isTverbergTuple_four` | proved | For d ≥ 3 there are 3d + 4 points with colors of size at most three and no colored Tverberg partition into four parts. |
| Consequence of Lemma 3 | `TopComb.not_optimal_colored_tverberg_four` | proved | The optimal colored Tverberg theorem does not hold for four parts. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exists_rainbow_faces_of_prime` | [Lean file](../../lib/TopComb/ColoredTverberg/BaranyLarmanPrime.lean) | [Audit](../../lib/Audit/TopologicalBaranyLarman.lean) |
| `TopComb.exists_rainbow_partition_of_prime` | [Lean file](../../lib/TopComb/ColoredTverberg/BaranyLarmanPrime.lean) | [Audit](../../lib/Audit/TopologicalBaranyLarman.lean) |
| `TopComb.exists_rainbow_partition_of_prime_finset` | [Lean file](../../lib/TopComb/ColoredTverberg/BaranyLarmanPrime.lean) | [Audit](../../lib/Audit/TopologicalBaranyLarman.lean) |
| `TopComb.exists_rainbow_perm_of_prime` | [Lean file](../../lib/TopComb/ColoredTverberg/BaranyLarmanPrime.lean) | [Audit](../../lib/Audit/TopologicalBaranyLarman.lean) |
| `TopComb.optimal_colored_tverberg_skel` | [Lean file](../../lib/TopComb/ColoredTverberg/SkeletonTverberg.lean) | [Audit](../../lib/Audit/TopologicalBaranyLarman.lean) |
| `TopComb.exists_map_doubledColor_skel` | [Lean file](../../lib/TopComb/ColoredTverberg/RainbowExtension.lean) | [Audit](../../lib/Audit/TopologicalBaranyLarman.lean) |
| `TopComb.exists_points_forall_not_isTverbergTuple_four` | [Lean file](../../lib/TopComb/ColoredTverberg/FourParts/Main.lean) | [Audit](../../lib/Audit/TopologicalBaranyLarman.lean) |
| `TopComb.not_optimal_colored_tverberg_four` | [Lean file](../../lib/TopComb/ColoredTverberg/FourParts/Main.lean) | [Audit](../../lib/Audit/TopologicalBaranyLarman.lean) |

## Differences from the paper

In the form for sets the sets of points of different colors are pairwise disjoint.

The example uses an explicit list of 102 quadruples of affine functions, checked by the kernel of
Lean.


## Not formalized

- The restatement for the colored Tverberg–Vrećica conjecture.

## Sources consulted

- arXiv:2609.37876v1 (full text)
