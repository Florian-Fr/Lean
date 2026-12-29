# Tverberg cores and Kalai's cascade conjecture

Pablo Soberón, *Tverberg cores and Kalai's cascade conjecture*, preprint (2026).

Source: arXiv:2605.21305 — https://arxiv.org/abs/2605.21305

Formalized in this collection; the authors of the paper were not involved.

A Tverberg core of a map of a simplex consists of the points that remain Tverberg points after the
deletion of any given number of vertices. If the number of parts is a prime power and the set of
Tverberg points has small dimension, then the core is nonempty as soon as the simplex has enough
vertices. For finite point sets whose set of Radon points has dimension zero, the cascade conjecture
of Kalai is proved: the dimensions of all successive Tverberg sets have a nonnegative sum. Theorems
3, 4, 5 and 6, that is, both main theorems, the case of one part and the theorem on Tverberg
partitions of points with a zero-dimensional Radon set.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3 | `TopComb.exists_tverberg_core_prime_pow` | proved | Let r be a prime power and n ≥ (r − 1)(d + 1) + t(k + 1). If the r-fold Tverberg points of a continuous map of the n-simplex to ℝ^d form a set of covering dimension at most k, then there is one point that lies in the images of r pairwise disjoint faces after every deletion of at most t vertices. |
| Theorem 3, two parts | `TopComb.exists_radon_core` | proved | The case of two parts, with a separate proof by odd maps of a sphere. |
| Theorem 3, positive even t(k + 1) | `TopComb.exists_tverberg_core_prime_pow_even` | proved | Another proof if t(k + 1) is positive and even, with an auxiliary complex representation. |
| Theorem 3, powers of two | `TopComb.exists_tverberg_core_two_pow` | proved | Another proof for powers of two, with an auxiliary sign representation. |
| Theorem 4 | `TopComb.cascade_nonneg_of_zero_dim_radon` | proved | If the Radon points of n + 1 points form a set of covering dimension at most zero, then the covering dimensions of the sets of r-fold Tverberg points for r = 1, …, n + 1 have a nonnegative sum. The empty set has dimension −1. |
| Theorem 5 | `TopComb.exists_onePart_core` | proved | If the image of a continuous map of a simplex of dimension at least t(k + 1) has covering dimension at most k, then one point lies in the image of every face that is left after the deletion of at most t vertices. |
| Theorem 6 | `TopComb.exists_tverberg_of_zero_dim_radon` | proved | At least d + t + 2 points in a d-dimensional space whose Radon points form a set of covering dimension at most zero have a Tverberg partition into t + 2 parts. |
| Theorem 6, number of parts | `TopComb.exists_tverberg_of_zero_dim_radon_nullity` | proved | The number of parts is at least one more than the dimension of the space of affine dependences. |
| Lemma 2, refinement of the cover | `TopComb.exists_refinement_of_fiber_cover` | proved | If every fiber of a map to a space of dimension at most k is covered by at most t sets of a finite open family, then the domain has a finite open cover of order at most t(k + 1) that refines the family. |
| Lemma 2, form with the genus | `TopComb.GroupGenus.genusLE_of_fiber_cover` | proved | For an invariant map and saturations of open slices the genus of the domain is at most t(k + 1). |
| Claim 2 and Lemma 3, form with the genus | `TopComb.not_genusLE_representationZeros_borel` | proved | For a nontrivial finite elementary abelian p-group, a nonempty metrizable space whose homotopy groups vanish below n and a representation V without nonzero fixed vectors, the zero set of an equivariant map to V does not have genus at most L if L is positive and dim V + L ≤ n. |
| Section 6, connected Radon set | `TopComb.isConnected_radonPoints` | proved | The set of Radon points is connected if the space of affine dependences has dimension at least two. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exists_tverberg_core_prime_pow` | [Lean file](../../lib/TopComb/Tverberg/PrimePowerCore.lean) | [Audit](../../lib/Audit/TverbergCores.lean) |
| `TopComb.exists_radon_core` | [Lean file](../../lib/TopComb/Tverberg/RadonCore.lean) | [Audit](../../lib/Audit/TverbergCores.lean) |
| `TopComb.exists_tverberg_core_prime_pow_even` | [Lean file](../../lib/TopComb/Tverberg/PrimePowerCore.lean) | [Audit](../../lib/Audit/TverbergCores.lean) |
| `TopComb.exists_tverberg_core_two_pow` | [Lean file](../../lib/TopComb/Tverberg/PrimePowerCore.lean) | [Audit](../../lib/Audit/TverbergCores.lean) |
| `TopComb.cascade_nonneg_of_zero_dim_radon` | [Lean file](../../lib/TopComb/Tverberg/CascadeDimension.lean) | [Audit](../../lib/Audit/TverbergCores.lean) |
| `TopComb.exists_onePart_core` | [Lean file](../../lib/TopComb/Tverberg/Cores.lean) | [Audit](../../lib/Audit/TverbergCores.lean) |
| `TopComb.exists_tverberg_of_zero_dim_radon` | [Lean file](../../lib/TopComb/Tverberg/RadonSetConnected.lean) | [Audit](../../lib/Audit/TverbergCores.lean) |
| `TopComb.exists_tverberg_of_zero_dim_radon_nullity` | [Lean file](../../lib/TopComb/Tverberg/RadonSetConnected.lean) | [Audit](../../lib/Audit/TverbergCores.lean) |
| `TopComb.exists_refinement_of_fiber_cover` | [Lean file](../../lib/TopComb/Dimension/FiberCover.lean) | [Audit](../../lib/Audit/TverbergCores.lean) |
| `TopComb.GroupGenus.genusLE_of_fiber_cover` | [Lean file](../../lib/TopComb/Dimension/FiberGenus.lean) | [Audit](../../lib/Audit/TverbergCores.lean) |
| `TopComb.not_genusLE_representationZeros_borel` | [Lean file](../../lib/TopComb/Index/RepresentationZeroBorel.lean) | [Audit](../../lib/Audit/TverbergCores.lean) |
| `TopComb.isConnected_radonPoints` | [Lean file](../../lib/TopComb/Tverberg/RadonSetConnected.lean) | [Audit](../../lib/Audit/TverbergCores.lean) |

## Differences from the paper

The simplex in Theorems 3 and 5 may have more vertices than in the paper, at most t vertices are
deleted, and t = 0 and d = 0 are allowed. Theorem 5 holds for maps to any Hausdorff space.

Theorems 4 and 6 are stated for finite families of points, so points may be repeated. A finite set
is an injective family. In place of partitions there are pairwise disjoint sets of points; the
remaining points can be added to any part.

The proof of Theorem 3 uses the same refinement of covers as Lemma 2. It bounds the genus of the
space of Tverberg partitions, in place of the vanishing of a product of a class of degree one and
its Bockstein in Čech cohomology. An invariant neighborhood of the zero set of the test map has the
same bound for the genus, so every class of degree t(k + 1) of the classifying space vanishes there.
The product of such a class with the characteristic classes of the representation then vanishes,
against the connectivity of the join. This takes the place of Lemma 3.

The proof of Theorem 6 begins with the connected Radon set, as in the paper. It then shows that the
extreme points of the polytope of convex combinations that represent the single Radon point have
pairwise disjoint supports. The paper divides the points into blocks with proportional coefficients.

Theorem 5 is a theorem of Karasev, for which the paper gives a new proof. The formal proof follows
the proof in the paper. The surjectivity of a map that preserves all faces is derived from the fixed
point theorem of Brouwer, in place of the mapping degree.


## Not formalized

- Claim 1 and Lemmas 1, 2 and 3 in the formulation with Čech cohomology and Thom classes.
- The remark in the introduction on numbers of parts that are not prime powers. It is Theorem 3 for
  k = d, where the condition on the dimension always holds.
- The remark after the proof of Theorem 6 on 2(t + 1) parts.
- The remarks and examples in Section 7: sequences of Radon partitions, the ten points in ℝ⁵ without
  a Tverberg partition into three parts, and the examples for the number of vertices.

## Sources consulted

- arXiv:2605.21305v2 (full text)
