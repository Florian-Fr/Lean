# Radon numbers and the fractional Helly theorem

Andreas F. Holmsen, Dong-Gyu Lee, *Radon numbers and the fractional Helly theorem*, Israel J. Math.
241 (2021), 433–447.

Source: arXiv:1903.01068 — https://arxiv.org/abs/1903.01068

Formalized in this collection; the authors of the paper were not involved.

A convexity space is a set with a family of convex subsets that is closed under intersections. A
bound for the Radon number alone implies a colorful Helly theorem, a fractional Helly theorem, weak
ε-nets and a (p, q)-theorem. All numbered statements.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.AbstractConvexity.fractionalHelly_of_radonNumber_le` | proved | For all r there is m, and for all α > 0 there is β > 0, such that n ≥ m convex sets with at least α C(n, m) intersecting m-tuples have a point in common to at least β n of them, if the Radon number is at most r. |
| Theorem 1.2 | `TopComb.AbstractConvexity.exists_piercing_le_fractionalTransversalNumber` | proved | The transversal number of a finite family of nonempty convex sets is at most c₁ (τ*)^c₂, where the constants depend only on r. |
| Theorem 1.2, weak ε-nets | `TopComb.AbstractConvexity.exists_weakNet_of_radonNumber_le` | proved | For every finite family of points and every ε > 0 there is a weak ε-net of at most c₁/ε^c₂ points. |
| Section 4, a selection lemma | `TopComb.AbstractConvexity.exists_hasSelection_of_radonNumber_le` | proved | Some point lies in the hulls of a positive fraction of the subfamilies of a points, where a and the fraction depend only on r. |
| Theorem 4.1 | `TopComb.AbstractConvexity.exists_piercing_of_hasPQProperty_of_radonNumber_le` | proved | The (p, q)-theorem for convexity spaces with Radon number at most r and p ≥ q ≥ m(r). |
| Lemma 2.1 | `TopComb.AbstractConvexity.partitionNumber_le_pow` | proved | The bound of Jamison for the partition numbers, for families of points that may coincide. |
| Lemma 2.2 | `TopComb.AbstractConvexity.hellyNumber_add_one_le` | proved | The inequality of Levi: the Helly number is smaller than the Radon number. |
| Lemma 2.3 | `TopComb.AbstractConvexity.exists_iInter_nonempty_of_radonNumber_le` | proved | A colorful Helly theorem in which the number of families depends only on the Radon number. |
| Lemma 3.1 | `TopComb.exists_isUniformClique_card_ge_of_one_lt` | proved | A uniform hypergraph with a positive fraction of m-cliques and without a complete m-tuple of missing edges has a clique with a positive fraction of the vertices. |
| Section 1, Euclidean space | `TopComb.AbstractConvexity.radonNumber_two_ofModule` | proved | The Radon number of the convex sets of a real vector space of dimension d is d + 2. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.AbstractConvexity.fractionalHelly_of_radonNumber_le` | [Lean file](../../lib/TopComb/AbstractConvexity/FractionalHelly.lean) | [Audit](../../lib/Audit/ConvexitySpaces.lean) |
| `TopComb.AbstractConvexity.exists_piercing_le_fractionalTransversalNumber` | [Lean file](../../lib/TopComb/AbstractConvexity/WeakNets.lean) | [Audit](../../lib/Audit/ConvexitySpaces.lean) |
| `TopComb.AbstractConvexity.exists_weakNet_of_radonNumber_le` | [Lean file](../../lib/TopComb/AbstractConvexity/WeakNets.lean) | [Audit](../../lib/Audit/ConvexitySpaces.lean) |
| `TopComb.AbstractConvexity.exists_hasSelection_of_radonNumber_le` | [Lean file](../../lib/TopComb/AbstractConvexity/WeakNets.lean) | [Audit](../../lib/Audit/ConvexitySpaces.lean) |
| `TopComb.AbstractConvexity.exists_piercing_of_hasPQProperty_of_radonNumber_le` | [Lean file](../../lib/TopComb/AbstractConvexity/PQ.lean) | [Audit](../../lib/Audit/ConvexitySpaces.lean) |
| `TopComb.AbstractConvexity.partitionNumber_le_pow` | [Lean file](../../lib/TopComb/AbstractConvexity/PartitionNumber.lean) | [Audit](../../lib/Audit/ConvexitySpaces.lean) |
| `TopComb.AbstractConvexity.hellyNumber_add_one_le` | [Lean file](../../lib/TopComb/AbstractConvexity/Helly.lean) | [Audit](../../lib/Audit/ConvexitySpaces.lean) |
| `TopComb.AbstractConvexity.exists_iInter_nonempty_of_radonNumber_le` | [Lean file](../../lib/TopComb/AbstractConvexity/ColorfulHelly.lean) | [Audit](../../lib/Audit/ConvexitySpaces.lean) |
| `TopComb.exists_isUniformClique_card_ge_of_one_lt` | [Lean file](../../lib/TopComb/Combinatorics/CompleteMissingTuples.lean) | [Audit](../../lib/Audit/ConvexitySpaces.lean) |
| `TopComb.AbstractConvexity.radonNumber_two_ofModule` | [Lean file](../../lib/TopComb/AbstractConvexity/Euclidean.lean) | [Audit](../../lib/Audit/ConvexitySpaces.lean) |

## Differences from the paper

The number m(r) is given explicitly as a power, in place of a Stirling number, and the partition
number in the proof of Lemma 2.3 is taken from Lemma 2.1 with r as the base and ⌈log₂(r - 1)⌉ in the
exponent.

The spaces may be infinite; the families of sets are finite.

Partition numbers are defined for families of points that may coincide.

Lemma 3.1, which the paper quotes, is proved.


## Not formalized

- The remark on the size of β in Lemma 3.1.

## Sources consulted

- arXiv:1903.01068v1 (full text)
