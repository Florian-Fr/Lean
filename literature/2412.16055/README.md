# A topological product Tverberg theorem

Andreas F. Holmsen, Grace McCourt, Daniel McGinnis, Shira Zerbib, *A topological product Tverberg
theorem*, preprint (2024).

Source: arXiv:2412.16055 — https://arxiv.org/abs/2412.16055

Formalized in this collection; the authors of the paper were not involved.

The vertices of a simplex are arranged in an array with m directions. For every continuous map to
ℝ^d and an array that is large enough, the layers in one of the directions can be divided into p
parts such that the images of the faces spanned by the parts have a common point. Theorem 1,
Corollary 2 and the statements of Section 1.3 and of the abstract.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.ProductTverberg.hasLayerPartition_of_ceil_le` | proved | For a prime power p and n at least ⌈(d/m + 1)(p - 1) + 1/m⌉ every continuous map has a direction and a partition of the layers into p parts whose faces have images with a common point. |
| Theorem 1, integers | `TopComb.ProductTverberg.hasLayerPartition_of_isPrimePow` | proved | The same with the condition (d + m)(p - 1) < m n. |
| Abstract, the 3 × 3 array | `TopComb.ProductTverberg.hasLayerPartition_three_three` | proved | For a continuous map of the 8-dimensional simplex to ℝ³ the rows or the columns can be divided into two parts whose faces have images with a common point. |
| Section 1.3, optimality | `TopComb.ProductTverberg.exists_linearMap_not_hasLayerPartition` | proved | If m divides d, the bound of Theorem 1 is best possible, already for linear maps. |
| Section 1.3, equivalence | `TopComb.ProductTverberg.forall_hasLayerPartition_iff_of_dvd` | proved | If m divides d and p is a prime power, the statement of Theorem 1 holds for all continuous maps if and only if (d + m)(p - 1) < mn. |
| Corollary 2 | `TopComb.ProductTverberg.exists_finset_card_ge` | proved | For m = d + 1 the images of the layers in some direction have a point in common to at least (1/(2d + 1) - ε) n of them, for all large n. |
| Corollary 2, finite form | `TopComb.ProductTverberg.exists_finset_card_ge_of_isPrimePow` | proved | The bound that follows from Theorem 1 for one prime power. |
| Section 1.3, line transversals | `TopComb.ProductTverberg.exists_line_transversal` | proved | If each of three convex sets in space meets each of three others, a line meets all sets of one of the two families. |
| Section 3, d = 1 | `TopComb.ProductTverberg.exists_forall_layer_of_dim_one` | proved | For d = 1 and two directions the images of all layers in one direction have a common point. |
| Test maps for prime powers | `TopComb.exists_imagesMeet_of_isPrimePow` | proved | The test map argument for a space with an action of the symmetric group and a map to the join. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.ProductTverberg.hasLayerPartition_of_ceil_le` | [Lean file](../../lib/TopComb/ProductTverberg/Main.lean) | [Audit](../../lib/Audit/ProductTverberg.lean) |
| `TopComb.ProductTverberg.hasLayerPartition_of_isPrimePow` | [Lean file](../../lib/TopComb/ProductTverberg/Main.lean) | [Audit](../../lib/Audit/ProductTverberg.lean) |
| `TopComb.ProductTverberg.hasLayerPartition_three_three` | [Lean file](../../lib/TopComb/ProductTverberg/Main.lean) | [Audit](../../lib/Audit/ProductTverberg.lean) |
| `TopComb.ProductTverberg.exists_linearMap_not_hasLayerPartition` | [Lean file](../../lib/TopComb/ProductTverberg/Optimality.lean) | [Audit](../../lib/Audit/ProductTverberg.lean) |
| `TopComb.ProductTverberg.forall_hasLayerPartition_iff_of_dvd` | [Lean file](../../lib/TopComb/ProductTverberg/Optimality.lean) | [Audit](../../lib/Audit/ProductTverberg.lean) |
| `TopComb.ProductTverberg.exists_finset_card_ge` | [Lean file](../../lib/TopComb/ProductTverberg/CommonPoint.lean) | [Audit](../../lib/Audit/ProductTverberg.lean) |
| `TopComb.ProductTverberg.exists_finset_card_ge_of_isPrimePow` | [Lean file](../../lib/TopComb/ProductTverberg/CommonPoint.lean) | [Audit](../../lib/Audit/ProductTverberg.lean) |
| `TopComb.ProductTverberg.exists_line_transversal` | [Lean file](../../lib/TopComb/ProductTverberg/Transversal.lean) | [Audit](../../lib/Audit/ProductTverberg.lean) |
| `TopComb.ProductTverberg.exists_forall_layer_of_dim_one` | [Lean file](../../lib/TopComb/ProductTverberg/CommonPoint.lean) | [Audit](../../lib/Audit/ProductTverberg.lean) |
| `TopComb.exists_imagesMeet_of_isPrimePow` | [Lean file](../../lib/TopComb/Tverberg/JoinTestMapPrimePower.lean) | [Audit](../../lib/Audit/ProductTverberg.lean) |

## Differences from the paper

An explicit equivariant map from a join of a deleted join and deleted products replaces the nerve
complexes of the paper.

Corollary 2 is derived from the prime number theorem.

The optimality of the bound, which the paper quotes, is proved.


## Not formalized

- The remarks on open questions and on the theorems of Karasev and Montejano.

## Sources consulted

- arXiv:2412.16055v2 (full text)
