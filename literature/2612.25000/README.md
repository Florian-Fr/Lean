# A linear bound for piercing axis-parallel rectangles

Shira Zerbib, *A linear bound for piercing axis-parallel rectangles*, preprint (2026).

Source: arXiv:2612.25000 — https://arxiv.org/abs/2612.25000

Formalized in this collection; the authors of the paper were not involved.

There is a constant c such that every finite family of axis-parallel rectangles in the plane with at
most k pairwise disjoint members is pierced by at most c k points. This answers a question of A.
Gyárfás and J. Lehel. Theorems 1 and 2, Corollary 3, Proposition 4 and Lemmas 5 and 11.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.Piercing.Rectangles.exists_piercingNumber_le_mul_matchingNumber` | proved | One constant c < 1.6·10¹¹ satisfies τ(F) ≤ c ν(F) for every finite set F of axis-parallel rectangles. |
| Theorem 1, indexed families | `TopComb.Piercing.Rectangles.exists_finset_card_le_mul` | proved | If no k + 1 members of a finite family of rectangles are pairwise disjoint, some set of at most 1.6·10¹¹ k points meets all members. |
| Theorem 2 | `TopComb.Piercing.Rectangles.card_le_depth_mul_matchingNumber` | proved | A finite family of rectangles of depth D has at most 1327104 D ν(F) members. |
| Theorem 2, without the numbers | `TopComb.Piercing.Rectangles.depthBound` | proved | If no point lies in more than D members and no k + 1 members are pairwise disjoint, there are at most 1327104 D k members. |
| Corollary 3 | `TopComb.Piercing.Rectangles.exists_pairwiseDisjoint_or_exists_mem` | proved | A family of more than A (s - 1)(t - 1) rectangles, A = 1327104, has s pairwise disjoint members or t members with a common point. |
| Proposition 4 | `TopComb.Piercing.Rectangles.BoxFamily.exists_matching` | proved | The bound of Theorem 2 for closed bounded rectangles such that a member that is contained in another one is equal to it. |
| Lemma 5 | `TopComb.Piercing.Rectangles.DepthBound.fractionalTransversalNumber_le` | proved | If A is a constant for Theorem 2, the fractional piercing number is at most A ν(F). |
| Lemma 11 | `TopComb.Piercing.Rectangles.sum_productWeight_missed_le` | proved | The bound for the probability that the rectangles without a point of a random sample contain s pairwise disjoint members. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Piercing.Rectangles.exists_piercingNumber_le_mul_matchingNumber` | [Lean file](../../lib/TopComb/Piercing/RectangleTheorems.lean) | [Audit](../../lib/Audit/RectanglePiercing.lean) |
| `TopComb.Piercing.Rectangles.exists_finset_card_le_mul` | [Lean file](../../lib/TopComb/Piercing/RectangleTheorems.lean) | [Audit](../../lib/Audit/RectanglePiercing.lean) |
| `TopComb.Piercing.Rectangles.card_le_depth_mul_matchingNumber` | [Lean file](../../lib/TopComb/Piercing/RectangleDepth.lean) | [Audit](../../lib/Audit/RectanglePiercing.lean) |
| `TopComb.Piercing.Rectangles.depthBound` | [Lean file](../../lib/TopComb/Piercing/RectangleDepth.lean) | [Audit](../../lib/Audit/RectanglePiercing.lean) |
| `TopComb.Piercing.Rectangles.exists_pairwiseDisjoint_or_exists_mem` | [Lean file](../../lib/TopComb/Piercing/RectangleTheorems.lean) | [Audit](../../lib/Audit/RectanglePiercing.lean) |
| `TopComb.Piercing.Rectangles.BoxFamily.exists_matching` | [Lean file](../../lib/TopComb/Piercing/RectangleDepth.lean) | [Audit](../../lib/Audit/RectanglePiercing.lean) |
| `TopComb.Piercing.Rectangles.DepthBound.fractionalTransversalNumber_le` | [Lean file](../../lib/TopComb/Piercing/DepthToPiercing.lean) | [Audit](../../lib/Audit/RectanglePiercing.lean) |
| `TopComb.Piercing.Rectangles.sum_productWeight_missed_le` | [Lean file](../../lib/TopComb/Piercing/SamplesMissingMatchings.lean) | [Audit](../../lib/Audit/RectanglePiercing.lean) |

## Differences from the paper

The paper states that Theorems 1 and 2 have been verified in Lean 4. The formalization here is a
separate one and follows the text of the paper.

The constant A in Theorem 2 is 1327104 in place of 29491200. The steps of the proof are those of the
paper, with smaller constants for the depth and for the weights.

Rectangles are products of two nonempty intervals of any kind, and families may have repeated
members.

Proposition 4 is proved without the assumption of general position.

In Lemma 5 multiplicities that approximate the optimal weights replace rational optimal weights.

Corollary 3 holds for all natural numbers s and t, with s - 1 = 0 for s = 0.


## Not formalized

- The remarks on intersection graphs and on the integrality ratio of the clique relaxation after
  Theorem 2.

## Sources consulted

- arXiv:2612.25000v1 (full text)
