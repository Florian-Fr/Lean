# Extended VC-dimension, and Radon and Tverberg type theorems for unions of convex sets

Noga Alon, Shakhar Smorodinsky, *Extended VC-dimension, and Radon and Tverberg type theorems for
unions of convex sets*, preprint (2025).

Source: arXiv:2506.17777 — https://arxiv.org/abs/2506.17777

Formalized in this collection; the authors of the paper were not involved.

Every set of at least c d s t log(st + 1) points of dimension d can be divided into two parts such
that every union of s convex sets that contains the first part meets every union of t convex sets
that contains the second part. The version for r parts uses a notion of dimension for hypergraphs in
which partitions into r parts take the place of subsets. The results hold for convexity spaces with
bounded Radon number in which disjoint convex sets are separated by half-spaces. Theorems 1.5, 1.6,
1.9 and 1.10, Lemmas 2.7, 2.8 and 4.1, Theorem 5.4 and Proposition 5.6.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.5 | `TopComb.AbstractConvexity.unionPartitionNumber_two_le` | proved | The least number f(d, s, t) is at most 50 d s t log(st + 1). |
| Theorem 1.5, partitions | `TopComb.AbstractConvexity.hasUnionPartition_two_ofModule` | proved | More than 48 d s t log(st + 1) points have a partition into two parts for unions of s and of t convex sets. |
| Theorem 1.6 | `TopComb.AbstractConvexity.unionPartitionNumber_le` | proved | The least number for r parts and unions of s_i convex sets is at most 27 d r² log r ∏ s_i log(1 + ∏ s_i). |
| Theorem 1.6, partitions | `TopComb.AbstractConvexity.hasUnionPartition_ofModule` | proved | More than 26 d r² log r ∏ s_i log(1 + ∏ s_i) points have a partition into r parts for unions of s_i convex sets. |
| Theorem 1.9 | `TopComb.AbstractConvexity.SeparatesConvexSets.hasUnionPartition_two` | proved | The bound 24 d s t log(st + 1) for separable convexity spaces of Radon number at most d. |
| Theorem 1.10 | `TopComb.AbstractConvexity.SeparatesConvexSets.hasUnionPartition_of_radonNumber_le` | proved | The bound 13 d r² log r ∏ s_i log(1 + ∏ s_i) for separable convexity spaces of Radon number at most d. |
| Theorem 1.10, dimension of the half-spaces | `TopComb.AbstractConvexity.SeparatesConvexSets.hasUnionPartition` | proved | The bound 3 D M log M with M = r² ∏ s_i, where D is the Vapnik–Chervonenkis dimension of the half-spaces. |
| Introduction, convex sets | `TopComb.AbstractConvexity.hasUnionPartition_one_iff` | proved | For unions of one convex set the partitions are the Tverberg partitions. |
| Remark 2.2 | `TopComb.VCDimension.isPartitionShattered_two_iff` | proved | The 2-shattered sets are the shattered sets. |
| Remark 2.6 | `TopComb.VCDimension.IsPartitionShattered.mono_right` | proved | An r-shattered set is q-shattered for all q ≥ r. |
| Lemma 2.7, upper bound | `TopComb.VCDimension.IsPartitionShattered.card_le` | proved | For Vapnik–Chervonenkis dimension at most d an r-shattered set has at most 6 d r² log r elements. |
| Lemma 2.7, lower bound | `TopComb.VCDimension.exists_isPartitionShattered` | proved | For all d and r ≥ 2 there is a family of dimension d with an r-shattered set of d⌊r/2⌋² elements. |
| Lemma 2.8 | `TopComb.VCDimension.card_realizable_le` | proved | The bound for the number of the realizable partitions of a set into r parts. |
| Lemma 4.1 | `TopComb.AbstractConvexity.SeparatesConvexSets.exists_unions_of_polytopes` | proved | Unions of convex sets without a common point are contained in unions of intersections of half-spaces without a common point. |
| Theorem 5.4 | `TopComb.AbstractConvexity.unionPartitionNumber_line_le` | proved | On the line r(r - 1)(s + 1) + 1 points are sufficient for r parts and unions of s convex sets. |
| Proposition 5.6 | `TopComb.AbstractConvexity.lt_four_mul_unionPartitionNumber` | proved | The lower bound (⌊d/2⌋ + 1)⌊(s-1)/2⌋ r²/4 for even r. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.AbstractConvexity.unionPartitionNumber_two_le` | [Lean file](../../lib/TopComb/AbstractConvexity/UnionsOfConvexSets.lean) | [Audit](../../lib/Audit/UnionsOfConvexSets.lean) |
| `TopComb.AbstractConvexity.hasUnionPartition_two_ofModule` | [Lean file](../../lib/TopComb/AbstractConvexity/UnionsOfConvexSets.lean) | [Audit](../../lib/Audit/UnionsOfConvexSets.lean) |
| `TopComb.AbstractConvexity.unionPartitionNumber_le` | [Lean file](../../lib/TopComb/AbstractConvexity/UnionsOfConvexSets.lean) | [Audit](../../lib/Audit/UnionsOfConvexSets.lean) |
| `TopComb.AbstractConvexity.hasUnionPartition_ofModule` | [Lean file](../../lib/TopComb/AbstractConvexity/UnionsOfConvexSets.lean) | [Audit](../../lib/Audit/UnionsOfConvexSets.lean) |
| `TopComb.AbstractConvexity.SeparatesConvexSets.hasUnionPartition_two` | [Lean file](../../lib/TopComb/AbstractConvexity/UnionsOfConvexSets.lean) | [Audit](../../lib/Audit/UnionsOfConvexSets.lean) |
| `TopComb.AbstractConvexity.SeparatesConvexSets.hasUnionPartition_of_radonNumber_le` | [Lean file](../../lib/TopComb/AbstractConvexity/UnionsOfConvexSets.lean) | [Audit](../../lib/Audit/UnionsOfConvexSets.lean) |
| `TopComb.AbstractConvexity.SeparatesConvexSets.hasUnionPartition` | [Lean file](../../lib/TopComb/AbstractConvexity/UnionsOfConvexSets.lean) | [Audit](../../lib/Audit/UnionsOfConvexSets.lean) |
| `TopComb.AbstractConvexity.hasUnionPartition_one_iff` | [Lean file](../../lib/TopComb/AbstractConvexity/UnionsOfConvexSets.lean) | [Audit](../../lib/Audit/UnionsOfConvexSets.lean) |
| `TopComb.VCDimension.isPartitionShattered_two_iff` | [Lean file](../../lib/TopComb/VCDimension/PartitionShattering.lean) | [Audit](../../lib/Audit/UnionsOfConvexSets.lean) |
| `TopComb.VCDimension.IsPartitionShattered.mono_right` | [Lean file](../../lib/TopComb/VCDimension/PartitionShattering.lean) | [Audit](../../lib/Audit/UnionsOfConvexSets.lean) |
| `TopComb.VCDimension.IsPartitionShattered.card_le` | [Lean file](../../lib/TopComb/VCDimension/PartitionShattering.lean) | [Audit](../../lib/Audit/UnionsOfConvexSets.lean) |
| `TopComb.VCDimension.exists_isPartitionShattered` | [Lean file](../../lib/TopComb/VCDimension/PartitionShattering.lean) | [Audit](../../lib/Audit/UnionsOfConvexSets.lean) |
| `TopComb.VCDimension.card_realizable_le` | [Lean file](../../lib/TopComb/VCDimension/PartitionShattering.lean) | [Audit](../../lib/Audit/UnionsOfConvexSets.lean) |
| `TopComb.AbstractConvexity.SeparatesConvexSets.exists_unions_of_polytopes` | [Lean file](../../lib/TopComb/AbstractConvexity/UnionsOfConvexSets.lean) | [Audit](../../lib/Audit/UnionsOfConvexSets.lean) |
| `TopComb.AbstractConvexity.unionPartitionNumber_line_le` | [Lean file](../../lib/TopComb/AbstractConvexity/UnionsOfConvexSetsBounds.lean) | [Audit](../../lib/Audit/UnionsOfConvexSets.lean) |
| `TopComb.AbstractConvexity.lt_four_mul_unionPartitionNumber` | [Lean file](../../lib/TopComb/AbstractConvexity/UnionsOfConvexSetsBounds.lean) | [Audit](../../lib/Audit/UnionsOfConvexSets.lean) |

## Differences from the paper

The bounds have explicit constants.

The partitions are counted directly for sequences of r ∏ s_i half-spaces, in place of the passage
through the Vapnik–Chervonenkis dimension of the unions of polytopes. This gives the bound 3 D r² ∏
s_i log(r² ∏ s_i), from which the printed bound follows.

Theorem 1.6 is proved for arbitrary numbers s_1, …, s_r. The paper writes the proof for equal
numbers.

Half-spaces are the convex sets with a convex complement, in real vector spaces as well as in
convexity spaces.

The family for the lower bound in Lemma 2.7 consists of the complements of unions of blocks and has
dimension exactly d. The paper uses unions of intervals.


## Not formalized

- Theorem 5.1 (the numbers f(2, s, 1) and the order of f(d, s, 1) for d ≥ 4), which uses a lower
  bound from the literature for the dimension of polytopes with s facets.
- Theorem 5.2 (f(3, s, 1) ≤ 4s + 1), which uses a theorem on colorings with four colors.
- Theorem 5.3 (fewer facets for families with bounded overlap).
- The lower bound of Chen et al. quoted in Remark 1.7 and the simple bound in Remark 5.5.

## Sources consulted

- arXiv:2506.17777v3 (full text)
