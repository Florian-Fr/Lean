# Colorful intersections and Tverberg partitions

Michael Gene Dobbins, Andreas F. Holmsen, Dohyeon Lee, *Colorful intersections and Tverberg
partitions*, 40th International Symposium on Computational Geometry (SoCG 2024).

Source: arXiv:2403.14909 — https://arxiv.org/abs/2403.14909

Formalized in this collection; the authors of the paper were not involved.

Families of convex sets are given such that sets from different families always have a common point.
If the families are large enough, one of them can be divided into k parts such that the convex hulls
of the unions of the parts have a common point. Theorem 1.1, Corollary 1.5 and Remarks 1.2 and 1.3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_hasTverbergPartition_of_div` | proved | For a prime power k and m families of n > (d/m + 1)(k - 1) sets in ℝ^d one family has a Tverberg partition into k parts. |
| Theorem 1.1, integers | `TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_hasTverbergPartition` | proved | The same with the condition (d + m)(k - 1) < m n. |
| Corollary 1.5 | `TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_transversal` | proved | For families of k + r sets with d(k - 1) < (r + 1)m one family has a transversal flat of dimension r. |
| Corollary 1.5, dimension at most r | `TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_transversal_le` | proved | The same with a transversal flat of dimension at most r, without the condition r ≤ d. |
| Section 1.1, three red and three blue sets | `TopComb.ColorfulIntersections.exists_line_transversal_of_three` | proved | If each of three red convex sets in ℝ³ meets each of three blue ones, some line meets all red sets or all blue sets. |
| Remark 1.2, transversals | `TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_transversal_of_projection` | proved | Projection and the colorful Helly theorem give a transversal flat of dimension d - m + 1. |
| Remark 1.2, partitions | `TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_hasTverbergPartition_of_projection` | proved | The bound for Tverberg partitions that follows, for every number k of parts. |
| Remark 1.2, m = d | `TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_hasTverbergPartition_of_card_eq_finrank` | proved | Theorem 1.1 for d families, for every number k of parts. |
| Remark 1.3 | `TopComb.ColorfulIntersections.exists_colorful_not_hasTverbergPartition` | proved | If m divides d, the bound of Theorem 1.1 is best possible. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_hasTverbergPartition_of_div` | [Lean file](../../lib/TopComb/ColorfulIntersections/Main.lean) | [Audit](../../lib/Audit/ColorfulIntersections.lean) |
| `TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_hasTverbergPartition` | [Lean file](../../lib/TopComb/ColorfulIntersections/Main.lean) | [Audit](../../lib/Audit/ColorfulIntersections.lean) |
| `TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_transversal` | [Lean file](../../lib/TopComb/ColorfulIntersections/Transversal.lean) | [Audit](../../lib/Audit/ColorfulIntersections.lean) |
| `TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_transversal_le` | [Lean file](../../lib/TopComb/ColorfulIntersections/Transversal.lean) | [Audit](../../lib/Audit/ColorfulIntersections.lean) |
| `TopComb.ColorfulIntersections.exists_line_transversal_of_three` | [Lean file](../../lib/TopComb/ColorfulIntersections/Transversal.lean) | [Audit](../../lib/Audit/ColorfulIntersections.lean) |
| `TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_transversal_of_projection` | [Lean file](../../lib/TopComb/ColorfulIntersections/HellyProjection.lean) | [Audit](../../lib/Audit/ColorfulIntersections.lean) |
| `TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_hasTverbergPartition_of_projection` | [Lean file](../../lib/TopComb/ColorfulIntersections/HellyProjection.lean) | [Audit](../../lib/Audit/ColorfulIntersections.lean) |
| `TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_hasTverbergPartition_of_card_eq_finrank` | [Lean file](../../lib/TopComb/ColorfulIntersections/HellyProjection.lean) | [Audit](../../lib/Audit/ColorfulIntersections.lean) |
| `TopComb.ColorfulIntersections.exists_colorful_not_hasTverbergPartition` | [Lean file](../../lib/TopComb/ColorfulIntersections/Optimality.lean) | [Audit](../../lib/Audit/ColorfulIntersections.lean) |

## Differences from the paper

Theorem 1.1 is stated without convexity of the sets and for m > d as well.

The deleted product of a simplex replaces the complex of the paper, and a lemma on affine functions
replaces the tensor method of Sarkaria.


## Not formalized

- The complex of Section 2 with its connectivity (Lemmas 2.1 to 2.3), which the formal proof does
  not use.

## Sources consulted

- arXiv:2403.14909v1 (full text)
