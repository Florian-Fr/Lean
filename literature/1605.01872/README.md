# Sphere-of-influence graphs in normed spaces

Márton Naszódi, János Pach, Konrad Swanepoel, *Sphere-of-influence graphs in normed spaces*,
Discrete Geometry and Symmetry, Springer Proc. Math. Stat. 234 (2018), 293–296.

Source: arXiv:1605.01872 — https://arxiv.org/abs/1605.01872

Formalized in this collection; the authors of the paper were not involved.

Around each point of a finite set in a d-dimensional normed space take the smallest closed ball that
contains at least k other points, and join two points if their balls meet. The resulting graph has a
vertex of degree less than 5^d k. This is a common generalization of results of Füredi and Loeb and
of Guibas, Pach and Sharir. Theorem 3, Corollary 4 and Lemmas 5, 6 and 7.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3 | `TopComb.SphereOfInfluence.exists_two_degree_lt` | proved | The k-th closed sphere-of-influence graph of at least two distinct points has two vertices of degree smaller than ϑk ≤ 5^d k. |
| Theorem 3 with repetitions | `TopComb.SphereOfInfluence.exists_two_degree_lt_of_multiplicity_le` | proved | The same for a family in which every point occurs at most k times. |
| Abstract | `TopComb.SphereOfInfluence.exists_degree_lt_five_pow_mul` | proved | The graph of a nonempty finite set of points has a vertex of degree smaller than 5^d k. |
| Theorem of Füredi and Loeb | `TopComb.SphereOfInfluence.exists_degree_lt_centeredPackingNumber` | proved | The case k = 1: there is a vertex of degree smaller than ϑ ≤ 5^d. |
| Corollary 4 | `TopComb.SphereOfInfluence.card_edgeFinset_le` | proved | The graph of n distinct points has at most (ϑk - 1)n ≤ (5^d k - 1)n edges. |
| Corollary 4 with repetitions | `TopComb.SphereOfInfluence.card_edgeFinset_le_of_multiplicity_le` | proved | The same for a family in which every point occurs at most k times. |
| Definition 1 | `TopComb.SphereOfInfluence.isLeast_kthRadius` | proved | For 1 ≤ k and more than k points there is a smallest radius r such that at least k other points have distance at most r. |
| Definition 1, adjacency | `TopComb.SphereOfInfluence.sphereOfInfluenceGraph_adj_iff_norm` | proved | Two points are adjacent if and only if their distance is at most the sum of the two radii. |
| Definition 2 | `TopComb.SphereOfInfluence.isGreatest_centeredPackingNumber` | proved | The maximum in the definition of the packing number ϑ is attained. |
| Remark after Definition 2 | `TopComb.SphereOfInfluence.centeredPackingNumber_le_five_pow` | proved | The packing number ϑ is at most 5^d. |
| Lemma 5 | `TopComb.SphereOfInfluence.chromaticNumber_centerInBallGraph_le` | proved | The auxiliary graph H has chromatic number at most k. |
| Lemma 6 | `TopComb.SphereOfInfluence.le_norm_inv_norm_smul_sub_inv_norm_smul` | proved | The bow-and-arrow inequality of Füredi and Loeb. |
| Lemma 7 | `TopComb.SphereOfInfluence.one_le_norm_radialProjection_sub` | proved | The radial projection to the ball of radius 2 maps the centers of the two balls to points at distance at least 1. |
| Constant families | `TopComb.SphereOfInfluence.sphereOfInfluenceGraph_const` | proved | If all points of the family coincide, the graph is complete. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.SphereOfInfluence.exists_two_degree_lt` | [Lean file](../../lib/TopComb/SphereOfInfluence/Degrees.lean) | [Audit](../../lib/Audit/SphereOfInfluence.lean) |
| `TopComb.SphereOfInfluence.exists_two_degree_lt_of_multiplicity_le` | [Lean file](../../lib/TopComb/SphereOfInfluence/Degrees.lean) | [Audit](../../lib/Audit/SphereOfInfluence.lean) |
| `TopComb.SphereOfInfluence.exists_degree_lt_five_pow_mul` | [Lean file](../../lib/TopComb/SphereOfInfluence/Degrees.lean) | [Audit](../../lib/Audit/SphereOfInfluence.lean) |
| `TopComb.SphereOfInfluence.exists_degree_lt_centeredPackingNumber` | [Lean file](../../lib/TopComb/SphereOfInfluence/Degrees.lean) | [Audit](../../lib/Audit/SphereOfInfluence.lean) |
| `TopComb.SphereOfInfluence.card_edgeFinset_le` | [Lean file](../../lib/TopComb/SphereOfInfluence/Degrees.lean) | [Audit](../../lib/Audit/SphereOfInfluence.lean) |
| `TopComb.SphereOfInfluence.card_edgeFinset_le_of_multiplicity_le` | [Lean file](../../lib/TopComb/SphereOfInfluence/Degrees.lean) | [Audit](../../lib/Audit/SphereOfInfluence.lean) |
| `TopComb.SphereOfInfluence.isLeast_kthRadius` | [Lean file](../../lib/TopComb/SphereOfInfluence/Degrees.lean) | [Audit](../../lib/Audit/SphereOfInfluence.lean) |
| `TopComb.SphereOfInfluence.sphereOfInfluenceGraph_adj_iff_norm` | [Lean file](../../lib/TopComb/SphereOfInfluence/Degrees.lean) | [Audit](../../lib/Audit/SphereOfInfluence.lean) |
| `TopComb.SphereOfInfluence.isGreatest_centeredPackingNumber` | [Lean file](../../lib/TopComb/SphereOfInfluence/RadialProjection.lean) | [Audit](../../lib/Audit/SphereOfInfluence.lean) |
| `TopComb.SphereOfInfluence.centeredPackingNumber_le_five_pow` | [Lean file](../../lib/TopComb/SphereOfInfluence/RadialProjection.lean) | [Audit](../../lib/Audit/SphereOfInfluence.lean) |
| `TopComb.SphereOfInfluence.chromaticNumber_centerInBallGraph_le` | [Lean file](../../lib/TopComb/SphereOfInfluence/Degrees.lean) | [Audit](../../lib/Audit/SphereOfInfluence.lean) |
| `TopComb.SphereOfInfluence.le_norm_inv_norm_smul_sub_inv_norm_smul` | [Lean file](../../lib/TopComb/SphereOfInfluence/RadialProjection.lean) | [Audit](../../lib/Audit/SphereOfInfluence.lean) |
| `TopComb.SphereOfInfluence.one_le_norm_radialProjection_sub` | [Lean file](../../lib/TopComb/SphereOfInfluence/RadialProjection.lean) | [Audit](../../lib/Audit/SphereOfInfluence.lean) |
| `TopComb.SphereOfInfluence.sphereOfInfluenceGraph_const` | [Lean file](../../lib/TopComb/SphereOfInfluence/Degrees.lean) | [Audit](../../lib/Audit/SphereOfInfluence.lean) |

## Differences from the paper

The points are distinct, or every point occurs at most k times in the family. If one point is
repeated more often, all degrees can be larger than the bound.

If there are at most k points, no radius has the property in Definition 1. In this case every degree
is smaller than k, and the theorems hold for every choice of the radii.

Theorem 3 and Corollary 4 are stated for the closed graphs of Definition 1.

Theorem 3 and Corollary 4 follow from one estimate for sets of neighbors, at most one of which has a
smaller radius.


## Not formalized

- The theorem of Guibas, Pach and Sharir for Euclidean spaces has no separate statement; it is a
  case of the bound 5^d k.

## Sources consulted

- arXiv:1605.01872v1 (full text)
