# Classifying unavoidable Tverberg partitions

Boris Bukh, Po-Shen Loh, Gabriel Nivasch, *Classifying unavoidable Tverberg partitions*, Journal of
Computational Geometry 8(1), 174–205; DOI 10.20382/jocg.v8i1a9 (2017).

Source: arXiv:1611.01078 — https://arxiv.org/abs/1611.01078

Formalized in this collection; the authors of the paper were not involved.

Characterizes candidate unavoidable order types of Tverberg partitions and derives results on
stretched configurations. Theorem 1.2, all cases of Theorem 1.4 through both halves of Conjecture
1.3, and the exact count of Theorem 4.15.

Formalization: TopComb, with the Pór universality library; paper packages 1702.05466 and 1809.03268;
AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2, first half | `TopComb.not_hullsMeet_avoidable_of_colorful` | proved | For a colorful type I there are sequences of every length in general position in which every T(d,r)-term subsequence has I as a Tverberg partition, so ¬Tv_I is avoidable. |
| Theorem 1.2, second half | `TopComb.hullsMeet_avoidable_of_not_colorful` | proved | For a non-colorful type I there are sequences of every length in general position that avoid Tv_I. |
| Conjecture 1.3, colorful types (contains the corresponding cases of Theorem 1.4) | `TopComb.hullsMeet_unavoidable_of_colorful` | proved | For a colorful type I, every long enough sequence in general position has a subsequence for which I is a Tverberg partition; all d and r ≥ 1. Proved by Pór (arXiv:1805.07197). |
| Conjecture 1.3, other types (contains the corresponding cases of Theorem 1.4) | `TopComb.not_hullsMeet_unavoidable_of_not_colorful` | proved | For a non-colorful type I, every long enough sequence in general position has a subsequence for which I is not a Tverberg partition; all d and r ≥ 1. |
| Theorem 4.15 | `TopComb.ncard_tverbergPartitions_stretchedBox` | proved | Any T(d,r) points of the box [1, K_1^{m−1}] × ⋯ × [1, K_d^{m−1}], with K_1 = 2 and K_i ≥ 2d²K_{i−1}^m, whose coordinates in each direction i differ pairwise at least by the factor K_i^{2d+3}, have exactly ((r−1)!)^d Tverberg partitions. |
| Section 1.3, the number ((r−1)!)^d for the stretched sequence | `TopComb.ncard_tverbergPartitions_stretchedPts` | proved | Every T(d,r)-term subsequence of a stretched sequence has exactly ((r−1)!)^d Tverberg partitions. |
| Section 1.1, number of colorful types | `TopComb.ncard_colorful` | proved | The number of maps to r labels that are colorful is r!·((r−1)!)^d; each type has r! labelings. |
| Conjecture 1.3 (colorful half) and Theorem 1.2 (second half) | `AffineTverbergType.conjecture_2_3` | proved-weaker | For all r ≥ 2 and d: colorful types occur in every sufficiently long generic sequence (first half of Conjecture 1.3), and for a non-colorful type there are arbitrarily long generic sequences avoiding it (Tv_I avoidable, the second half of Theorem 1.2). The second half of Conjecture 1.3, that ¬Tv_I is unavoidable for non-colorful I, is stronger and is not stated. Proved via Pór’s theorem. |
| Theorem 1.4 | `AffineTverbergType.theorem_2_4` | proved-weaker | This named theorem covers the first two printed cases (d ≤ 2; d = 3 with parts of sizes 2, 3, 4, …, 4) in the form of conjecture_2_3 (colorful types unavoidable, other types avoidable). conjecture_2_3 also gives the colorful half of the cases d = r = 3 and the zigzag type for d = 4. The half “¬Tv_I unavoidable” for non-colorful I is not stated. |
| Stretched configuration characterization (used in §1) | `FairSplittings.theorem_6_2` | proved | In the chosen stretched construction, at T(d,r) points the Tverberg tuples are exactly colorful tuples. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.not_hullsMeet_avoidable_of_colorful` | [Lean file](../../lib/TopComb/Por/UnavoidableTypes.lean) | [Audit](../../lib/Audit/UnavoidableTverbergTypes.lean) |
| `TopComb.hullsMeet_avoidable_of_not_colorful` | [Lean file](../../lib/TopComb/Por/UnavoidableTypes.lean) | [Audit](../../lib/Audit/UnavoidableTverbergTypes.lean) |
| `TopComb.hullsMeet_unavoidable_of_colorful` | [Lean file](../../lib/TopComb/Por/UnavoidableTypes.lean) | [Audit](../../lib/Audit/UnavoidableTverbergTypes.lean) |
| `TopComb.not_hullsMeet_unavoidable_of_not_colorful` | [Lean file](../../lib/TopComb/Por/UnavoidableTypes.lean) | [Audit](../../lib/Audit/UnavoidableTverbergTypes.lean) |
| `TopComb.ncard_tverbergPartitions_stretchedBox` | [Lean file](../../lib/TopComb/Por/StretchedGrid.lean) | [Audit](../../lib/Audit/StretchedBoxTverberg.lean) |
| `TopComb.ncard_tverbergPartitions_stretchedPts` | [Lean file](../../lib/TopComb/Por/UnavoidableTypes.lean) | [Audit](../../lib/Audit/UnavoidableTverbergTypes.lean) |
| `TopComb.ncard_colorful` | [Lean file](../../lib/TopComb/Combinatorics/ColorfulCount.lean) | [Audit](../../lib/Audit/UnavoidableTverbergTypes.lean) |
| `AffineTverbergType.conjecture_2_3` | [Lean file](../../papers/1702.05466/AffineTverbergType/Remarks.lean) | [Audit](../../papers/1702.05466/Audit.lean) |
| `AffineTverbergType.theorem_2_4` | [Lean file](../../papers/1702.05466/AffineTverbergType/Remarks.lean) | [Audit](../../papers/1702.05466/Audit.lean) |
| `FairSplittings.theorem_6_2` | [Lean file](../../papers/1809.03268/FairSplittings/Stretched.lean) | [Audit](../../papers/1809.03268/Audit.lean) |

## Differences from the paper

The paper calls P Φ-generic if the polynomials defining the predicate Φ do not vanish on it. In the
four statements on avoidable and unavoidable types, general position means that every at most d + 1
points of the sequence are affinely independent. For the unavoidable types this gives a stronger
statement. The sequences for the avoidable types are in general position in this sense; genericity
for a further predicate is not part of the statement.

The paper proves Theorem 1.4 for d ≤ 2, for d = 3 with parts of sizes 2, 3, 4, …, 4, for d = r = 3,
and for the zigzag type with d = 4. Lean proves both halves of Conjecture 1.3 for all d and r, by
the method of Pór's theorem.

A type is encoded by a map c from the T(d,r) positions (from 0) to r labels; it is colorful if each
window {(r−1)k, …, (r−1)k + (r−1)} meets every class exactly once.

The sequences for Theorem 1.2 are a stretched moment curve, not the stretched diagonal of the paper.

Theorem 4.15 is proved without stair-convexity, by induction on the dimension and a continuity
argument for a family of linear systems. The parameter m ≥ 1 of the grid is independent of the
number of points.

A Tverberg type is encoded as c : {0, …, (r−1)(d+1)} → [r] (the paper’s string, positions from 0);
it is colorful if each window {(r−1)k, …, (r−1)k+(r−1)}, k = 0, …, d, meets every class exactly
once. In the declarations of papers/1702.05466 genericity is read as general position of the lifted
points (1, xᵢ): for every p ≤ d+1, any p of them cut to their first p coordinates are linearly
independent (TopComb.GP); for p < d+1 this also asks general position of projections, whereas the
paper asks that the defining polynomials do not vanish.


## Not formalized

- The avoidability of the other geometric predicates of Section 3 (hyperplane-side predicates),
  stair-convexity with Corollary 4.12 and the transference lemma, and the remark that random points
  of the stretched grid satisfy the hypothesis of Theorem 4.15 with probability tending to 1.

## Sources consulted

- https://jocg.org/index.php/jocg/article/view/3035
- https://jocg.org/index.php/jocg/article/download/3035/2752/7967 (Theorem 1.2, Conjecture 1.3,
  Theorem 1.4)
- https://arxiv.org/abs/1611.01078v3 (Theorem 1.2, Conjecture 1.3, Theorem 1.4 and the definitions
  of avoidable/unavoidable in §1, re-read on 2026-12-18)
- TeX source of arXiv:1611.01078 (Theorems 1.2, 1.4, Conjecture 1.3, Sections 4 and Theorem 4.15)
