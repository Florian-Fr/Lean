# Several generalizations of Tverberg’s theorem

John R. Reay, *Several generalizations of Tverberg’s theorem*, Israel J. Math. 34 (1979), 238–244.

Source: 10.1007/BF02760885 — https://doi.org/10.1007/BF02760885

Formalized in this collection; the authors of the paper were not involved.

Two variants of Tverberg’s theorem. The first asks for the least number T(d,r,n) of points in ℝᵈ
that guarantees a partition into r parts such that any n of the convex hulls have a common point;
the paper computes it for pairs in the plane and gives bounds in general. The second asks for r
parts whose convex hulls have a common segment; the paper shows that 2(d+1)(r−1)+1 points suffice,
and 4(r−1)+2 points in the plane. All results that the paper proves, apart from one clause of Lemma
6: bounds and values for the numbers T(d,r,n), two different r-divisible points, (r,1)-divisible
sets, and the examples. Theorem 4, quoted from an earlier paper of the author, is not formalized.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Lemma 1 (a) | `TopComb.DivisibleSets.reayNumber_le` | proved | T(d,r,n) ≤ (d+1)(r−1)+1 for all d, n and r ≥ 1. |
| Lemma 1 (a), equality for n = r | `TopComb.DivisibleSets.reayNumber_self` | proved | T(d,r,r) = (d+1)(r−1)+1. The lower bound uses points in strong general position. |
| Lemma 1 (b) | `TopComb.DivisibleSets.reayNumber_eq_of_lt` | proved | Equality for d+1 ≤ n ≤ r, by Helly’s theorem. |
| Lemma 1 (c) | `TopComb.DivisibleSets.reayNumber_one` | proved | T(d,r,1) = r for d ≥ 1. |
| Lemma 1 (d), number of hulls | `TopComb.DivisibleSets.reayNumber_mono` | proved | T(d,r,n) is monotone in n. |
| Lemma 1 (d), number of parts | `TopComb.DivisibleSets.reayNumber_parts_mono` | proved | T(d,r,n) is monotone in r. |
| Lemma 1 (d), dimension | `TopComb.DivisibleSets.reayNumber_dim_mono` | proved | T(d,r,n) is monotone in d. |
| Lemma 1 (e) | `TopComb.DivisibleSets.reayNumber_dim_one` | proved | T(1,r,n) = 2r−1 for 2 ≤ n ≤ r. |
| Lemma 1 (f) | `TopComb.DivisibleSets.le_reayNumber` | proved | T(d,r,n) ≥ n(r−1)+1 for 2 ≤ n ≤ d and n ≤ r. |
| Theorem 2, the plane | `TopComb.DivisibleSets.reayNumber_two_two` | proved | T(2,r,2) = 3(r−1)+1 for r ≥ 2. |
| Theorem 2, three parts in dimension three | `TopComb.DivisibleSets.reayNumber_three_three_two` | proved | T(3,3,2) = 9. |
| Theorem 2, general lower bound (further result) | `TopComb.DivisibleSets.min_le_reayNumber_two` | proved | T(d,r,2) is at least the minimum of 3r and (d+1)(r−1)+1 for all d ≥ 2 and r ≥ 2. Theorem 2 and Corollary 2.2 are special cases. |
| Corollary 2.1 | `TopComb.DivisibleSets.exists_forall_three_le_card` | proved | For d ≥ 2 and r ≥ 2 there are (d+1)(r−1) points in ℝᵈ such that in every partition into r parts with pairwise intersecting hulls all parts have at least three points. |
| Corollary 2.1, arbitrary multiples (further result) | `TopComb.DivisibleSets.three_le_card_of_pairwise_inter` | proved | The same for every set of positive multiples of the vertices of a simplex around the origin with at most r−1 points on each ray. |
| Corollary 2.2 | `TopComb.DivisibleSets.reayNumber_three_bounds` | proved | 3r ≤ T(3,r,n) ≤ 4r−3 for r ≥ 3 and n = 2, 3. |
| Theorem 3 | `TopComb.DivisibleSets.reayNumber_of_parts_eq_dim_add_one` | proved | For d = n = r−1 the number T(d,r,n) is (d+1)(r−1)+1 or smaller by one. Points in strong general position replace the algebraically independent points of the paper. |
| Example (cross basis) | `TopComb.DivisibleSets.isDivisiblePoint_crossBasis_iff` | proved | The origin is the only r-divisible point of the 2d(r−1)+1 points a·b with b in a basis and integers \|a\| ≤ r−1. |
| Example (cross basis), number of points | `TopComb.DivisibleSets.card_crossBasis` | proved | The cross basis has 2d(r−1)+1 points. |
| Example (cross basis), consequence | `TopComb.DivisibleSets.not_isDivisible_one_crossBasis` | proved | The cross basis is not (r,1)-divisible, for d ≥ 1. In the notation of the paper this is the statement that is used for the bounds after the example. |
| Theorem 5 | `TopComb.DivisibleSets.exists_ne_isDivisiblePoint` | proved | A set of at least 2d(r−1)+2 points in a real vector space of dimension d has two different r-divisible points. |
| Corollary 5.1 | `TopComb.DivisibleSets.isDivisible_one_of_card` | proved | A set of at least 2(d+1)(r−1)+1 points is (r,1)-divisible. The formal statement has the condition r ≥ 2; for r = 1 the set could be a single point. |
| Lemma 6 | `TopComb.isDivisiblePoint_iff_forall_le_card` | proved | If 3r ≤ m, then a point is r-divisible for a set of m points in the plane if and only if every closed halfplane that contains it contains at least r points of the set. This is the equality of the two sets in the lemma. |
| Lemma 6, convexity | `TopComb.DivisibleSets.convex_isDivisiblePoint` | proved | If 3r ≤ m, then the r-divisible points form a convex set. |
| Theorem 7 | `TopComb.DivisibleSets.isDivisible_one_of_convex` | proved | If the r-divisible points of at least 2d(r−1)+2 points form a convex set, then the set is (r,1)-divisible. |
| Corollary 7.1 | `TopComb.DivisibleSets.isDivisible_one_of_finrank_eq_two` | proved | A set of at least 4(r−1)+2 points in the plane is (r,1)-divisible. |
| Corollary 7.2 | `TopComb.DivisibleSets.exists_subset_isDivisible_one_of_convex` | proved | Under the hypotheses of Theorem 7 a subset of at most (d+1)r points is (r,1)-divisible. |
| Corollary 7.3 | `TopComb.DivisibleSets.exists_subset_isDivisible_one_of_finrank_eq_two` | proved | A set of at least 4(r−1)+2 points in the plane has a subset of at most 3r−1 points that is (r,1)-divisible. |
| Theorem 8 | `TopComb.DivisibleSets.exists_subset_ne_isDivisiblePoint` | proved | A set of at least 2d(r−1)+2 points has a subset of (d+1)(r−1)+2 points with two different r-divisible points. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.DivisibleSets.reayNumber_le` | [Lean file](../../lib/TopComb/DivisibleSets/ReayNumbers.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.reayNumber_self` | [Lean file](../../lib/TopComb/DivisibleSets/ReayNumbers.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.reayNumber_eq_of_lt` | [Lean file](../../lib/TopComb/DivisibleSets/ReayNumbers.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.reayNumber_one` | [Lean file](../../lib/TopComb/DivisibleSets/ReayNumbers.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.reayNumber_mono` | [Lean file](../../lib/TopComb/DivisibleSets/ReayNumbers.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.reayNumber_parts_mono` | [Lean file](../../lib/TopComb/DivisibleSets/ReayNumbers.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.reayNumber_dim_mono` | [Lean file](../../lib/TopComb/DivisibleSets/ReayNumbers.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.reayNumber_dim_one` | [Lean file](../../lib/TopComb/DivisibleSets/ReayNumbers.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.le_reayNumber` | [Lean file](../../lib/TopComb/DivisibleSets/ReayNumbers.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.reayNumber_two_two` | [Lean file](../../lib/TopComb/DivisibleSets/SimplicialBases.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.reayNumber_three_three_two` | [Lean file](../../lib/TopComb/DivisibleSets/SimplicialBases.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.min_le_reayNumber_two` | [Lean file](../../lib/TopComb/DivisibleSets/SimplicialBases.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.exists_forall_three_le_card` | [Lean file](../../lib/TopComb/DivisibleSets/SimplicialBases.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.three_le_card_of_pairwise_inter` | [Lean file](../../lib/TopComb/DivisibleSets/SimplicialBases.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.reayNumber_three_bounds` | [Lean file](../../lib/TopComb/DivisibleSets/SimplicialBases.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.reayNumber_of_parts_eq_dim_add_one` | [Lean file](../../lib/TopComb/DivisibleSets/ReayNumbers.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.isDivisiblePoint_crossBasis_iff` | [Lean file](../../lib/TopComb/DivisibleSets/Basic.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.card_crossBasis` | [Lean file](../../lib/TopComb/DivisibleSets/Basic.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.not_isDivisible_one_crossBasis` | [Lean file](../../lib/TopComb/DivisibleSets/Basic.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.exists_ne_isDivisiblePoint` | [Lean file](../../lib/TopComb/DivisibleSets/Basic.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.isDivisible_one_of_card` | [Lean file](../../lib/TopComb/DivisibleSets/Basic.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.isDivisiblePoint_iff_forall_le_card` | [Lean file](../../lib/TopComb/Convex/PlanarDivisiblePoints.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.convex_isDivisiblePoint` | [Lean file](../../lib/TopComb/DivisibleSets/Basic.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.isDivisible_one_of_convex` | [Lean file](../../lib/TopComb/DivisibleSets/Basic.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.isDivisible_one_of_finrank_eq_two` | [Lean file](../../lib/TopComb/DivisibleSets/Basic.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.exists_subset_isDivisible_one_of_convex` | [Lean file](../../lib/TopComb/DivisibleSets/Basic.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.exists_subset_isDivisible_one_of_finrank_eq_two` | [Lean file](../../lib/TopComb/DivisibleSets/PlanarSubsets.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |
| `TopComb.DivisibleSets.exists_subset_ne_isDivisiblePoint` | [Lean file](../../lib/TopComb/DivisibleSets/Basic.lean) | [Audit](../../lib/Audit/DivisibleSets.lean) |

## Differences from the paper

The statements are for sets with at least the given number of points; the paper has sets with
exactly this number.

The results on divisible sets are for an arbitrary finite-dimensional real vector space.

Partitions are given by colourings with r colours, so a part may be empty; hulls that intersect are
nonempty.

Corollary 5.1 has the additional condition r ≥ 2.


## Not formalized

- Theorem 4, quoted from J. R. Reay, An extension of Radon’s theorem (1968): (d+1)(r−1)+k+1 strongly
  independent points in ℝᵈ are (r,k)-divisible.
- The last clause of Lemma 6, that for m points in the plane and n = ⌈m/3⌉ the set of points of
  halfspace depth n is the convex hull of the n-divisible points.
- Conjectures 1 and 2.

## Sources consulted

- Printed paper (full text, pp. 238–244)
