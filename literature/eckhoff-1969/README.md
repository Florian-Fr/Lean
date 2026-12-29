# Der Satz von Radon in konvexen Produktstrukturen II

Jürgen Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*, Monatsh. Math. 73 (1969),
7–30.

Source: 10.1007/BF01297698 — https://doi.org/10.1007/BF01297698

Formalized in this collection; the authors of the paper were not involved.

Radon’s theorem for the convexity on ℝⁿ whose convex sets are the products of convex sets in the
factors of a decomposition of ℝⁿ. The paper determines the Radon number of axis-parallel boxes,
shows that a decomposition into two factors does not change the Radon number, and bounds it for all
decompositions. The bound uses the least number of Radon partitions of s points in ℝⁿ, which is
determined as well. Satz 3, 4 and 5 with the values that the paper derives from them: the Radon
number of boxes, the least number of Radon partitions with the case of equality, the upper bound by
counting, two factors, and formulas (11.1) to (11.5). Not formalized are statements (8.24), (11.7),
(11.8) and (11.9).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Formula (6.2) | `TopComb.RadonPartitions.productRadonNumber_le_sum` | proved | The Radon number of a product is at most that of ℝⁿ, where n is the sum of the dimensions. |
| Formula (6.2), arbitrary spaces | `TopComb.RadonPartitions.radonNumber_euclideanProduct_le_finrank` | proved | The same for finite-dimensional real vector spaces. |
| Formula (6.3) | `TopComb.RadonPartitions.productRadonNumber_one_factor` | proved | The Radon number of ℝⁿ; in the count of the library it is n+2. |
| Hilfssatz 1, formula (7.1) | `TopComb.RadonPartitions.exists_injective_superset` | proved | If 2k < q, then the k-subsets of a set with q elements have distinct supersets with k+1 elements. The paper has k < ⌊q/2⌋. |
| Hilfssatz 1, formula (7.2) | `TopComb.RadonPartitions.exists_injective_disjoint` | proved | The sets with ⌊q/2⌋ elements that contain a fixed element have distinct disjoint sets of the same size. |
| Disjoint pairs in the proof of Satz 3 | `TopComb.RadonPartitions.exists_isMatchingMap_disjoint` | proved | The sets with ⌊q/2⌋ elements can be arranged in disjoint pairs, except for at most one. The proof uses Gallai’s lemma on maximum matchings in place of the exchange of pairs in the paper. |
| Satz 3 | `TopComb.RadonPartitions.radonNumber_boxConvexity_le_iff` | proved | For n ≥ 1 every q points in ℝⁿ have a partition into two parts whose bounding boxes meet if and only if 2n < C(q, ⌊q/2⌋). |
| Satz 3, as a minimum | `TopComb.RadonPartitions.isLeast_radonNumber_boxConvexity` | proved | The Radon number of axis-parallel boxes is the least q with 2n < C(q, ⌊q/2⌋). The paper has r+2 for q. |
| Hilfssatz 2 | `TopComb.card_linearSignPatterns_eq_iff` | proved | The number of regions of s hyperplanes through the origin in general position. The regions are counted as strict sign patterns of linear functionals at s vectors. |
| Hilfssatz 2, arbitrary position (further result) | `TopComb.card_linearSignPatterns_le` | proved | The same number is an upper bound for arbitrary vectors. |
| Satz 4, recursion (8.1) | `TopComb.RadonPartitions.minRadonPartitions_succ_succ` | proved | The recursion for f(n,s). |
| Satz 4, few points | `TopComb.RadonPartitions.minRadonPartitions_of_le` | proved | f(n,s) = 0 for s ≤ n+1. |
| Satz 4, one half of (8.2) | `TopComb.RadonPartitions.minRadonPartitions_one` | proved | f(1,s) = 2^(s−1) − s. |
| Satz 4, other half of (8.2) | `TopComb.RadonPartitions.minRadonPartitions_add_two` | proved | f(n,n+2) = 1. |
| Satz 4, formula (8.3) | `TopComb.RadonPartitions.isLeast_minRadonPartitions` | proved | For n ≥ 1 the least number of Radon partitions of s points in ℝⁿ is the sum of the binomial coefficients C(s−1,j) with j ≤ s−n−2. |
| Satz 4, lower bound for families | `TopComb.RadonPartitions.minRadonPartitions_le_card` | proved | The bound for s points with repetitions in a space of dimension at most n. |
| Satz 4, statement (8.4) | `TopComb.RadonPartitions.card_radonPartitions_eq_iff` | proved | Equality holds if and only if the points are in general position. |
| Formula (8.20) | `TopComb.RadonPartitions.minRadonPartitions_add_reflect` | proved | f(n,s) + f(s−n−2,s) = 2^(s−1). |
| Formula (8.21) | `TopComb.RadonPartitions.minRadonPartitions_two_mul_add_two` | proved | f(n,2n+2) = 2^(2n). |
| Formula (8.22) | `TopComb.RadonPartitions.sum_minRadonPartitions` | proved | The sum of f(i,s) for 1 ≤ i ≤ s−3. |
| Formula (8.23), first part | `TopComb.RadonPartitions.minRadonPartitions_add_three` | proved | f(n,n+3) = n+3. |
| Formula (8.23), second part | `TopComb.RadonPartitions.minRadonPartitions_two` | proved | The value of f(2,s). |
| Formula (9.1) | `TopComb.RadonPartitions.productRadonNumber_two_factors` | proved | The Radon number of the product of ℝᵐ and ℝⁿ is that of ℝᵐ⁺ⁿ. |
| Formula (9.1), point configuration | `TopComb.RadonPartitions.exists_unique_common_partition` | proved | Two families of m+n+2 points in ℝᵐ and in ℝⁿ with at most one common Radon partition. The configuration replaces the one of Hilfssatz 3. |
| Satz 5 | `TopComb.RadonPartitions.productRadonNumber_le_of_lt` | proved | The upper bound for k factors of dimensions n_i ≥ 1. Every r with inequality (10.1) and r ≥ n_i for all i is an upper bound. The condition r ≥ n_i is added here. |
| Satz 5, arbitrary spaces | `TopComb.RadonPartitions.radonNumber_euclideanProduct_le_of_lt` | proved | The same for finite-dimensional real vector spaces. |
| Satz 5, estimate (10.5) | `TopComb.RadonPartitions.card_not_isRadonPart_add_le` | proved | The estimate for partitions with at least two points in each part, stated for the partitions that are not Radon partitions. |
| Formula (10.7) | `TopComb.RadonPartitions.two_factors_bound_iff` | proved | For two factors of dimensions m and n, the inequality of Satz 5 holds for r ≥ max(m,n) if and only if r ≥ m+n. |
| Formula (11.1) | `TopComb.RadonPartitions.productRadonNumber_one_mul_mul` | proved | The Radon number of ℝ × ℝᵐ × ℝⁿ. |
| Formula (11.2) | `TopComb.RadonPartitions.productRadonNumber_two_mul_mul` | proved | The Radon number of ℝ² × ℝᵐ × ℝⁿ for m, n ≥ 2. |
| Formula (11.3) | `TopComb.RadonPartitions.productRadonNumber_one_one_mul_mul` | proved | The Radon number of ℝ × ℝ × ℝᵐ × ℝⁿ for m, n ≥ 1. |
| Formula (11.4) | `TopComb.RadonPartitions.productRadonNumber_one_two_mul_mul` | proved | The Radon number of ℝ × ℝ² × ℝᵐ × ℝⁿ for m, n ≥ 2 and (m,n) ≠ (2,2). |
| Formula (11.5) | `TopComb.RadonPartitions.productRadonNumber_one_one_one_mul_mul` | proved | The Radon number of ℝ × ℝ × ℝ × ℝᵐ × ℝⁿ for m, n ≥ 1 and (m,n) ≠ (1,1). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.RadonPartitions.productRadonNumber_le_sum` | [Lean file](../../lib/TopComb/RadonPartitions/Values.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.radonNumber_euclideanProduct_le_finrank` | [Lean file](../../lib/TopComb/RadonPartitions/Product.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.productRadonNumber_one_factor` | [Lean file](../../lib/TopComb/RadonPartitions/Values.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.exists_injective_superset` | [Lean file](../../lib/TopComb/RadonPartitions/DisjointPairs.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.exists_injective_disjoint` | [Lean file](../../lib/TopComb/RadonPartitions/DisjointPairs.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.exists_isMatchingMap_disjoint` | [Lean file](../../lib/TopComb/RadonPartitions/DisjointPairs.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.radonNumber_boxConvexity_le_iff` | [Lean file](../../lib/TopComb/RadonPartitions/Boxes.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.isLeast_radonNumber_boxConvexity` | [Lean file](../../lib/TopComb/RadonPartitions/Boxes.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.card_linearSignPatterns_eq_iff` | [Lean file](../../lib/TopComb/Arrangement/LinearSignPatterns.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.card_linearSignPatterns_le` | [Lean file](../../lib/TopComb/Arrangement/LinearSignPatterns.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.minRadonPartitions_succ_succ` | [Lean file](../../lib/TopComb/RadonPartitions/Count.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.minRadonPartitions_of_le` | [Lean file](../../lib/TopComb/RadonPartitions/Count.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.minRadonPartitions_one` | [Lean file](../../lib/TopComb/RadonPartitions/Count.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.minRadonPartitions_add_two` | [Lean file](../../lib/TopComb/RadonPartitions/Count.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.isLeast_minRadonPartitions` | [Lean file](../../lib/TopComb/RadonPartitions/Count.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.minRadonPartitions_le_card` | [Lean file](../../lib/TopComb/RadonPartitions/Count.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.card_radonPartitions_eq_iff` | [Lean file](../../lib/TopComb/RadonPartitions/Count.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.minRadonPartitions_add_reflect` | [Lean file](../../lib/TopComb/RadonPartitions/Count.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.minRadonPartitions_two_mul_add_two` | [Lean file](../../lib/TopComb/RadonPartitions/Count.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.sum_minRadonPartitions` | [Lean file](../../lib/TopComb/RadonPartitions/Count.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.minRadonPartitions_add_three` | [Lean file](../../lib/TopComb/RadonPartitions/Count.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.minRadonPartitions_two` | [Lean file](../../lib/TopComb/RadonPartitions/Count.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.productRadonNumber_two_factors` | [Lean file](../../lib/TopComb/RadonPartitions/Values.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.exists_unique_common_partition` | [Lean file](../../lib/TopComb/RadonPartitions/UniqueCommonPartition.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.productRadonNumber_le_of_lt` | [Lean file](../../lib/TopComb/RadonPartitions/Values.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.radonNumber_euclideanProduct_le_of_lt` | [Lean file](../../lib/TopComb/RadonPartitions/ProductBound.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.card_not_isRadonPart_add_le` | [Lean file](../../lib/TopComb/RadonPartitions/ProductBound.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.two_factors_bound_iff` | [Lean file](../../lib/TopComb/RadonPartitions/ProductBound.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.productRadonNumber_one_mul_mul` | [Lean file](../../lib/TopComb/RadonPartitions/Values.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.productRadonNumber_two_mul_mul` | [Lean file](../../lib/TopComb/RadonPartitions/Values.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.productRadonNumber_one_one_mul_mul` | [Lean file](../../lib/TopComb/RadonPartitions/Values.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.productRadonNumber_one_two_mul_mul` | [Lean file](../../lib/TopComb/RadonPartitions/Values.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |
| `TopComb.RadonPartitions.productRadonNumber_one_one_one_mul_mul` | [Lean file](../../lib/TopComb/RadonPartitions/Values.lean) | [Audit](../../lib/Audit/RadonPartitions.lean) |

## Differences from the paper

The library counts the least number of points that always have a Radon partition; the number r in
the paper is smaller by two.

Satz 5 has the additional condition r ≥ n_i for all i. Without it, inequality (10.1) holds for some
smaller r, for example for r = 1 and the dimensions (1,3), where the Radon number in the notation of
the paper is 4.

Formulas (11.2) and (11.4) have the condition m, n ≥ 2, which the paper states in the proof.

Families of points may have repetitions, and the points need not be distinct.


## Not formalized

- Hilfssatz 3, the description of the Radon partitions of an explicit set of m+n+1 points, and the
  analogous statement (11.6).
- Formula (8.24), the number of Radon partitions of an arbitrary set in the plane, which the paper
  states without proof.
- Statement (11.7), that the Radon number equals that of ℝⁿ only for at most two factors and for
  three factors one of which is a line.
- The bounds (11.8) for products of convex pagodas, the three values (11.9), and the numerical
  tables.

## Sources consulted

- Printed paper (full text, pp. 7–30)
