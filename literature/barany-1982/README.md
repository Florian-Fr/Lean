# A generalization of Carathéodory's theorem

Imre Bárány, *A generalization of Carathéodory's theorem*, Discrete Mathematics 40(2–3), 141–152
(1982).

Source: doi:10.1016/0012-365X(82)90115-7 — https://doi.org/10.1016/0012-365X(82)90115-7

Formalized in this collection; the authors of the paper were not involved.

The colorful Carathéodory theorem, with versions for cones and for a prescribed point, and
applications to Helly type theorems, simple polytopes, points in many simplices and convex
functions. Theorems 2.1, 2.2, 2.3 and 5.1, and Theorem 3.1 for finite families.

Formalization: TopComb library; paper package 1710.07722.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.1 | `TopComb.exists_mem_convexHull_range_of_pairwise` | proved | At least d + 1 nonempty sets in dimension d such that x lies in the convex hull of the union of any two of them: x lies in the convex hull of a choice of one point from each. The printed hypothesis, x in the convex hull of every set, implies this one. The sets and the point are arbitrary. |
| Theorem 2.1, finite sets and the origin | `ColorfulKomiya.theorem_3_1` | proved | For k + 1 finite sets in ℝᵏ with 0 in every convex hull, some choice of one point from each set has 0 in its convex hull. |
| Theorem 2.2 | `TopComb.exists_mem_span_nnreal_range` | proved | For at least d nonempty sets in dimension d whose convex cones contain x, points z_i of the sets whose convex cone contains x. |
| Theorem 2.3 | `TopComb.exists_mem_convexHull_insert_range` | proved | For at least d sets with x in every convex hull and any point v, points z_i of the sets with x in the convex hull of v and the z_i. |
| Remark after Theorem 2.3: many choices | `TopComb.card_le_card_filter_mem_convexHull_range` | proved | If x lies in the convex hulls of all sets but A_i, at least \|A_i\| choices of one point from each set have x in their convex hull. |
| Theorem 3.1 (colorful Helly theorem) | `TopComb.Leray.colorful_helly_of_convex` | proved-weaker | More than d finite families of convex sets in dimension d, such that any choice of one set from each family has a common point: the members of one family have a common point. The printed theorem has families of compact convex sets that may be infinite. |
| Theorem 5.1 | `TopComb.exists_choose_sub_le_card_filter_mem_convexHull` | proved | For a set of N points in dimension d, some point lies in at least (d + 1)⁻ᵈ (C(N, d + 1) − (d²/d!) Nᵈ) of the simplices. This is the constant to which the paper improves Theorem 5.1 after its proof, with an explicit lower-order term. |
| Theorem 5.1, exact form | `TopComb.exists_mul_choose_le_card_filter_mem_convexHull` | proved | The number M of simplices satisfies N · C(⌊(N − 1)/(d + 1)⌋, d) ≤ (d + 1) M. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exists_mem_convexHull_range_of_pairwise` | [Lean file](../../lib/TopComb/Convex/VeryColorfulCaratheodory.lean) | [Audit](../../lib/Audit/VeryColorfulCaratheodory.lean) |
| `ColorfulKomiya.theorem_3_1` | [Lean file](../../papers/1710.07722/ColorfulKomiya/ColorfulCaratheodory.lean) | [Audit](../../papers/1710.07722/Audit.lean) |
| `TopComb.exists_mem_span_nnreal_range` | [Lean file](../../lib/TopComb/Convex/VeryColorfulCaratheodory.lean) | [Audit](../../lib/Audit/VeryColorfulCaratheodory.lean) |
| `TopComb.exists_mem_convexHull_insert_range` | [Lean file](../../lib/TopComb/Convex/VeryColorfulCaratheodory.lean) | [Audit](../../lib/Audit/VeryColorfulCaratheodory.lean) |
| `TopComb.card_le_card_filter_mem_convexHull_range` | [Lean file](../../lib/TopComb/Convex/VeryColorfulCaratheodory.lean) | [Audit](../../lib/Audit/VeryColorfulCaratheodory.lean) |
| `TopComb.Leray.colorful_helly_of_convex` | [Lean file](../../lib/TopComb/Leray/TopologicalHelly.lean) | [Audit](../../lib/Audit/LerayNumbers.lean) |
| `TopComb.exists_choose_sub_le_card_filter_mem_convexHull` | [Lean file](../../lib/TopComb/Convex/FirstSelection.lean) | [Audit](../../lib/Audit/VeryColorfulCaratheodory.lean) |
| `TopComb.exists_mul_choose_le_card_filter_mem_convexHull` | [Lean file](../../lib/TopComb/Convex/FirstSelection.lean) | [Audit](../../lib/Audit/VeryColorfulCaratheodory.lean) |

## Differences from the paper

The Lean statements allow more sets than the minimal number.

Theorem 3.1 is stated in Lean for finite families, without compactness. The case of infinite
families of compact sets follows by a compactness argument that is not formalized.

Theorem 6.1 is printed with the symbol for the least convex majorant. Its proof treats the greatest
convex minorant, and the theorem is meant with it.

Theorem 3.3 is meant for finite trees or finite families: the families of all rays on an infinite
path have connected unions, and their intersections are empty.


## Not formalized

- Corollary 2.4, with several points from each set.
- The theorem on directed cycles on p. 144.
- Theorems 3.2 and 3.3 on families with convex or connected unions.
- Theorem 4.1 on simple polytopes.
- Theorem 5.2, the sharp upper bound for the number of simplices with a common interior point.
- Theorems 6.1 and 6.2 on families of functions.

## Sources consulted

- Journal text, Discrete Mathematics 40 (1982), 141–152
