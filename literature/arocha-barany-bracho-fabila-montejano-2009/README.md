# Very colorful theorems

Jorge L. Arocha, Imre Bárány, Javier Bracho, Ruy Fabila, Luis Montejano, *Very colorful theorems*,
Discrete & Computational Geometry 42(2), 142–154 (2009).

Source: doi:10.1007/s00454-009-9180-4 — https://doi.org/10.1007/s00454-009-9180-4

Formalized in this collection; the authors of the paper were not involved.

Colorful versions of the theorems of Carathéodory, Kirchberger, Tverberg, Helly and Hadwiger in
which the conclusion holds for two or more colors. Theorems 1, 3, 5, 6, 9 and 10 and Corollary 4.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.exists_mem_convexHull_range_of_pairwise` | proved | At least d+1 nonempty sets in dimension d such that x lies in the convex hull of the union of any two of them: x lies in the convex hull of a choice of one point from each. |
| Theorem 3 | `TopComb.exists_transversal_iInter_convexHull_of_pairwise` | proved | At least (r − 1)(d + 1) + 1 sets of points in r colors, such that for any two of the sets the r color classes of their union have intersecting convex hulls: some choice of one point from each set has the same property. |
| Theorem 3, hypothesis for each set | `TopComb.exists_transversal_iInter_convexHull` | proved-weaker | At least (r-1)(d+1)+1 sets of points in r colors, the color classes of each having intersecting convex hulls: some transversal has the same property. |
| Corollary 4 | `TopComb.exists_isTverbergTuple_card_le` | proved | A Tverberg r-tuple in dimension d contains one with at most (r − 1)(d + 1) + 1 points. The paper asks for exactly this number, which presupposes that the r-tuple has at least as many points. |
| Theorem 5 (Tverberg’s theorem) | `TopComb.exists_tverberg_partition_finset` | proved | A set of at least (r − 1)(d + 1) + 1 points in ℝᵈ is the union of r pairwise disjoint sets whose convex hulls have a common point. |
| Theorem 9 (colorful Helly theorem) | `TopComb.Leray.exists_colorClass_nonempty_iInter` | proved | Finitely many convex sets in dimension d with d + 1 colors, such that any d + 1 of them with different colors have a common point: the sets of some color have a common point. Compactness is not needed. |
| Theorem 10 | `TopComb.Leray.exists_colorClasses_nonempty_iInter_of_card` | proved | At least d + 1 convex sets in dimension d with d + 1 colors, such that any d + 1 of them with at least m colors have a common point: there are d + 2 − m colors such that all sets of these colors have a common point. Compactness is not needed. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exists_mem_convexHull_range_of_pairwise` | [Lean file](../../lib/TopComb/Convex/VeryColorfulCaratheodory.lean) | [Audit](../../lib/Audit/VeryColorfulCaratheodory.lean) |
| `TopComb.exists_transversal_iInter_convexHull_of_pairwise` | [Lean file](../../lib/TopComb/Convex/ColorfulKirchberger.lean) | [Audit](../../lib/Audit/VeryColorfulCaratheodory.lean) |
| `TopComb.exists_transversal_iInter_convexHull` | [Lean file](../../lib/TopComb/Convex/ColorfulKirchberger.lean) | [Audit](../../lib/Audit/VeryColorfulCaratheodory.lean) |
| `TopComb.exists_isTverbergTuple_card_le` | [Lean file](../../lib/TopComb/Convex/Kirchberger.lean) | [Audit](../../lib/Audit/Convex.lean) |
| `TopComb.exists_tverberg_partition_finset` | [Lean file](../../lib/TopComb/Tverberg/AffineColored.lean) | [Audit](../../lib/Audit/AffineColoredTverberg.lean) |
| `TopComb.Leray.exists_colorClass_nonempty_iInter` | [Lean file](../../lib/TopComb/Leray/VeryColorfulHelly.lean) | [Audit](../../lib/Audit/VeryColorfulHelly.lean) |
| `TopComb.Leray.exists_colorClasses_nonempty_iInter_of_card` | [Lean file](../../lib/TopComb/Leray/VeryColorfulHelly.lean) | [Audit](../../lib/Audit/VeryColorfulHelly.lean) |

## Differences from the paper

Sets may be infinite in Theorems 1 and 3, and the number of sets may exceed the required minimum.

Theorem 6 for r linear maps f_j from a simplex to ℝᵈ is the case of Theorem 3 in which the set with
index i has the single point f_j(v_i) of color j.

In Theorem 8 the condition is added that no member contains two antipodal points. On the circle, let
color 1 consist of the closed left and right half circles, color 2 of the closed upper and lower
half circles, and color 3 of all four. Then any three sets of different colors have a common point,
but the sets of no two colors do.


## Not formalized

- Proposition 7 on open half-spaces through the origin.
- Theorem 8 on spherically convex sets.
- Theorem 11 on line transversals in the plane.

## Sources consulted

- Coauthor’s manuscript, dated 20 March 2008
