# Piercing convex sets and the Hadwiger–Debrunner (p, q)-problem

Noga Alon, Daniel J. Kleitman, *Piercing convex sets and the Hadwiger–Debrunner (p, q)-problem*,
Adv. Math. 96 (1992), 103–112.

Formalized in this collection; the authors of the paper were not involved.

If among any p members of a family of compact convex sets in ℝ^d some q have a common point, p ≥ q ≥
d + 1, then a number of points that depends only on p, q and d meets all members. The paper gives
the complete proof of this theorem, a bound of 345 points for the case p = 4, q = 3, d = 2, and a
consequence for families whose small subfamilies are pierced by few points. The (p, q)-theorem with
an explicit bound, the fractional Helly theorem, the lemma on points in many members, weak ε-nets,
linear programming duality for hypergraphs, and the theorem on families whose subfamilies are
pierced by few points.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.Piercing.exists_piercing_of_hasPQProperty_of_isCompact` | proved | For p ≥ q ≥ d + 1 and every family of nonempty compact convex sets in a Hausdorff topological vector space of dimension d with the (p, q)-property, at most (2(d + 1))^d ((d + 1) C(d(p − 1) + 1, d + 1))^{d+1} points meet all members. The family may be infinite. |
| Theorem 1.1, finite families | `TopComb.Piercing.exists_piercing_of_hasPQProperty` | proved | The same bound for finite families of nonempty convex sets, compact or not. |
| Theorem 2.1 (M. Katchalski, A. Liu) | `TopComb.Leray.exists_div_mul_le_ncard_of_convex` | proved | The fractional Helly theorem with δ(α, d) = α/(d + 1). |
| Theorem 2.1, sharp value (G. Kalai, J. Eckhoff) | `TopComb.Leray.fractional_helly_of_convex` | proved | The fractional Helly theorem with δ(α, d) = 1 − (1 − α)^{1/(d+1)}. |
| Lemma 2.2 | `TopComb.Piercing.exists_forall_le_load_of_hasPQProperty` | proved | For probability weights on a finite family of nonempty convex sets with the (p, d + 1)-property, some point lies in members of total weight at least 1/((d + 1) C(d(p − 1) + 1, d + 1)). The weights aᵢ/m give the statement for aᵢ copies of Aᵢ. The lemma asserts that a positive constant exists; the constant of its proof is min{1/(2p²), 1/(2(d + 1) C(p, d + 1))}. |
| Corollary 2.4 (compare) | `TopComb.Piercing.exists_mem_probVectors_vecMul_le_le_mulVec` | proved-weaker | The minimax theorem for real matrices, the source of the weights in Corollary 2.4. The equivalence of (i) and (ii) is not a separate statement. |
| Corollary 2.4, linear programming duality (compare) | `TopComb.Piercing.fractionalTransversalNumber_eq` | proved | For a finite family of nonempty sets the fractional transversal number equals the fractional matching number. |
| Theorem 2.6 (N. Alon, I. Bárány, Z. Füredi, D. J. Kleitman) | `TopComb.Piercing.exists_weakNet` | proved | For every finite family of points in a real vector space of dimension d and every ε > 0, at most (2(d + 1))^d/ε^{d+1} points meet every convex set that contains at least the fraction ε of the members of the family. |
| Theorem 2.7 (I. Bárány) | `TopComb.exists_mul_choose_le_card_filter_mem_convexHull` | proved-weaker | For a set of n points in dimension d, some point lies in at least n C(⌊(n − 1)/(d + 1)⌋, d)/(d + 1) of the simplices with vertices in the set. Theorem 2.7 is for multisets, with a constant positive fraction for every number of points. |
| Section 3, p = 4, q = 3, d = 2 (compare) | `TopComb.Piercing.exists_piercing_of_four_three` | proved-weaker | 41674500 points suffice for families of convex sets in the plane with the (4, 3)-property. Section 3 gives the bound 345. |
| Theorem 4.1 | `TopComb.Piercing.exists_piercing_of_forall_exists_piercing` | proved | If any x members of a family of nonempty compact convex sets in dimension d are pierced by fewer than x/d points, x ≥ d + 1, then the family has the (x, d + 1)-property and is pierced by the number of points in Theorem 1.1 for p = x. |
| Theorem 4.1, the (x, d + 1)-property | `TopComb.Piercing.hasPQProperty_of_forall_exists_piercing` | proved | The (x, d + 1)-property in Theorem 4.1, for arbitrary sets. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Piercing.exists_piercing_of_hasPQProperty_of_isCompact` | [Lean file](../../lib/TopComb/Piercing/PQ.lean) | [Audit](../../lib/Audit/Piercing.lean) |
| `TopComb.Piercing.exists_piercing_of_hasPQProperty` | [Lean file](../../lib/TopComb/Piercing/PQ.lean) | [Audit](../../lib/Audit/Piercing.lean) |
| `TopComb.Leray.exists_div_mul_le_ncard_of_convex` | [Lean file](../../lib/TopComb/Leray/FractionalHelly.lean) | [Audit](../../lib/Audit/LerayNumbers.lean) |
| `TopComb.Leray.fractional_helly_of_convex` | [Lean file](../../lib/TopComb/Leray/FractionalHelly.lean) | [Audit](../../lib/Audit/CliquesWithoutInducedFourCycle.lean) |
| `TopComb.Piercing.exists_forall_le_load_of_hasPQProperty` | [Lean file](../../lib/TopComb/Piercing/PQ.lean) | [Audit](../../lib/Audit/Piercing.lean) |
| `TopComb.Piercing.exists_mem_probVectors_vecMul_le_le_mulVec` | [Lean file](../../lib/TopComb/Piercing/Duality.lean) | [Audit](../../lib/Audit/Piercing.lean) |
| `TopComb.Piercing.fractionalTransversalNumber_eq` | [Lean file](../../lib/TopComb/Piercing/Duality.lean) | [Audit](../../lib/Audit/Piercing.lean) |
| `TopComb.Piercing.exists_weakNet` | [Lean file](../../lib/TopComb/Piercing/WeakNets.lean) | [Audit](../../lib/Audit/Piercing.lean) |
| `TopComb.exists_mul_choose_le_card_filter_mem_convexHull` | [Lean file](../../lib/TopComb/Convex/FirstSelection.lean) | [Audit](../../lib/Audit/VeryColorfulCaratheodory.lean) |
| `TopComb.Piercing.exists_piercing_of_four_three` | [Lean file](../../lib/TopComb/Piercing/Overview.lean) | [Audit](../../lib/Audit/Piercing.lean) |
| `TopComb.Piercing.exists_piercing_of_forall_exists_piercing` | [Lean file](../../lib/TopComb/Piercing/PQ.lean) | [Audit](../../lib/Audit/Piercing.lean) |
| `TopComb.Piercing.hasPQProperty_of_forall_exists_piercing` | [Lean file](../../lib/TopComb/Piercing/PQ.lean) | [Audit](../../lib/Audit/Piercing.lean) |

## Differences from the paper

The members of the family are assumed to be nonempty, since no point lies in an empty set.

In Theorem 4.1 the bound is printed as M(x, d + 1; d + 1). The formal statement has the bound for
dimension d, that is, for M(x, d + 1; d), which the proof gives, and the condition x ≥ d + 1 is
added.

The constants differ.


## Not formalized

- Section 3: the bound M(4, 3; 2) ≤ 345.
- Corollary 2.4 as an equivalence, and Corollary 2.5 on finite multisets.
- Theorem 2.7 for multisets of any size.

## Sources consulted

- Author’s manuscript (full text, 11 pages)
