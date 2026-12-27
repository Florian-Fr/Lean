# Piercing convex sets

Noga Alon, Daniel J. Kleitman, *Piercing convex sets*, Bull. Amer. Math. Soc. (N.S.) 27 (1992),
252–256.

Source: arXiv:math/9210213 — https://arxiv.org/abs/math/9210213

Formalized in this collection; the authors of the paper were not involved.

The announcement of the (p, q)-theorem. If among any p members of a family of compact convex sets in
ℝ^d some q have a common point, p ≥ q ≥ d + 1, then a number of points that depends only on p, q and
d meets all members. This answers a question of H. Hadwiger and H. Debrunner. The (p, q)-theorem for
families of compact convex sets (Theorem 1.1) and its consequence for families whose subfamilies are
pierced by few points (Theorem 1.2), and the three tools of the proof: the fractional Helly theorem,
linear programming duality and weak ε-nets.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.Piercing.exists_piercing_of_hasPQProperty_of_isCompact` | proved | For p ≥ q ≥ d + 1 and every family of nonempty compact convex sets in a Hausdorff topological vector space of dimension d with the (p, q)-property, at most (2(d + 1))^d ((d + 1) C(d(p − 1) + 1, d + 1))^{d+1} points meet all members. The family may be infinite. |
| Theorem 1.1 for finite families, Section 2 | `TopComb.Piercing.exists_piercing_of_hasPQProperty` | proved | The same bound for finite families of nonempty convex sets, compact or not. |
| Theorem 1.1, p = 4, q = 3, d = 2 | `TopComb.Piercing.exists_piercing_of_four_three` | proved | The case that the introduction singles out as the smallest one that was open: 41674500 points suffice. |
| Theorem 1.2 | `TopComb.Piercing.exists_piercing_of_forall_exists_piercing` | proved | If any x members of a family of nonempty compact convex sets in dimension d are pierced by fewer than x/d points, x ≥ d + 1, then the family has the (x, d + 1)-property and is pierced by the number of points in Theorem 1.1 for p = x. By the definition of M(x, d + 1; d) the first part gives the bound of the paper. |
| Theorem 1.2 (compare) | `TopComb.Piercing.hasPQProperty_of_forall_exists_piercing` | proved | The (x, d + 1)-property in Theorem 1.2, for arbitrary sets. |
| Theorem 2.1 (M. Katchalski, A. Liu) | `TopComb.Leray.exists_div_mul_le_ncard_of_convex` | proved | The fractional Helly theorem with δ(α, d) = α/(d + 1). |
| Theorem 2.1, sharp version (G. Kalai, J. Eckhoff) | `TopComb.Leray.fractional_helly_of_convex` | proved | The same with δ(α, d) = 1 − (1 − α)^{1/(d+1)}. For α = 1 this gives δ = 1, as in the remark after Theorem 2.1. |
| Lemma 2.2 | `TopComb.Piercing.exists_forall_le_load_of_hasPQProperty` | proved | For probability weights on a finite family of nonempty convex sets with the (p, d + 1)-property, p ≥ d + 1, some point lies in members of total weight at least β = 1/((d + 1) C(d(p − 1) + 1, d + 1)). The weights a_i/m give the statement for a_i copies of A_i. |
| Corollary 2.4 (compare) | `TopComb.Piercing.exists_mem_probVectors_vecMul_le_le_mulVec` | proved-weaker | The minimax theorem for real matrices. Applied to the incidence matrix of edges and vertices it is the source of the weights in Corollary 2.4. The equivalence of (i) and (ii) is not a separate statement. |
| Theorem 2.6 (N. Alon, I. Bárány, Z. Füredi, D. J. Kleitman) | `TopComb.Piercing.exists_weakNet` | proved | For every finite family of n ≥ 1 points in a real vector space of dimension d and every ε > 0, at most (2(d + 1))^d/ε^{d+1} points meet every convex set that contains at least εn members of the family. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Piercing.exists_piercing_of_hasPQProperty_of_isCompact` | [Lean file](../../lib/TopComb/Piercing/PQ.lean) | [Audit](../../lib/Audit/Piercing.lean) |
| `TopComb.Piercing.exists_piercing_of_hasPQProperty` | [Lean file](../../lib/TopComb/Piercing/PQ.lean) | [Audit](../../lib/Audit/Piercing.lean) |
| `TopComb.Piercing.exists_piercing_of_four_three` | [Lean file](../../lib/TopComb/Piercing/Overview.lean) | [Audit](../../lib/Audit/Piercing.lean) |
| `TopComb.Piercing.exists_piercing_of_forall_exists_piercing` | [Lean file](../../lib/TopComb/Piercing/PQ.lean) | [Audit](../../lib/Audit/Piercing.lean) |
| `TopComb.Piercing.hasPQProperty_of_forall_exists_piercing` | [Lean file](../../lib/TopComb/Piercing/PQ.lean) | [Audit](../../lib/Audit/Piercing.lean) |
| `TopComb.Leray.exists_div_mul_le_ncard_of_convex` | [Lean file](../../lib/TopComb/Leray/FractionalHelly.lean) | [Audit](../../lib/Audit/LerayNumbers.lean) |
| `TopComb.Leray.fractional_helly_of_convex` | [Lean file](../../lib/TopComb/Leray/FractionalHelly.lean) | [Audit](../../lib/Audit/LerayNumbers.lean) |
| `TopComb.Piercing.exists_forall_le_load_of_hasPQProperty` | [Lean file](../../lib/TopComb/Piercing/PQ.lean) | [Audit](../../lib/Audit/Piercing.lean) |
| `TopComb.Piercing.exists_mem_probVectors_vecMul_le_le_mulVec` | [Lean file](../../lib/TopComb/Piercing/Duality.lean) | [Audit](../../lib/Audit/Piercing.lean) |
| `TopComb.Piercing.exists_weakNet` | [Lean file](../../lib/TopComb/Piercing/WeakNets.lean) | [Audit](../../lib/Audit/Piercing.lean) |

## Differences from the paper

The members of the family are assumed to be nonempty. The paper uses this without mention, since no
point lies in an empty set.

The paper states that a finite bound exists and announces the details for a later paper. Lean gives
an explicit bound, which depends only on p and d.

Lean replaces the lemma of Farkas (Lemma 2.3) by the minimax theorem for matrices, and works with
weights on finitely many points in place of the multiset of Corollary 2.5.

The printed bound in Theorem 1.2 and in the example before it is M(x, d + 1; d + 1), with d + 1 as
the dimension; the intended bound is M(x, d + 1; d), for sets in ℝ^d. Lean assumes x ≥ d + 1, for
which this number is defined.


## Not formalized

- The example before Theorem 1.2: for every ε > 0 and every probability measure on ℝ^d, a number of
  points that depends only on ε and d meets all compact convex sets of measure at least ε.
- Lemma 2.3, the equivalence in Corollary 2.4 and Corollary 2.5 as separate statements.
- The remarks on the numbers M(p, q; d) in the introduction: the bound p − q + 1 and the theorem of
  H. Hadwiger and H. Debrunner on equality for p(d − 1) < (q − 1)d, the example M(4, 3; 2) ≥ 3 of L.
  Danzer and B. Grünbaum, and the hyperplanes in general position for q ≤ d.

## Sources consulted

- https://arxiv.org/abs/math/9210213v1 (full text)
