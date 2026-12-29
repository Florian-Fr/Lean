# A Quantitative Doignon-Bell-Scarf Theorem

Iskander Aliev, Robert Bassett, Jesús A. De Loera, Quentin Louveaux, *A Quantitative
Doignon-Bell-Scarf Theorem*, arXiv (2014).

Source: arXiv:1405.2480 — https://arxiv.org/abs/1405.2480

Formalized in this collection; the authors of the paper were not involved.

If a system of linear inequalities in n variables has exactly k integer solutions, then some of the
inequalities, at most c(n, k) of them, already have exactly these integer solutions. For k = 0 this
is the theorem of Doignon, Bell and Scarf with c(n, 0) = 2^n. The paper gives an upper bound for
c(n, k) that is exact for k = 1, and a form for closed convex sets. Theorems 1, 2 and 3, Corollary 2
and the equality c(n, 0) = 2^n.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.QuantitativeDBS.rows_number` | proved | There is a least number c(n, k) such that every finite system of linear inequalities in ℝⁿ with exactly k integer solutions has a subsystem of at most c(n, k) inequalities with the same integer solutions. |
| Theorem 1, upper bound | `TopComb.QuantitativeDBS.number_le` | proved | With q = ⌈2(k+1)/3⌉ the number c(n, k) is at most 2^n q − 2q + 2. |
| Theorem 1, matrix form | `TopComb.QuantitativeDBS.system` | proved | The same for a system Ax ≤ b with a real matrix A and a real vector b. |
| Abstract, the case k = 0 | `TopComb.QuantitativeDBS.no_points` | proved | The number c(n, 0) is equal to 2^n. |
| Theorem 2, the polytope | `TopComb.QuantitativeDBS.sharp_body` | proved | For every n there is a polytope in ℝⁿ with exactly one interior integer point and 2(2^n − 1) facets, and with exactly one integer point in the relative interior of each facet. |
| Theorem 2, removal of an inequality | `TopComb.QuantitativeDBS.delete_row` | proved | If one of the inequalities of this polytope is removed, then a further integer point lies in the interior. |
| Theorem 2, exact value | `TopComb.QuantitativeDBS.one_point` | proved | The number c(n, 1) is equal to 2(2^n − 1). |
| Theorem 3 | `TopComb.QuantitativeDBS.closed_family` | proved | Let a family of closed convex sets in ℝⁿ, at least one of them bounded, have exactly k integer points in its intersection. Then at most c(n, k) of the sets have exactly these integer points in their intersection. |
| Corollary 2 | `TopComb.QuantitativeDBS.quantitative_bound` | proved | Let q = ⌈2(k+1)/3⌉. If every choice of at most 2^n q − 2q + 2 members of a finite family of convex sets has more than k common integer points, then all members together have more than k common integer points. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.QuantitativeDBS.rows_number` | [Lean file](../../lib/TopComb/QuantitativeDBS/System.lean) | [Audit](../../lib/Audit/QuantitativeDBS.lean) |
| `TopComb.QuantitativeDBS.number_le` | [Lean file](../../lib/TopComb/QuantitativeDBS/System.lean) | [Audit](../../lib/Audit/QuantitativeDBS.lean) |
| `TopComb.QuantitativeDBS.system` | [Lean file](../../lib/TopComb/QuantitativeDBS/System.lean) | [Audit](../../lib/Audit/QuantitativeDBS.lean) |
| `TopComb.QuantitativeDBS.no_points` | [Lean file](../../lib/TopComb/QuantitativeDBS/Infeasible.lean) | [Audit](../../lib/Audit/QuantitativeDBS.lean) |
| `TopComb.QuantitativeDBS.sharp_body` | [Lean file](../../lib/TopComb/QuantitativeDBS/Facets.lean) | [Audit](../../lib/Audit/QuantitativeDBS.lean) |
| `TopComb.QuantitativeDBS.delete_row` | [Lean file](../../lib/TopComb/QuantitativeDBS/Facets.lean) | [Audit](../../lib/Audit/QuantitativeDBS.lean) |
| `TopComb.QuantitativeDBS.one_point` | [Lean file](../../lib/TopComb/QuantitativeDBS/Necessary.lean) | [Audit](../../lib/Audit/QuantitativeDBS.lean) |
| `TopComb.QuantitativeDBS.closed_family` | [Lean file](../../lib/TopComb/QuantitativeDBS/Closed.lean) | [Audit](../../lib/Audit/QuantitativeDBS.lean) |
| `TopComb.QuantitativeDBS.quantitative_bound` | [Lean file](../../lib/TopComb/QuantitativeDBS/Upper.lean) | [Audit](../../lib/Audit/QuantitativeDBS.lean) |

## Differences from the paper

The first step of the proof of Theorem 1 is that of the paper: the right-hand sides are shifted
until every inequality has its own integer point on its boundary, with at most k other integer
points in the convex hull. The integer points are then counted differently. The formal proof counts
the midpoints within the classes modulo 2, where it uses a linear order of the points. The paper
divides the polytope repeatedly by hyperplanes through two lattice points.

The polytope in the proof of Theorem 2 has other inequalities. There is one for each nonempty set of
coordinates and each sign, and the integer points in the facets are the indicator vectors of these
sets and their negatives.

The systems consist of affine functions on ℝⁿ. The theorems include the dimension n = 0, for which k
is 0 or 1.

Theorem 3 is proved for every number k ≥ 0. The paper states it for positive k. Any index set is
allowed for the family.

Corollary 2 is proved for convex sets in place of linear inequalities, with an explicit constant.


## Not formalized

- Section 4 after Theorem 3: the spaces of violators for integer programs, the algorithm for the l
  best solutions of an integer program, and Corollary 3 on its expected number of operations.
- Corollary 1 on the number of lattice points that are not vertices in a lattice polytope with many
  vertices. The corollary restates a lemma from which the paper derives Theorem 1.
- The remarks that the bound is not exact for n = 2 and k ≥ 3, and the question about c(n, 2).

## Sources consulted

- arXiv:1405.2480v3 (full text)
