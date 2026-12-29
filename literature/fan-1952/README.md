# A Generalization of Tucker's Combinatorial Lemma with Topological Applications

Ky Fan, *A Generalization of Tucker's Combinatorial Lemma with Topological Applications*, Annals of
Mathematics (2) 56(3), 431–437 (1952).

Source: doi:10.2307/1969651 — https://www.jstor.org/stable/1969651

Formalized in this collection; the authors of the paper were not involved.

A combinatorial lemma on antipodal labelings of triangulated spheres and balls that extends Tucker’s
lemma to any number of labels, with covering theorems for closed subsets of spheres and balls. The
combinatorial lemma for the n-sphere and for the n-disk, for all triangulations with the symmetry of
the paper, Theorems 1 and 2, Corollaries 1 and 2, and the remark after Theorem 2.

Formalization: TopComb library; paper package 2509.07247.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Combinatorial lemma for the n-sphere | `TopComb.CSTriangulation.odd_ncard_posAlternating` | proved | For every centrally symmetric triangulation of Sᵈ with nonzero integer labels, opposite at antipodal vertices and without an edge with opposite labels, the number of d-simplices with labels k₀, −k₁, k₂, …, (−1)ᵈk_d, 0 < k₀ < ⋯ < k_d, is odd. |
| Combinatorial lemma for the n-sphere (the other sign) | `TopComb.CSTriangulation.ncard_negAlternating_eq` | proved | The number of n-simplices with labels −k₀, k₁, −k₂, … equals the number of those with labels k₀, −k₁, k₂, …. Hence it is odd as well. |
| Combinatorial lemma for the n-sphere (number of labels) | `TopComb.CSTriangulation.succ_le_of_labels` | proved | With labels among ±1, …, ±m this requires m ≥ d + 1. |
| Tucker’s lemma for the n-sphere (consequence of the combinatorial lemma) | `TopComb.CSTriangulation.exists_complementary_edge` | proved | With labels ±1, …, ±n only, some edge of the triangulation has opposite labels. |
| Theorem 1 | `FanCovering.theorem_1_1` | proved | For m closed sets A_i without antipodal pairs such that every point or its antipode lies in one of them, there are n + 1 increasing indices and a point y with y and −y alternately in the sets of these indices. The printed theorem has 2m closed sets F₁, F₋₁, …; it is `FanCovering.fan_signed_closed_sets`. |
| Theorem 2 | `FanCovering.alternating_closed_cover` | proved | For m ≥ 1 closed sets that cover Sⁿ and contain no pair of antipodal points there are n + 2 increasing indices and a point p such that −p and p lie alternately in the sets of these indices. |
| Combinatorial lemma for the n-disk | `TopComb.BallTriangulation.odd_ncard_alternating` | proved | For every triangulation of the n-ball that is antipodally symmetric on the boundary, with nonzero integer labels, opposite at antipodal vertices of the boundary and without an edge with opposite labels, the number of n-simplices with labels ±(k₀, −k₁, k₂, …, (−1)ⁿk_n), 0 < k₀ < ⋯ < k_n, is odd. |
| Combinatorial lemma for the n-disk (sum of two numbers) | `TopComb.BallTriangulation.odd_ncard_add_ncard` | proved | The number of n-simplices with labels k₀, −k₁, k₂, … plus the number of those with labels −k₀, k₁, −k₂, … is odd. |
| Combinatorial lemma for the n-disk (number of labels) | `TopComb.BallTriangulation.succ_le_of_labels` | proved | With labels among ±1, …, ±m this requires m ≥ n + 1. |
| Theorem 1 with the sets of the paper | `FanCovering.fan_signed_closed_sets` | proved | Closed sets F_i, F₋ᵢ in Sⁿ with empty intersection for each i, such that every point p has an index i, positive or negative, with p ∈ F_i and −p ∈ F₋ᵢ: there are n + 1 increasing indices with a common point of F_{k₁}, F₋_{k₂}, F_{k₃}, …. |
| Corollary 1 | `FanCovering.fan_odd_functions` | proved | For m odd continuous functions on Sⁿ without a common zero there are n + 1 increasing indices and a point at which these functions have the largest absolute value of all m functions, with alternating signs starting with +. |
| Corollary 2 | `FanCovering.fan_signed_closed_sets_ball` | proved | 2m closed sets A_i, A₋ᵢ that cover the n-ball, disjoint for each i and with an index i with p ∈ A_i, −p ∈ A₋ᵢ for each point p of the boundary: for some n + 1 increasing indices one of the two alternating intersections is not empty. |
| Remark after Theorem 2 | `FanCovering.exists_mem_iff_neg_mem_of_card_eq` | proved | If n + 2 closed sets without antipodal pairs cover Sⁿ, any ⌊(n + 3)/2⌋ of them have a common point whose antipode is common to the other sets. The paper attributes this to A. W. Tucker. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.CSTriangulation.odd_ncard_posAlternating` | [Lean file](../../lib/TopComb/Simplicial/FanLemma.lean) | [Audit](../../lib/Audit/FanLemma.lean) |
| `TopComb.CSTriangulation.ncard_negAlternating_eq` | [Lean file](../../lib/TopComb/Simplicial/FanLemma.lean) | [Audit](../../lib/Audit/FanLemma.lean) |
| `TopComb.CSTriangulation.succ_le_of_labels` | [Lean file](../../lib/TopComb/Simplicial/FanLemma.lean) | [Audit](../../lib/Audit/FanLemma.lean) |
| `TopComb.CSTriangulation.exists_complementary_edge` | [Lean file](../../lib/TopComb/Simplicial/FanLemma.lean) | [Audit](../../lib/Audit/FanLemma.lean) |
| `FanCovering.theorem_1_1` | [Lean file](../../papers/2509.07247/FanCovering/Cyclic.lean) | [Audit](../../papers/2509.07247/Audit.lean) |
| `FanCovering.alternating_closed_cover` | [Lean file](../../papers/2509.07247/FanCovering/EvenDistribution.lean) | [Audit](../../papers/2509.07247/Audit.lean) |
| `TopComb.BallTriangulation.odd_ncard_alternating` | [Lean file](../../lib/TopComb/Simplicial/FanBall.lean) | [Audit](../../lib/Audit/FanBall.lean) |
| `TopComb.BallTriangulation.odd_ncard_add_ncard` | [Lean file](../../lib/TopComb/Simplicial/FanBall.lean) | [Audit](../../lib/Audit/FanBall.lean) |
| `TopComb.BallTriangulation.succ_le_of_labels` | [Lean file](../../lib/TopComb/Simplicial/FanBall.lean) | [Audit](../../lib/Audit/FanBall.lean) |
| `FanCovering.fan_signed_closed_sets` | [Lean file](../../papers/2509.07247/FanCovering/SignedClosedSets.lean) | [Audit](../../papers/2509.07247/AuditSignedClosedSets.lean) |
| `FanCovering.fan_odd_functions` | [Lean file](../../papers/2509.07247/FanCovering/SignedClosedSets.lean) | [Audit](../../papers/2509.07247/AuditSignedClosedSets.lean) |
| `FanCovering.fan_signed_closed_sets_ball` | [Lean file](../../papers/2509.07247/FanCovering/SignedClosedSets.lean) | [Audit](../../papers/2509.07247/AuditSignedClosedSets.lean) |
| `FanCovering.exists_mem_iff_neg_mem_of_card_eq` | [Lean file](../../papers/2509.07247/FanCovering/SignedClosedSets.lean) | [Audit](../../papers/2509.07247/AuditSignedClosedSets.lean) |

## Differences from the paper

The combinatorial lemma is printed for iterated barycentric subdivisions of the octahedral
subdivision. Lean has it for every finite centrally symmetric triangulation of the sphere, and for
every finite triangulation of the ball that is antipodally symmetric on the boundary.

The paper derives Corollary 2 as an immediate consequence of Theorem 1. The Lean proof enlarges the
ball by a collar on which only the condition on the boundary is used.

In Lean the indices start at 0, the sets with negative index are a second family, and the point in
Theorem 2 is replaced by its antipode.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- Journal text, Annals of Mathematics (2) 56, no. 3 (November 1952), 431–437,
  https://www.jstor.org/stable/1969651
