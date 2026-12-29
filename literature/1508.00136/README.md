# Bounds on equiangular lines and on related spherical codes

Boris Bukh, *Bounds on equiangular lines and on related spherical codes*, arXiv (2015).

Source: arXiv:1508.00136 — https://arxiv.org/abs/1508.00136

Formalized in this collection; the authors of the paper were not involved.

For every β with 0 < β ≤ 1 there is a constant c such that a set of unit vectors in d-dimensional
space with all pairwise inner products in [−1, −β] ∪ {α} has at most c d elements. The constant does
not depend on α. In particular, the number of lines in d-dimensional space with one fixed angle
between any two of them grows at most linearly in d. Theorem 1 and its consequence for equiangular
lines.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.OneAngle.maximum_bound` | proved | For every β with 0 < β ≤ 1 there is a constant c such that for all real α and all d the largest size of a spherical code in ℝ^d with inner products in [−1, −β] ∪ {α} is attained and is at most c d. |
| Theorem 1, all codes | `TopComb.OneAngle.spherical_bound` | proved | Every spherical code in ℝ^d with inner products in [−1, −β] ∪ {α} is finite and has at most c d elements, where c depends only on β. |
| Theorem 1, inner product spaces | `TopComb.OneAngle.linear_bound` | proved | The same bound in every finite-dimensional real inner product space. |
| Equiangular lines, unit vectors | `TopComb.OneAngle.direction_bound` | proved | For every real a there is a constant c such that a set of unit vectors in ℝ^d whose pairwise inner products have absolute value a has at most c d elements. |
| Equiangular lines | `TopComb.OneAngle.equiangular_lines` | proved | For every real a there is a constant c such that a set of lines through the origin of ℝ^d, any two of which have an angle with cosine a, has at most c d elements. |
| Lemma 2, form used in the proof | `TopComb.OneAngle.negative_card` | proved-weaker | If 32 < β² n, then a set of unit vectors with pairwise inner products at most −β has fewer than n elements. |
| Lemma 3(i), form used in the proof | `TopComb.OneAngle.Uniform.independent` | proved-weaker | If all pairwise inner products in a finite set of unit vectors are equal, then the set is linearly independent after the removal of any one element. |
| Proof, step in place of Lemmas 4 to 6 | `TopComb.OneAngle.separated_card` | proved | Two sets of unit vectors with all inner products between them equal to α, and all inner products inside them at most α, are compared by their means. If the first set is large and some unit vector separates the two sets, then the second set is small. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.OneAngle.maximum_bound` | [Lean file](../../lib/TopComb/OneAngle/Spherical.lean) | [Audit](../../lib/Audit/OneAngle.lean) |
| `TopComb.OneAngle.spherical_bound` | [Lean file](../../lib/TopComb/OneAngle/Spherical.lean) | [Audit](../../lib/Audit/OneAngle.lean) |
| `TopComb.OneAngle.linear_bound` | [Lean file](../../lib/TopComb/OneAngle/Bound.lean) | [Audit](../../lib/Audit/OneAngle.lean) |
| `TopComb.OneAngle.direction_bound` | [Lean file](../../lib/TopComb/OneAngle/Spherical.lean) | [Audit](../../lib/Audit/OneAngle.lean) |
| `TopComb.OneAngle.equiangular_lines` | [Lean file](../../lib/TopComb/OneAngle/Spherical.lean) | [Audit](../../lib/Audit/OneAngle.lean) |
| `TopComb.OneAngle.negative_card` | [Lean file](../../lib/TopComb/OneAngle/Means.lean) | [Audit](../../lib/Audit/OneAngle.lean) |
| `TopComb.OneAngle.Uniform.independent` | [Lean file](../../lib/TopComb/OneAngle/Uniform.lean) | [Audit](../../lib/Audit/OneAngle.lean) |
| `TopComb.OneAngle.separated_card` | [Lean file](../../lib/TopComb/OneAngle/Means.lean) | [Audit](../../lib/Audit/OneAngle.lean) |

## Differences from the paper

The formal proof has another order of steps. As in the paper, it starts from a largest set with all
inner products equal to α and uses that sets with inner products at most −β have bounded size.

In place of the projection formulas of Lemmas 4 to 6 the means of two sets of vectors are compared.
In place of the circular intervals of Lemma 7 and the random choice of vertices there is an
induction on the size of the largest clique.

The abstract of the paper has α > 0. The formal statement is for every real α. For negative α the
vectors with equal inner products can be linearly dependent, as the vertices of a regular simplex
show. So one vector is removed before the linear independence is used.


## Not formalized

- Lemmas 4 to 7 as printed.
- The remark in Section 3 that the proof of the paper gives a constant of order 2 to the power
  O(1/β²).
- The examples of Section 3 that give a lower bound.

## Sources consulted

- arXiv:1508.00136v4 (full text)
