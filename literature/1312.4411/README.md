# A point in a nd-polytope is the barycenter of n points in its d-faces

M. G. Dobbins, *A point in a nd-polytope is the barycenter of n points in its d-faces*, Inventiones
Mathematicae 199, 287–292 (2015).

Source: arXiv:1312.4411 — https://arxiv.org/abs/1312.4411

Formalized in this collection; the authors of the paper were not involved.

Every point of an nd-dimensional polytope is the equal-weight barycenter of n points of its
d-skeleton. Both formulations of Theorem 1.

Formalization: TopComb; AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 (barycenter) | `TopComb.Polytope.exists_barycenter_mem_skeleton` | proved | For n≥1 and affine dimension at most nk, each point is the average of n points in the k-skeleton. |
| Theorem 1 (Minkowski sum) | `TopComb.Polytope.smul_eq_nsmul_skeleton` | proved | The n-fold Minkowski sum of the k-skeleton equals the n-times dilation of the polytope for dim P≤nk and n≥1. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Polytope.exists_barycenter_mem_skeleton` | [Lean file](../../lib/TopComb/Barycenter/Dobbins.lean) | [Audit](../../lib/Audit/Polytope.lean) |
| `TopComb.Polytope.smul_eq_nsmul_skeleton` | [Lean file](../../lib/TopComb/Barycenter/Dobbins.lean) | [Audit](../../lib/Audit/Polytope.lean) |

## Differences from the paper

Affine dimension may be smaller than nk, and k=0 is allowed; the original fixes dim P=nd.

The polytope is the convex hull of a finite set in a finite-dimensional real normed space; the
barycenter form gives x : Fin n → E with every xᵢ in the k-skeleton (the union of the nonempty faces
of dimension at most k) and n⁻¹ • ∑ xᵢ = p. As in the paper's footnote, the points need not be
distinct.

The Lean proof follows the constraint method of Blagojević, Frick and Ziegler (arXiv:1411.4417,
Theorem 2; arXiv:1510.07984, Theorem 2.1), not Dobbins' proof.


## Not formalized

- The questions and remarks of the introduction and of the final section (skeleta of different
  dimensions, weighted barycenters, the relation to Munkholm's theorem) are not formalized.

## Sources consulted

- https://arxiv.org/pdf/1312.4411 (Theorem 1, p. 1)
- https://doi.org/10.1007/s00222-014-0523-2
- https://www2.math.binghamton.edu/lib/exe/fetch.php/people/dobbins/a_point_in_a_nd-polytope_is_the_barycenter_of_n_points_in_its_d-faces.pdf
