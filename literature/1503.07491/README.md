# Proof of a conjecture of Bárány, Katchalski and Pach

Márton Naszódi, *Proof of a conjecture of Bárány, Katchalski and Pach*, Discrete & Computational
Geometry 55 (2016), 243–248.

Source: arXiv:1503.07491 — https://arxiv.org/abs/1503.07491

Formalized in this collection; the authors of the paper were not involved.

If the intersection of a family of convex sets in d-dimensional space has volume one, then some
subfamily of at most 2d members has an intersection of volume at most v(d). Bárány, Katchalski and
Pach proved this and conjectured a bound of the form d^(cd) for v(d). The paper proves the bound C
e^d d^(2d). Theorem 1.1, the remark that the number 2d is optimal, and Lemmas 1.3 and 1.4.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.exists_subfamily_volume_sInter_le` | proved | There is a constant C such that every family of convex sets in ℝ^d whose intersection has positive volume has at most 2d members with an intersection of volume at most C e^d d^(2d) times that of the whole intersection. |
| Theorem 1.1, explicit form | `TopComb.exists_card_le_volume_biInter_le` | proved | For indexed families in an n-dimensional Euclidean space the factor 2 e^(n+1) n^(3n/2) suffices. |
| Section 1, optimality of 2d | `TopComb.volume_iInter_cubeHalfSpace_eq_top` | proved | The cube is the intersection of 2d half-spaces, and fewer than 2d of them have an intersection of infinite volume. |
| Section 1, the cube | `TopComb.volume_iInter_cubeHalfSpace_pos_and_lt_top` | proved | The intersection of the 2d half-spaces has positive and finite volume. |
| Lemma 1.3, uniqueness | `TopComb.existsUnique_isMaxInscribedEllipsoid` | proved | A convex body contains exactly one ellipsoid of largest volume. |
| Lemma 1.3, contact points | `TopComb.isMaxInscribedEllipsoid_closedBall_iff` | proved | The unit ball is this ellipsoid if and only if it lies in the body and there are contact points with weights that form a decomposition of the identity. |
| Lemma 1.4 | `TopComb.IsContactDecomposition.exists_orthonormalBasis_mem_span` | proved | The lemma of Dvoretzky and Rogers: among the vectors of a decomposition of the identity there are d that are close to an orthonormal basis in a triangular way. |
| Claim 3.1 | `TopComb.IsContactDecomposition.exists_trace_div_le_inner` | proved | For every linear map T some vector w of the decomposition satisfies ⟨w, Tw⟩ ≥ tr(T)/d. |
| Section 2, the choice of 2d contact points | `TopComb.IsContactDecomposition.exists_card_le_volume_polar_le` | proved | At most 2d of the contact points have a polar set of volume at most e^(d+1) d^(3d/2) times that of the unit ball. |
| Section 2, the case of infinite volume | `TopComb.isBounded_of_volume_ne_top` | proved | A convex set with interior points and finite volume is bounded. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exists_subfamily_volume_sInter_le` | [Lean file](../../lib/TopComb/Convex/VolumeHelly.lean) | [Audit](../../lib/Audit/VolumeHelly.lean) |
| `TopComb.exists_card_le_volume_biInter_le` | [Lean file](../../lib/TopComb/Convex/VolumeHelly.lean) | [Audit](../../lib/Audit/VolumeHelly.lean) |
| `TopComb.volume_iInter_cubeHalfSpace_eq_top` | [Lean file](../../lib/TopComb/Convex/VolumeHelly.lean) | [Audit](../../lib/Audit/VolumeHelly.lean) |
| `TopComb.volume_iInter_cubeHalfSpace_pos_and_lt_top` | [Lean file](../../lib/TopComb/Convex/VolumeHelly.lean) | [Audit](../../lib/Audit/VolumeHelly.lean) |
| `TopComb.existsUnique_isMaxInscribedEllipsoid` | [Lean file](../../lib/TopComb/Convex/InscribedEllipsoids.lean) | [Audit](../../lib/Audit/VolumeHelly.lean) |
| `TopComb.isMaxInscribedEllipsoid_closedBall_iff` | [Lean file](../../lib/TopComb/Convex/InscribedEllipsoids.lean) | [Audit](../../lib/Audit/VolumeHelly.lean) |
| `TopComb.IsContactDecomposition.exists_orthonormalBasis_mem_span` | [Lean file](../../lib/TopComb/Convex/ContactPointSelection.lean) | [Audit](../../lib/Audit/VolumeHelly.lean) |
| `TopComb.IsContactDecomposition.exists_trace_div_le_inner` | [Lean file](../../lib/TopComb/Convex/ContactPointSelection.lean) | [Audit](../../lib/Audit/VolumeHelly.lean) |
| `TopComb.IsContactDecomposition.exists_card_le_volume_polar_le` | [Lean file](../../lib/TopComb/Convex/ContactPointSelection.lean) | [Audit](../../lib/Audit/VolumeHelly.lean) |
| `TopComb.isBounded_of_volume_ne_top` | [Lean file](../../lib/TopComb/Convex/VolumeHelly.lean) | [Audit](../../lib/Audit/VolumeHelly.lean) |

## Differences from the paper

The constant is explicit, C = 2e. The formal proof gives the factor d^(3d/2) in place of d^(2d); the
theorem with d^(2d) is deduced from it.

The polar of the chosen points is compared with a simplex. The paper compares it with the polar of
an ellipsoid.

The reduction from infinite to finite families is proved, with a factor 2 in the constant.

The paper chooses the further points with Carathéodory's theorem on the boundary of the convex hull;
the formal proof uses a version for cones with a bound for the sum of the coefficients.


## Not formalized

- The remark on a random choice of the contact points.
- The formula for the ratio of the volumes of a simplex and its largest ellipsoid, which is not
  needed here.

## Sources consulted

- arXiv:1503.07491 (full text)
