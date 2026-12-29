# A short proof of Ball's plank theorem

Arseniy Akopyan, Alexander Polyanskii, *A short proof of Ball's plank theorem*, preprint (2026).

Source: arXiv:2609.36163 — https://arxiv.org/abs/2609.36163

Formalized in this collection; the authors of the paper were not involved.

If a centrally symmetric convex body is covered by finitely many planks, then the sum of the
relative widths of the planks is at least 1. The paper gives a short proof of this theorem of K.
Ball. Ball's plank theorem and the core theorem of the proof.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem (Ball) | `TopComb.SymmetricPlanks.one_le_sum_relativeWidth_euclidean` | proved | If finitely many open planks cover a convex body K = -K in ℝ^d, then the sum of their relative widths is at least 1. |
| Theorem (Ball), closed planks | `TopComb.SymmetricPlanks.one_le_sum_relativeWidth` | proved | The same for closed planks given by linear forms on a finite-dimensional normed space, for bodies that are symmetric with respect to any point. |
| Theorem (Ball), open planks | `TopComb.SymmetricPlanks.one_lt_sum_relativeWidth` | proved | For open planks the sum of the relative widths is larger than 1. |
| The core theorem | `TopComb.SymmetricPlanks.exists_norm_le_sqrt_card_forall_one_le` | proved | For an orthonormal basis x_1, ..., x_n of ℝ^n, linear functionals with ℓ_i(x_i) = 1 and real numbers c_i there is a point z with ‖z‖ ≤ √n and \|ℓ_i(z) - c_i\| ≥ 1 for all i. |
| The core theorem with weights | `TopComb.SymmetricPlanks.exists_norm_sq_le_forall_le_abs_sub` | proved | For positive numbers s_i there is a point z with ‖z‖² ≤ Σ s_i² and \|ℓ_i(z) - c_i\| ≥ s_i for all i. |
| Identity (1) | `TopComb.SymmetricPlanks.exists_orthonormal_forall_mul_eq` | proved | An extremal orthonormal family exists, and it satisfies the identity that follows from rotations of two of its members. |
| Choice of signs | `TopComb.SymmetricPlanks.exists_signs` | proved | Signs that maximize the quadratic function of the proof satisfy the required inequalities. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.SymmetricPlanks.one_le_sum_relativeWidth_euclidean` | [Lean file](../../lib/TopComb/Convex/SymmetricPlankTheorem.lean) | [Audit](../../lib/Audit/SymmetricPlankTheorem.lean) |
| `TopComb.SymmetricPlanks.one_le_sum_relativeWidth` | [Lean file](../../lib/TopComb/Convex/SymmetricPlankTheorem.lean) | [Audit](../../lib/Audit/SymmetricPlankTheorem.lean) |
| `TopComb.SymmetricPlanks.one_lt_sum_relativeWidth` | [Lean file](../../lib/TopComb/Convex/SymmetricPlankTheorem.lean) | [Audit](../../lib/Audit/SymmetricPlankTheorem.lean) |
| `TopComb.SymmetricPlanks.exists_norm_le_sqrt_card_forall_one_le` | [Lean file](../../lib/TopComb/Convex/OrthonormalPlanks.lean) | [Audit](../../lib/Audit/SymmetricPlankTheorem.lean) |
| `TopComb.SymmetricPlanks.exists_norm_sq_le_forall_le_abs_sub` | [Lean file](../../lib/TopComb/Convex/OrthonormalPlanks.lean) | [Audit](../../lib/Audit/SymmetricPlankTheorem.lean) |
| `TopComb.SymmetricPlanks.exists_orthonormal_forall_mul_eq` | [Lean file](../../lib/TopComb/Convex/OrthonormalPlanks.lean) | [Audit](../../lib/Audit/SymmetricPlankTheorem.lean) |
| `TopComb.SymmetricPlanks.exists_signs` | [Lean file](../../lib/TopComb/Convex/OrthonormalPlanks.lean) | [Audit](../../lib/Audit/SymmetricPlankTheorem.lean) |

## Differences from the paper

The formal proof uses a version of the core theorem with weights. It replaces the reduction to
planks of equal width.

The theorem is also proved for closed planks, and with a strict inequality for open planks.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- arXiv:2609.36163 (full text)
