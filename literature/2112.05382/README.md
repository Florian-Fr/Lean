# Covering by planks and avoiding zeros of polynomials

Alexey Glazyrin, Roman Karasev, Alexandr Polyanskii, *Covering by planks and avoiding zeros of
polynomials*, Int. Math. Res. Not. IMRN 2023, no. 13, 11684–11700.

Source: arXiv:2112.05382 — https://arxiv.org/abs/2112.05382

Formalized in this collection; the authors of the paper were not involved.

A real polynomial of degree n that is not zero on the unit sphere has a maximum of its absolute
value at an angle of at least π/(2n) from all its zeros on the sphere. Similar theorems hold for
complex homogeneous polynomials and for the unit ball. Spherical segments that cover the sphere have
total width at least π. All theorems and corollaries of the paper.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.PolynomialPlanks.pi_div_le_angle_of_forall_abs_eval_le` | proved | P is a real polynomial of degree at most n, n ≥ 1, and \|P\| has its maximum on the sphere at p, with P(p) ≠ 0. Every zero of P on the sphere has angle at least π/(2n) with p. |
| Theorem 1.2 | `TopComb.PolynomialPlanks.arcsin_one_div_sqrt_le_angle_of_forall_norm_eval_le` | proved | P is a homogeneous complex polynomial of degree n. The angle between a maximum of \|P\| on the unit sphere and every zero is at least arcsin(1/√n). |
| Theorem 1.3 | `TopComb.PolynomialPlanks.exists_equally_spaced_zeros_maxima` | proved | If a zero has angle π/(2n) with the maximum p, then a great circle through both has exactly 2n zeros and 2n maxima of \|P\|. They alternate at distance π/(2n). |
| Theorem 1.4 | `TopComb.PolynomialPlanks.one_div_le_dist_or_one_div_le_dist_of_forall_abs_eval_mul_eval_le` | proved | If (p, q) maximizes \|P(x) P(y)\| on the unit sphere of pairs, then p or q has distance at least 1/(8n) from all zeros of P. |
| Theorem 1.5 | `TopComb.PolynomialPlanks.exists_even_analytic_multiplier` | proved | There are even analytic functions G_n, independent of P and of the dimension, such that some maximum of \|P(x) G_n(\|x\|)\| on the unit ball has distance at least 1/n from all zeros of P. |
| Corollary 1.7 | `TopComb.PolynomialPlanks.exists_forall_one_div_le_dist` | proved | For every nonzero real polynomial of degree at most n some point of the unit ball has distance at least 1/n from all zeros. |
| Theorem 1.10 | `TopComb.PolynomialPlanks.arcsin_le_angle_of_forall_prod_le` | proved | The P_k are nonzero homogeneous complex polynomials with Σ δ_k² deg P_k ≤ 1. A maximum of ∏ \|P_k\|^(δ_k²) on the unit sphere has angle at least arcsin δ_k with every zero of P_k. |
| Corollary 1.15 | `TopComb.PolynomialPlanks.pi_le_sum_width_of_sphere_subset` | proved | Finitely many spherical segments that cover the unit sphere of dimension d - 1 ≥ 1 have total width at least π. The case of zones is the theorem of Jiang and Polyanskii on the conjecture of L. Fejes Tóth. |
| Bang’s theorem for the ball | `TopComb.PolynomialPlanks.two_mul_le_sum_width_of_closedBall_subset` | proved | Planks that cover a ball of radius R have total width at least 2R. The paper derives this from Corollary 1.7. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PolynomialPlanks.pi_div_le_angle_of_forall_abs_eval_le` | [Lean file](../../lib/TopComb/PolynomialPlanks/Sphere.lean) | [Audit](../../lib/Audit/PolynomialPlanksSphere.lean) |
| `TopComb.PolynomialPlanks.arcsin_one_div_sqrt_le_angle_of_forall_norm_eval_le` | [Lean file](../../lib/TopComb/PolynomialPlanks/ComplexSphere.lean) | [Audit](../../lib/Audit/PolynomialPlanksComplex.lean) |
| `TopComb.PolynomialPlanks.exists_equally_spaced_zeros_maxima` | [Lean file](../../lib/TopComb/PolynomialPlanks/SphereEquality.lean) | [Audit](../../lib/Audit/PolynomialPlanksSphere.lean) |
| `TopComb.PolynomialPlanks.one_div_le_dist_or_one_div_le_dist_of_forall_abs_eval_mul_eval_le` | [Lean file](../../lib/TopComb/PolynomialPlanks/WeakBall.lean) | [Audit](../../lib/Audit/PolynomialPlanksSegments.lean) |
| `TopComb.PolynomialPlanks.exists_even_analytic_multiplier` | [Lean file](../../lib/TopComb/PolynomialPlanks/Ball.lean) | [Audit](../../lib/Audit/PolynomialPlanksBall.lean) |
| `TopComb.PolynomialPlanks.exists_forall_one_div_le_dist` | [Lean file](../../lib/TopComb/PolynomialPlanks/Ball.lean) | [Audit](../../lib/Audit/PolynomialPlanksBall.lean) |
| `TopComb.PolynomialPlanks.arcsin_le_angle_of_forall_prod_le` | [Lean file](../../lib/TopComb/PolynomialPlanks/ComplexSphere.lean) | [Audit](../../lib/Audit/PolynomialPlanksComplex.lean) |
| `TopComb.PolynomialPlanks.pi_le_sum_width_of_sphere_subset` | [Lean file](../../lib/TopComb/PolynomialPlanks/Segments.lean) | [Audit](../../lib/Audit/PolynomialPlanksSegments.lean) |
| `TopComb.PolynomialPlanks.two_mul_le_sum_width_of_closedBall_subset` | [Lean file](../../lib/TopComb/PolynomialPlanks/Bang.lean) | [Audit](../../lib/Audit/PolynomialPlanksBall.lean) |

## Differences from the paper

The degree of a polynomial is at most n, with n ≥ 1.

In Theorem 1.10 the numbers δ_k need not be positive. The proof uses the maximum principle on discs
whose radii tend to one, without a derivative at the maximum.

The proof of Theorem 1.5 uses circles of slightly smaller spacing than π/n, so that the equality
case of Theorem 1.1 is not needed.

Constants: C = 1/8 in Theorem 1.4.


## Not formalized

- Conjectures 1.8 and 1.17 and the remarks with examples.

## Sources consulted

- arXiv:2112.05382 (full text)
