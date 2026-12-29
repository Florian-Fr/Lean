# Tight upper bound on d_GH(S¹,S^{2k+1}): GPT's short proof

Henry Adams, *Tight upper bound on d_GH(S¹,S^{2k+1}): GPT's short proof*, preprint (2026).

Source: arXiv:2608.21587 — https://arxiv.org/abs/2608.21587

Formalized in this collection; the authors of the paper were not involved.

The circle and the sphere of dimension 2k + 1 with their geodesic metrics have Gromov–Hausdorff
distance at most πk/(2k + 1). This is the odd-dimensional case of an upper bound of Harrison and
Jeffs. The paper presents a short proof with the symmetric moment curve, which it describes as found
by an AI system. Theorem 1, the upper bound for the Gromov–Hausdorff distance, and Lemmas 1 and 2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.CircleOddSpheres.abs_dist_sub_dist_le` | proved | If g(t) is a point of the symmetric moment curve closest to x and g(t′) is one closest to x′, then the distances of x, x′ and of t, t′ differ by at most 2πk/(2k + 1). |
| Section 1, the upper bound | `TopComb.CircleOddSpheres.two_mul_ghDist_le` | proved | For k ≥ 1 twice the Gromov–Hausdorff distance between the circle and the sphere of dimension 2k + 1 is at most 2πk/(2k + 1). |
| Lemma 1, the derivative | `TopComb.Circle.abs_trigPolyDeriv_le` | proved | A real trigonometric polynomial T of degree at most m with \|T\| ≤ 1 satisfies \|T′\| ≤ m √(1 − T²). |
| Lemma 1, the values near a maximum | `TopComb.Circle.cos_le_trigPoly` | proved | If moreover T(s) = 1, then T(u) ≥ cos(m\|u − s\|) for \|u − s\| ≤ π/m. |
| Lemma 2 | `TopComb.CircleOddSpheres.sqrt_mul_sin_le_sin_mul` | proved | For m ≥ 3 and 0 ≤ z ≤ π/(2m) one has √(m + 1) sin z ≤ sin(mz). |
| Section 1, the curve g | `TopComb.CircleOddSpheres.momentCurve_circlePoint` | proved | The coordinates of the symmetric moment curve. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.CircleOddSpheres.abs_dist_sub_dist_le` | [Lean file](../../lib/TopComb/GromovHausdorff/CircleOddSpheres.lean) | [Audit](../../lib/Audit/CircleOddSphereDistance.lean) |
| `TopComb.CircleOddSpheres.two_mul_ghDist_le` | [Lean file](../../lib/TopComb/GromovHausdorff/CircleOddSpheres.lean) | [Audit](../../lib/Audit/CircleOddSphereDistance.lean) |
| `TopComb.Circle.abs_trigPolyDeriv_le` | [Lean file](../../lib/TopComb/Circle/SzegoInequality.lean) | [Audit](../../lib/Audit/CircleOddSphereDistance.lean) |
| `TopComb.Circle.cos_le_trigPoly` | [Lean file](../../lib/TopComb/Circle/SzegoInequality.lean) | [Audit](../../lib/Audit/CircleOddSphereDistance.lean) |
| `TopComb.CircleOddSpheres.sqrt_mul_sin_le_sin_mul` | [Lean file](../../lib/TopComb/GromovHausdorff/CircleOddSpheres.lean) | [Audit](../../lib/Audit/CircleOddSphereDistance.lean) |
| `TopComb.CircleOddSpheres.momentCurve_circlePoint` | [Lean file](../../lib/TopComb/GromovHausdorff/CircleOddSpheres.lean) | [Audit](../../lib/Audit/CircleOddSphereDistance.lean) |

## Differences from the paper

Lemma 1 is cited in the paper for the derivative; it is proved here by counting zeros.

Lemma 2 is proved for all integers m ≥ 3, not only for the odd ones.

The lower bound for the maximum of a trigonometric polynomial uses a mean over equally spaced points
in place of an integral.

The equality 2 d_GH(S¹, S^{2k+1}) = 2πk/(2k + 1), which the paper derives with the lower bound of
arXiv:2301.00246, is GHSpheres.two_mul_ghDist_circle_odd_sphere in the folder papers/2301.00246.


## Not formalized

- The upper bound of Harrison and Jeffs for spheres of even dimension, which the introduction
  quotes.

## Sources consulted

- arXiv:2608.21587v2 (full text)
