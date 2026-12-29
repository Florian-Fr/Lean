# A Borsuk-Ulam theorem for adaptive continuous measurements

Mario Ullrich, *A Borsuk-Ulam theorem for adaptive continuous measurements*, preprint (2026).

Source: arXiv:2610.33781 — https://arxiv.org/abs/2610.33781

Formalized in this collection; the authors of the paper were not involved.

In an adaptive scheme of n continuous measurements each real-valued functional may depend in an
arbitrary way on the values found before. If 2^n ≤ m, every such scheme takes the same values at two
antipodal points of a sphere in an m-dimensional normed space. Hence at least ⌈log₂(m + 1)⌉
measurements are needed to learn the vectors of a ball with an accuracy better than its radius. The
bound extends to Bernstein numbers of bounded linear operators. Theorems 1 and 7, Lemma 3,
Proposition 4 and the lower bound in Corollary 2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.AdaptiveMeasurements.exists_antipodal_eq_norm_sphere` | proved | Let N be an adaptive scheme of n continuous measurements on a set that contains the sphere of radius R > 0 of a finite-dimensional real normed space. If 2^n is at most the dimension, then N(x) = N(−x) for a point x of the sphere. |
| Corollary 2, lower bound | `TopComb.AdaptiveMeasurements.clog_dimension_le_of_error_lt` | proved | If a scheme of n measurements on a set that contains the sphere of radius R, together with an arbitrary reconstruction map, has all deviations at most ε < R, then n ≥ ⌈log₂(m + 1)⌉, where m is the dimension. |
| Section 1, worst-case deviation | `TopComb.AdaptiveMeasurements.exists_error_ge_radius` | proved | If 2^n is at most the dimension, every algorithm with n adaptive measurements deviates by at least R at some point of a set that contains the sphere of radius R. |
| Lemma 3 | `TopComb.Z2.closedSplitCoverLE_iff_oddCoordinates` | proved | A normal space with a continuous involution has a cover by k closed split sets if and only if it has k continuous odd functions without a common zero. |
| Proposition 4 | `TopComb.AdaptiveMeasurements.genusLE_of_distinguishes` | proved | If n adaptive measurements distinguish the two points of every orbit of a continuous involution on a compact Hausdorff space, then the genus of the space is at most 2^n − 1. |
| Proposition 4, definition of the genus | `TopComb.Z2.closedSplitCoverLE_iff_genusLE` | proved | The genus defined by closed split sets, as in the paper, agrees with the genus defined by open sets that is used in the library. |
| Proof of Proposition 4 | `TopComb.Z2.genusLE_of_real_fibers` | proved | If every fiber of a continuous even function on a compact Hausdorff space has genus at most k, then the space has genus at most 2k. |
| Theorem 7 | `TopComb.AdaptiveMeasurements.bernsteinNumber_le_minimalError` | proved | For a continuous linear operator S between real normed spaces and a bounded set F, the minimal worst-case deviation with n adaptive continuous measurements is at least the Bernstein number of order 2^n − 1. |
| Theorem 7, single algorithms | `TopComb.AdaptiveMeasurements.bernsteinNumber_le_worstError` | proved | The same lower bound holds for the worst-case deviation of every single algorithm. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.AdaptiveMeasurements.exists_antipodal_eq_norm_sphere` | [Lean file](../../lib/TopComb/AdaptiveMeasurements/Sphere.lean) | [Audit](../../lib/Audit/AdaptiveMeasurements.lean) |
| `TopComb.AdaptiveMeasurements.clog_dimension_le_of_error_lt` | [Lean file](../../lib/TopComb/AdaptiveMeasurements/Error.lean) | [Audit](../../lib/Audit/AdaptiveMeasurements.lean) |
| `TopComb.AdaptiveMeasurements.exists_error_ge_radius` | [Lean file](../../lib/TopComb/AdaptiveMeasurements/Error.lean) | [Audit](../../lib/Audit/AdaptiveMeasurements.lean) |
| `TopComb.Z2.closedSplitCoverLE_iff_oddCoordinates` | [Lean file](../../lib/TopComb/Index/ClosedSplitGenus.lean) | [Audit](../../lib/Audit/AdaptiveMeasurements.lean) |
| `TopComb.AdaptiveMeasurements.genusLE_of_distinguishes` | [Lean file](../../lib/TopComb/AdaptiveMeasurements/Genus.lean) | [Audit](../../lib/Audit/AdaptiveMeasurements.lean) |
| `TopComb.Z2.closedSplitCoverLE_iff_genusLE` | [Lean file](../../lib/TopComb/Index/ClosedSplitGenus.lean) | [Audit](../../lib/Audit/AdaptiveMeasurements.lean) |
| `TopComb.Z2.genusLE_of_real_fibers` | [Lean file](../../lib/TopComb/Index/RealFiberGenus.lean) | [Audit](../../lib/Audit/AdaptiveMeasurements.lean) |
| `TopComb.AdaptiveMeasurements.bernsteinNumber_le_minimalError` | [Lean file](../../lib/TopComb/AdaptiveMeasurements/Bernstein.lean) | [Audit](../../lib/Audit/AdaptiveMeasurements.lean) |
| `TopComb.AdaptiveMeasurements.bernsteinNumber_le_worstError` | [Lean file](../../lib/TopComb/AdaptiveMeasurements/Bernstein.lean) | [Audit](../../lib/Audit/AdaptiveMeasurements.lean) |

## Differences from the paper

Theorem 1 is formalized for an arbitrary finite-dimensional real normed space in place of a norm on
ℝ^m. A scheme without measurements is included.

Lemma 3 is formalized for normal spaces and Proposition 4 for compact Hausdorff spaces with a
continuous involution. This includes the compact symmetric sets of the paper. Free orbits are not
required separately, because a scheme cannot distinguish a fixed point from itself.

The proof of Proposition 4 follows the paper: induction on the number of measurements, the zero set
of the odd part of the first measurement, and slabs of two parities. Odd extensions by the theorem
of Tietze replace the metric neighborhoods of the paper.

Theorem 7 is formalized for normed spaces that need not be complete. Deviations and Bernstein
numbers have values in [0, ∞].

The lower bound of Corollary 2 is stated for each algorithm. The minimal number of measurements is
not defined separately.


## Not formalized

- The upper bound in Corollary 2, which is cited in the paper from the work of Krieg, Novak and
  Ullrich.
- Corollary 8 on Hilbert spaces, which combines Theorem 7 with cited results on widths and the cited
  upper bound.
- Remarks 5, 6 and 9.

## Sources consulted

- arXiv:2610.33781v1 (full text)
