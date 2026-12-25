# On highly regular embeddings

Pavle V. M. Blagojević, Wolfgang Lück, Günter M. Ziegler, *On highly regular embeddings*,
Transactions of the American Mathematical Society 368(4), 2891–2912 (2016).

Source: arXiv:1305.7483 — https://arxiv.org/abs/1305.7483

Formalized in this collection; the authors of the paper were not involved.

Lower bounds for the dimension N of the target of k-regular maps, ℓ-skew embeddings and
k-regular-ℓ-skew embeddings ℝ^d → ℝ^N, from dual Stiefel–Whitney classes of vector bundles over
configuration spaces. Theorems 2.1, 3.1 and 4.1 for d a power of 2, the lower bounds of
arXiv:2004.12350 for the other dimensions, and Corollary 2.2.

Formalization: TopComb; AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.1, d a power of 2 | `TopComb.RegularMaps.not_isRegular_two_pow` | proved | The printed bound: no k-regular map ℝ^d → ℝ^N for N ≤ d(k − α(k)) + α(k) − 1. |
| Theorem 3.1, d a power of 2 | `TopComb.RegularMaps.not_isSkew_two_pow` | proved | The printed bound; for d a power of 2 it is N ≤ 2dℓ − (d − 1)α(ℓ) − 2. |
| Theorem 4.1, d a power of 2 | `TopComb.RegularMaps.not_isRegularSkew_two_pow` | proved | The printed bound, in which 2^γ(d) − d − 1 = d − 1. |
| Lower bound for regular maps, all d | `TopComb.RegularMaps.le_finrank_of_isRegular` | proved | Theorem 6.16 (1) of arXiv:2004.12350, for d = 2^t + e with e < 2^t. |
| Lower bound for skew maps, all d | `TopComb.RegularMaps.le_finrank_of_isSkew` | proved | Theorem 6.16 (2) of arXiv:2004.12350. |
| Lower bound for regular-skew maps, all d | `TopComb.RegularMaps.le_finrank_of_isRegularSkew` | proved | Theorem 6.16 (3) of arXiv:2004.12350. |
| Corollary 2.2, 3-regular maps | `Trapezoid.regularDimension_three` | proved | The least N with a 3-regular map ℝ^d → ℝ^N is d + 2, for d ≥ 1. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.RegularMaps.not_isRegular_two_pow` | [Lean file](../../lib/TopComb/RegularMaps/Corollaries.lean) | [Audit](../../lib/Audit/RegularMapsCorollaries.lean) |
| `TopComb.RegularMaps.not_isSkew_two_pow` | [Lean file](../../lib/TopComb/RegularMaps/Corollaries.lean) | [Audit](../../lib/Audit/RegularMapsCorollaries.lean) |
| `TopComb.RegularMaps.not_isRegularSkew_two_pow` | [Lean file](../../lib/TopComb/RegularMaps/Corollaries.lean) | [Audit](../../lib/Audit/RegularMapsCorollaries.lean) |
| `TopComb.RegularMaps.le_finrank_of_isRegular` | [Lean file](../../lib/TopComb/RegularMaps/LowerBounds.lean) | [Audit](../../lib/Audit/RegularMapsModTwo.lean) |
| `TopComb.RegularMaps.le_finrank_of_isSkew` | [Lean file](../../lib/TopComb/RegularMaps/LowerBounds.lean) | [Audit](../../lib/Audit/RegularMapsModTwo.lean) |
| `TopComb.RegularMaps.le_finrank_of_isRegularSkew` | [Lean file](../../lib/TopComb/RegularMaps/LowerBounds.lean) | [Audit](../../lib/Audit/RegularMapsModTwo.lean) |
| `Trapezoid.regularDimension_three` | [Lean file](../../papers/2109.05985/Trapezoid/RegularExamples.lean) | [Audit](../../papers/2109.05985/Audit.lean) |

## Differences from the paper

For d not a power of 2 the formal bounds are those of arXiv:2004.12350, Theorem 6.16, by Blagojević,
Cohen, Crabb, Lück and Ziegler, which revises the bounds printed in this paper. For k ≤ 3 the two
bounds for regular maps agree in every dimension.

The skew and regular-skew statements need only continuously differentiable maps with affinely
independent tangent spaces, not embeddings.

The dual classes are computed on iterated spaces (X × X × S^(d−1))/± over the configuration spaces,
not in the cohomology of the configuration spaces.


## Not formalized

- Corollary 2.3 on regular maps of the plane and Corollary 2.14 on equivariant maps from
  configuration spaces to Stiefel manifolds.
- The nonvanishing of the dual classes of the bundles over the configuration spaces (Theorems 2.13,
  3.7 and 4.8) is not stated for these bundles.

## Sources consulted

- https://arxiv.org/abs/1305.7483 (Theorems 2.1, 3.1 and 4.1, Definitions 3.2 and 4.2; read on
  2026-12-24)
- https://arxiv.org/abs/2004.12350 (Theorems 5.14, 5.18, 5.22 and 6.16)
