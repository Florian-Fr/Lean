# The Classification of 1-Manifolds: A Take-Home Exam

D. Gale, *The Classification of 1-Manifolds: A Take-Home Exam*, The American Mathematical Monthly
94(2), 170–175 (1987).

Source: doi:10.1080/00029890.1987.12000613 — https://doi.org/10.1080/00029890.1987.12000613

Formalized in this collection; the authors of the paper were not involved.

Classifies connected topological one-manifolds, including those with boundary. Classification
theorem, with compact and noncompact versions and explicit boundary correspondence.

Formalization: TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Classification Theorem (p. 173) | `TopComb.classification_oneManifold` | proved | Gale assumes Hausdorff, second countable spaces locally homeomorphic to an open or half-open interval. The formalization uses the one-dimensional topological manifold-with-boundary predicate and gives the same four types, tracking endpoints. |
| Classification Theorem (compact case) | `TopComb.classification_oneManifold_of_compactSpace` | proved | The compact cases are interval and circle. |
| Classification Theorem (noncompact case) | `TopComb.classification_oneManifold_of_noncompactSpace` | proved | The noncompact cases are half-line and line. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.classification_oneManifold` | [Lean file](../../lib/TopComb/Manifold/OneManifold.lean) | [Audit](../../lib/Audit/OneManifold.lean) |
| `TopComb.classification_oneManifold_of_compactSpace` | [Lean file](../../lib/TopComb/Manifold/OneManifold.lean) | [Audit](../../lib/Audit/OneManifold.lean) |
| `TopComb.classification_oneManifold_of_noncompactSpace` | [Lean file](../../lib/TopComb/Manifold/OneManifold.lean) | [Audit](../../lib/Audit/OneManifold.lean) |

## Differences from the paper

The noncompact models are ℝ and [0,∞), homeomorphic respectively to the open and half-open bounded
intervals printed in the paper.


## Not formalized

- The proof exercises, the non-Hausdorff example and long-line appendix are not separately mapped.

## Sources consulted

- https://www.tandfonline.com/doi/abs/10.1080/00029890.1987.12000613
- https://pnp.mathematik.uni-stuttgart.de/igt/eiserm/lehre/2014/Topologie/Gale%20-%201-manifolds.pdf
  (printed p.173)
