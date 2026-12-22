# The proof of Tchakaloff's Theorem

Christian Bayer, Josef Teichmann, *The proof of Tchakaloff's Theorem*, arXiv preprint (2005).

Source: arXiv:math/0502473 — https://arxiv.org/abs/math/0502473

Formalized in this collection; the authors of the paper were not involved.

Existence of positive cubature formulas of degree m for Borel measures with finite moments up to
order m, with nodes in any set of full measure. Theorem 2, and Corollary 2 for finite measures.

Formalization: Paper package 2503.19729 (ZeroMeanRoots) with the TopComb convexity library
(lib/TopComb/Convex/Expectation.lean).

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2 | `ZeroMeanRoots.bayer_teichmann_theorem_2` | proved | For a nonzero finite Borel measure on ℝᴺ concentrated in A, positive integer degree weights k_i and integrable monomials of weighted degree ≤ m, there are at most dim 𝔸_{deg≤m} nodes in A with positive weights integrating exactly every polynomial of weighted degree ≤ m. |
| Corollary 2 (finite measures) | `ZeroMeanRoots.integrable_cubature` | proved-weaker | For a finite measure and an integrable map to a finite-dimensional space, the mean is a positive combination of at most dim values on any set of full measure. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `ZeroMeanRoots.bayer_teichmann_theorem_2` | [Lean file](../../papers/2503.19729/ZeroMeanRoots/IntegrableCubature.lean) | [Audit](../../papers/2503.19729/Audit.lean) |
| `ZeroMeanRoots.integrable_cubature` | [Lean file](../../papers/2503.19729/ZeroMeanRoots/IntegrableCubature.lean) | [Audit](../../papers/2503.19729/Audit.lean) |

## Differences from the paper

The measure is assumed nonzero; for μ = 0 the printed conclusion (k ≥ 1 nodes with positive weights)
cannot hold, so the printed theorem assumes this implicitly. Lean also gives Σw = μ(ℝᴺ).

“Concentrated in A” is read as almost every point lying in A; A need not be measurable.

Lean also allows N = 0 and m = 0.

Corollary 2 is formalized only for finite measures, and allows the empty formula when the mean is 0.


## Not formalized

- Corollary 2 for infinite measures is not formalized.

## Sources consulted

- https://arxiv.org/abs/math/0502473 (TeX e-print: Definition 1, Theorems 1 and 2, Corollary 2; read
  on 2026-12-21)
