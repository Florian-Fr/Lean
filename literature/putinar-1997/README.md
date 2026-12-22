# A note on Tchakaloff’s theorem

M. Putinar, *A note on Tchakaloff’s theorem*, Proceedings of the American Mathematical Society
125(8), 2409–2414 (1997).

Source: doi:10.1090/S0002-9939-97-03862-8 — https://www.researchgate.net/publication/237143626_A_note_on_Tchakaloff%27s_Theorem

Formalized in this collection; the authors of the paper were not involved.

Finite absolute moments through degree 2d give a positive cubature formula on the support, exact
through degree 2d − 1. Theorems 1 and 2.

Formalization: ZeroMeanRoots, paper package 2503.19729.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, pp. 2409–2410 | `ZeroMeanRoots.polynomial_cubature_on_support` | proved | With compact support and a finite positive measure the degree-d formula uses at most dim P_d nodes on the support. Lean permits degree zero and the empty formula for zero mass. |
| Theorem 2, p. 2410 | `ZeroMeanRoots.putinar_theorem_2` | proved | For d ≥ 1 and a nonzero positive measure on ℝⁿ, integrability through degree 2d gives at most binom(n + 2d, 2d) nodes in the closed support, positive weights and exactness through degree 2d − 1. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `ZeroMeanRoots.polynomial_cubature_on_support` | [Lean file](../../papers/2503.19729/ZeroMeanRoots/PositiveCubature.lean) | [Audit](../../papers/2503.19729/Audit.lean) |
| `ZeroMeanRoots.putinar_theorem_2` | [Lean file](../../papers/2503.19729/ZeroMeanRoots/SupportCubature.lean) | [Audit](../../papers/2503.19729/Audit.lean) |

## Differences from the paper

Lean bounds the number of nodes by binom(n + 2d, 2d), the dimension of the polynomials of total
degree at most 2d, with exactness through degree 2d − 1. Lean assumes a nonzero measure and d ≥ 1,
asserts that the formula is nonempty, and spells out the total weight by evaluating the constant
polynomial.

Theorem 1 is the compact-support result restated by Putinar. This comparison does not establish the
exact wording of Tchakaloff’s 1957 paper.


## Not formalized

- Further remarks following Theorem 2.

## Sources consulted

- https://www.researchgate.net/publication/237143626_A_note_on_Tchakaloff%27s_Theorem (journal text,
  notation and Theorems 1–2, pp. 2409–2410)
