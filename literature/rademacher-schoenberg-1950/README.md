# Helly’s theorems on convex domains and Tchebycheff’s approximation problem

H. Rademacher, I. J. Schoenberg, *Helly’s theorems on convex domains and Tchebycheff’s approximation
problem*, Canadian Journal of Mathematics 2, 245–256 (1950).

Source: doi:10.4153/CJM-1950-022-8 — https://www.cambridge.org/core/services/aop-cambridge-core/content/view/316606B92BF54884E585274C26BBCD14/S0008414X00025803a.pdf/div-class-title-helly-s-theorems-on-convex-domains-and-tchebycheff-s-approximation-problem-div.pdf

Formalized in this collection; the authors of the paper were not involved.

Helly’s theorem relates best uniform approximation of a bounded function to approximation on finite
subsets. The bounded-intersection theorem, the vertical-segment application and Theorem 4.

Formalization: TopComb, convexity and minimax approximation library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2 (Helly), p. 245 | `TopComb.helly_of_bounded_finset` | proved | Closed convex sets in dimension d have a common point if every subfamily of at most d + 1 meets and some finite intersection is bounded. |
| Dresher–Harris application of Theorem 1, pp. 245–246 | `TopComb.polynomial_vertical_intervals` | proved | A degree-at-most-m graph meeting every local choice of at most m + 2 vertical segments can be chosen to meet the whole finite family. |
| Equation (17), p. 252 | `TopComb.Minimax.localError_isLeast` | proved | The least error on n + 1 ordered nodes is the absolute determinant quotient with first columns given by the values and by alternating signs. |
| Proof of Theorem 4, pp. 253–254 | `TopComb.Minimax.exists_approximation_iff` | proved | On any infinite real set the error bound is feasible exactly when it bounds every local optimum. |
| Theorem 4, p. 253, (18)–(20) | `TopComb.Minimax.rademacher_schoenberg_theorem_4` | proved | For bounded f on [a,b] with a < b, a best polynomial of degree < n exists. Its error is the supremum of the determinant errors on increasing (n + 1)-tuples. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.helly_of_bounded_finset` | [Lean file](../../lib/TopComb/Convex/HellyBounded.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.polynomial_vertical_intervals` | [Lean file](../../lib/TopComb/Convex/HellyBounded.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.Minimax.localError_isLeast` | [Lean file](../../lib/TopComb/Convex/MinimaxDeterminant.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.Minimax.exists_approximation_iff` | [Lean file](../../lib/TopComb/Convex/UniformApproximation.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.Minimax.rademacher_schoenberg_theorem_4` | [Lean file](../../lib/TopComb/Convex/UniformApproximation.lean) | [Audit](../../lib/Audit/Literature.lean) |

## Differences from the paper

Theorem 1 is the finite Helly theorem. Theorem 2 permits a bounded nonempty finite intersection even
if all individual sets are unbounded. In Lean nonemptiness of that intersection follows from finite
Helly. On an infinite family, smaller tests can be padded to d + 1.

The article credits Dresher and Harris on p. 245 and gives the polynomial extension and its proof on
pp. 245–246. Lean allows coincident abscissae. The statement quantifies the polynomial separately
for each local test.

Theorem 4 assumes boundedness alone and n ≥ 1. Equation (18) is the objective, (19) the supremum
identity and (20) the local quotient from (17). Lean also permits n = 0, when only the zero
polynomial is admissible.


## Not formalized

- Theorem 3 on proximity points, uniqueness and alternation beyond the recorded conclusions, and
  other applications.

## Sources consulted

- https://www.cambridge.org/core/services/aop-cambridge-core/content/view/316606B92BF54884E585274C26BBCD14/S0008414X00025803a.pdf/div-class-title-helly-s-theorems-on-convex-domains-and-tchebycheff-s-approximation-problem-div.pdf
  (pp. 245–246, 252–254, Theorems 1–2, Theorem 4 and formulas (17)–(20))
