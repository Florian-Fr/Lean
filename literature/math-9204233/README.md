# A quasi-polynomial bound for the diameter of graphs of polyhedra

Gil Kalai, Daniel J. Kleitman, *A quasi-polynomial bound for the diameter of graphs of polyhedra*,
Bull. Amer. Math. Soc. (N.S.) 26 (1992), 315–316.

Source: arXiv:math/9204233 — https://arxiv.org/abs/math/9204233

Formalized in this collection; the authors of the paper were not involved.

The graph of a polyhedron of dimension d with n facets, bounded or not, has diameter at most n^(log₂
d + 2). Theorem 1, the only theorem of the paper.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.Polytopes.diam_graph_le_rpow_logb_add_two` | proved | The graph of a polyhedron of dimension d with n facets is connected and its diameter is at most n^(log₂ d + 2). |
| Theorem 1 for Δ(d, n) | `TopComb.Polytopes.maxDiamPolyhedron_le_rpow_logb_add_two` | proved | The largest diameter of the graph of a polyhedron of dimension d with at most n facets that has a vertex is at most n^(log₂ d + 2). |
| Theorem 1, a smaller exponent | `TopComb.Polytopes.exists_walk_length_le_rpow_logb_add_one` | proved | Any two vertices are joined by an edge path of length at most n^(log₂ d + 1). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Polytopes.diam_graph_le_rpow_logb_add_two` | [Lean file](../../lib/TopComb/Polytopes/QuasiPolynomialDiameter.lean) | [Audit](../../lib/Audit/QuasiPolynomialDiameter.lean) |
| `TopComb.Polytopes.maxDiamPolyhedron_le_rpow_logb_add_two` | [Lean file](../../lib/TopComb/Polytopes/QuasiPolynomialDiameter.lean) | [Audit](../../lib/Audit/QuasiPolynomialDiameter.lean) |
| `TopComb.Polytopes.exists_walk_length_le_rpow_logb_add_one` | [Lean file](../../lib/TopComb/Polytopes/QuasiPolynomialDiameter.lean) | [Audit](../../lib/Audit/QuasiPolynomialDiameter.lean) |

## Differences from the paper

The estimate uses a recursion for the length of increasing paths in place of the recursion for the
diameter in the paper.

A polyhedron without vertices has an empty graph, with diameter 0 by convention.

The exponent log₂ d + 1 is proved as well.


## Not formalized

- The remarks on the conjecture of Hirsch and on other bounds, which are quoted.

## Sources consulted

- arXiv:math/9204233v1 (full text)
