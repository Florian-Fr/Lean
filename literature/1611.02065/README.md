# Caratheodory–Tchakaloff Subsampling

Federico Piazzon, Alvise Sommariva, Marco Vianello, *Caratheodory–Tchakaloff Subsampling*, arXiv
preprint (2016).

Source: arXiv:1611.02065 — https://arxiv.org/abs/1611.02065

Formalized in this collection; the authors of the paper were not involved.

Discrete measures can be compressed to positive quadrature formulas on at most dim S|_X nodes for a
finite-dimensional test space S; algorithms and applications to least squares. Theorem 1.

Formalization: Paper package 2503.19729 (ZeroMeanRoots).

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `ZeroMeanRoots.finite_subsampling` | proved | For a finite set of nodes with nonnegative weights and a space W of test functions, there are a subset of at most dim(W restricted to the nodes) nodes and positive weights reproducing all moments of W; the subset may be empty. |
| Theorem 1 (nonzero moments) | `ZeroMeanRoots.finite_subsampling_nonempty` | proved | If some moment is nonzero, the formula has at least one node, which is the printed range 1 ≤ m ≤ N. |
| Theorem 1 (constants in the test space) | `ZeroMeanRoots.finite_subsampling_of_one_mem` | proved | If W contains the constants and the weights are positive, the formula is nonempty and preserves the total weight. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `ZeroMeanRoots.finite_subsampling` | [Lean file](../../papers/2503.19729/ZeroMeanRoots/FiniteSubsampling.lean) | [Audit](../../papers/2503.19729/Audit.lean) |
| `ZeroMeanRoots.finite_subsampling_nonempty` | [Lean file](../../papers/2503.19729/ZeroMeanRoots/FiniteSubsampling.lean) | [Audit](../../papers/2503.19729/Audit.lean) |
| `ZeroMeanRoots.finite_subsampling_of_one_mem` | [Lean file](../../papers/2503.19729/ZeroMeanRoots/FiniteSubsampling.lean) | [Audit](../../papers/2503.19729/Audit.lean) |

## Differences from the paper

The printed range “1 ≤ j ≤ m ≤ N” needs a nonzero moment:
ZeroMeanRoots.zero_moment_subsampling_example gives two unit-weight nodes and a one-dimensional test
space with all moments zero, where no nonempty positive formula with at most N nodes exists. The
general statement therefore allows the empty formula; the nonempty forms carry the extra hypothesis.

The test space need only be finite-dimensional after restriction to the nodes, and nonnegative input
weights are allowed.


## Not formalized

- The algorithms (linear and quadratic programming) and the numerical applications are not
  formalized.

## Sources consulted

- https://arxiv.org/abs/1611.02065 (TeX e-print: Theorem 1 and its proof by conic Carathéodory; read
  on 2026-12-21)
