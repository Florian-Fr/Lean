# A fixed point theorem for the infinite-dimensional simplex

Douglas Rizzolo, Francis Edward Su, *A fixed point theorem for the infinite-dimensional simplex*, J.
Math. Anal. Appl. 332 (2007), 1063–1070 (2006).

Source: arXiv:math/0610707 — https://arxiv.org/abs/math/0610707

Formalized in this collection; the authors of the paper were not involved.

The closure of the convex hull of the standard basis vectors in the space of all real sequences has
the fixed point property, and the fixed point theorem of Schauder follows. Theorem 1 and Schauder's
Theorem.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.exists_fixedPoint_infiniteSimplex` | proved | Every continuous map of the infinite-dimensional simplex to itself has a fixed point. |
| Schauder's Theorem | `TopComb.schauder_fixedPoint` | proved | Every continuous map of a nonempty compact convex subset of a normed space to itself has a fixed point. |
| Section 2 | `TopComb.mem_infiniteSimplex_iff` | proved | The infinite-dimensional simplex consists of the sequences of nonnegative numbers with sum at most 1. |
| Section 2, compactness | `TopComb.isCompact_infiniteSimplex` | proved | The infinite-dimensional simplex is compact. |
| Proof of Theorem 1 | `TopComb.exists_forall_lt_apply_eq` | proved | For every n the map has a point at which the first n coordinates are fixed. |
| Proof of Schauder's Theorem | `TopComb.exists_seminorm_sub_apply_le` | proved | Approximate fixed points in compact convex sets, from Theorem 1. |
| Locally convex spaces | `TopComb.exists_fixedPoint_of_isCompact_of_convex` | proved | The fixed point theorem of Tychonoff, from Theorem 1. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exists_fixedPoint_infiniteSimplex` | [Lean file](../../lib/TopComb/FixedPointTheorems/InfiniteSimplex.lean) | [Audit](../../lib/Audit/InfiniteSimplexFixedPoint.lean) |
| `TopComb.schauder_fixedPoint` | [Lean file](../../lib/TopComb/FixedPointTheorems/Schauder.lean) | [Audit](../../lib/Audit/InfiniteSimplexFixedPoint.lean) |
| `TopComb.mem_infiniteSimplex_iff` | [Lean file](../../lib/TopComb/FixedPointTheorems/InfiniteSimplex.lean) | [Audit](../../lib/Audit/InfiniteSimplexFixedPoint.lean) |
| `TopComb.isCompact_infiniteSimplex` | [Lean file](../../lib/TopComb/FixedPointTheorems/InfiniteSimplex.lean) | [Audit](../../lib/Audit/InfiniteSimplexFixedPoint.lean) |
| `TopComb.exists_forall_lt_apply_eq` | [Lean file](../../lib/TopComb/FixedPointTheorems/InfiniteSimplex.lean) | [Audit](../../lib/Audit/InfiniteSimplexFixedPoint.lean) |
| `TopComb.exists_seminorm_sub_apply_le` | [Lean file](../../lib/TopComb/FixedPointTheorems/Schauder.lean) | [Audit](../../lib/Audit/InfiniteSimplexFixedPoint.lean) |
| `TopComb.exists_fixedPoint_of_isCompact_of_convex` | [Lean file](../../lib/TopComb/FixedPointTheorems/Schauder.lean) | [Audit](../../lib/Audit/InfiniteSimplexFixedPoint.lean) |

## Differences from the paper

Schauder's Theorem is derived from Theorem 1 with a partition of unity, in place of the quoted
theorem of Klee on compact convex sets.

The fixed point of Theorem 1 is found by compactness from points at which finitely many coordinates
are fixed.

The theorem is proved for compact convex sets of all dimensions.


## Not formalized

- The quoted theorem of Klee that compact convex sets of infinite dimension are homeomorphic, and
  Propositions 1 and 2, which prepare its use.
- The remarks on the computation of approximate fixed points.

## Sources consulted

- arXiv:math/0610707v1 (full text)
