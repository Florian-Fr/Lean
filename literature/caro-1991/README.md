# On zero-sum delta-systems and multiple copies of hypergraphs

Y. Caro, *On zero-sum delta-systems and multiple copies of hypergraphs*, Journal of Graph Theory
15(5), 511–521 (1991).

Source: doi:10.1002/jgt.3190150505 — https://www.academia.edu/96857758/On_zero_sum_delta_systems_and_multiple_copies_of_hypergraphs

Formalized in this collection; the authors of the paper were not involved.

For k dividing t the zero-sum matching threshold is rt + k − 1. The matching theorem and the upper
bound for delta-systems.

Formalization: ZeroSumRamsey, paper package 2310.17065.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, pp. 513–516 | `ZeroSumRamsey.matching_zero_iff` | proved | For a finite ground set the universal ℤ/k zero-sum property for t disjoint r-edges is equivalent to having at least rt + k − 1 vertices. |
| Theorem 2, p. 516, prescribed-core version | `ZeroSumRamsey.sunflower_zero_prescribed_core` | proved | When 0 ≤ q < r a prescribed q-set can be the common core provided at least (r − q)t + k + q − 1 vertices are available. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `ZeroSumRamsey.matching_zero_iff` | [Lean file](../../papers/2310.17065/ZeroSumRamsey/DeltaSystems.lean) | [Audit](../../papers/2310.17065/Audit.lean) |
| `ZeroSumRamsey.sunflower_zero_prescribed_core` | [Lean file](../../papers/2310.17065/ZeroSumRamsey/DeltaSystems.lean) | [Audit](../../papers/2310.17065/Audit.lean) |

## Differences from the paper

The printed range has t ≥ k ≥ 2 and k dividing t. Lean includes k = 1. The matching statement
includes both bounds. The abstract, the lower-bound coloring on rt + k − 2 vertices and the
concluding induction give the threshold rt + k − 1.

For Theorem 2 fix the core, label each remaining (r − q)-set by its union with that core and apply
the matching theorem. The printed inequality does not prescribe a core. Theorem 3 gives the lower
bound (r − q)t + k − 1. In general these bounds do not coincide. The special case t = k of the
matching assertion already occurs in Bialostocki and Dierker, Theorem 8.


## Not formalized

- The general lower bound of Theorem 3 for positive core size and the multiple-copy results.

## Sources consulted

- https://www.academia.edu/96857758/On_zero_sum_delta_systems_and_multiple_copies_of_hypergraphs
  (journal text, abstract p. 511, Theorem B p. 512, Theorems 1–3 and proofs pp. 513–517)
