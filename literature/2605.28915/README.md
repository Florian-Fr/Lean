# A note on the Alon-Saks-Seymour problem

Jacob Fox, *A note on the Alon-Saks-Seymour problem*, preprint (2026).

Source: arXiv:2605.28915 — https://arxiv.org/abs/2605.28915

Formalized in this collection; the authors of the paper were not involved.

Let f(k) be the largest chromatic number of a graph whose edge set can be partitioned into at most k
complete bipartite graphs. The paper proves f(k+1) ≤ f(k) + f(⌊k/4⌋) and derives an explicit upper
bound for f(k). Theorem 1 and Proposition 1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, recursion | `TopComb.BicliquePartition.maxChromatic_succ_le` | proved | f(k+1) ≤ f(k) + f(⌊k/4⌋) for all k ≥ 0. |
| Theorem 1, explicit bound | `TopComb.BicliquePartition.maxChromatic_le_two_rpow` | proved | f(k) ≤ 2^((log₂(4k))²/4) for all k ≥ 1. |
| Proposition 1 | `TopComb.BicliquePartition.maxChromatic_succ_le_half` | proved | f(k+1) ≤ f(k) + f(⌊k/2⌋) for all k ≥ 0. |
| Definition of f, the maximum is attained | `TopComb.BicliquePartition.exists_chromaticNumber_eq_maxChromatic` | proved | Some finite graph whose edge set can be partitioned into at most k complete bipartite graphs has chromatic number f(k). |
| Definition of f, all graphs | `TopComb.BicliquePartition.HasBicliquePartition.colorable_maxChromatic` | proved | Every graph, finite or not, whose edge set can be partitioned into at most k complete bipartite graphs has a proper coloring with f(k) colors. |
| Convention f(0) = 1 | `TopComb.BicliquePartition.maxChromatic_zero` | proved | The definition gives f(0) = 1. |
| Lower bound k + 1 | `TopComb.BicliquePartition.succ_le_maxChromatic` | proved | The complete graph on k + 1 vertices gives f(k) ≥ k + 1. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.BicliquePartition.maxChromatic_succ_le` | [Lean file](../../lib/TopComb/Combinatorics/BicliquePartitionColoring.lean) | [Audit](../../lib/Audit/BicliquePartitionColoring.lean) |
| `TopComb.BicliquePartition.maxChromatic_le_two_rpow` | [Lean file](../../lib/TopComb/Combinatorics/BicliquePartitionColoring.lean) | [Audit](../../lib/Audit/BicliquePartitionColoring.lean) |
| `TopComb.BicliquePartition.maxChromatic_succ_le_half` | [Lean file](../../lib/TopComb/Combinatorics/BicliquePartitionColoring.lean) | [Audit](../../lib/Audit/BicliquePartitionColoring.lean) |
| `TopComb.BicliquePartition.exists_chromaticNumber_eq_maxChromatic` | [Lean file](../../lib/TopComb/Combinatorics/BicliquePartitionColoring.lean) | [Audit](../../lib/Audit/BicliquePartitionColoring.lean) |
| `TopComb.BicliquePartition.HasBicliquePartition.colorable_maxChromatic` | [Lean file](../../lib/TopComb/Combinatorics/BicliquePartitionColoring.lean) | [Audit](../../lib/Audit/BicliquePartitionColoring.lean) |
| `TopComb.BicliquePartition.maxChromatic_zero` | [Lean file](../../lib/TopComb/Combinatorics/BicliquePartitionColoring.lean) | [Audit](../../lib/Audit/BicliquePartitionColoring.lean) |
| `TopComb.BicliquePartition.succ_le_maxChromatic` | [Lean file](../../lib/TopComb/Combinatorics/BicliquePartitionColoring.lean) | [Audit](../../lib/Audit/BicliquePartitionColoring.lean) |

## Differences from the paper

The function f is defined with finite graphs. The bound is also proved for infinite graphs.


## Not formalized

- The asymptotic form of the upper bound with the term (log k)(log log k)/2, which the paper states
  without proof, is not formalized.

## Sources consulted

- arXiv:2605.28915v1 (full text)
