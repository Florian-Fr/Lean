# Geometrical realization of set systems and probabilistic communication complexity

N. Alon, P. Frankl, V. Rödl, *Geometrical realization of set systems and probabilistic communication
complexity*, 26th Annual Symposium on Foundations of Computer Science, 277–280 (1985).

Source: doi:10.1109/SFCS.1985.30 — https://doi.org/10.1109/SFCS.1985.30

Formalized in this collection; the authors of the paper were not involved.

Bounds the least dimension in which every family of m subsets of an n-element set is realized by
points and hyperplanes. Theorem 1.1, Corollaries 1.2 and 1.3; not the section on communication
complexity.

Formalization: lib/TopComb/Arrangement and papers/2604.01510.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 (i) | `TopComb.realizationDim_le_half_add` | proved | For ε > 0 there is δ > 0 such that the least dimension is at most (1/2 + ε)n for large n and m ≤ exp(δn). |
| Theorem 1.1 (ii) | `SignRank.two_pow_le_entropy` | proved | 2^(nm) ≤ 2^(n³+5n²+m) exp(H(d/n)nm), natural-logarithm entropy, for the least dimension d with 2d ≤ n. |
| Theorem 1.1 (iii) | `TopComb.two_pow_le_realizationDim` | proved | As printed: 2^(nm) ≤ (8⌈nm/h⌉)^((n+m)d+h+m) for 1 ≤ h ≤ nm. |
| Corollary 1.2, lower bound | `TopComb.le_realizationDim_square` | proved | The least dimension for n subsets of an n-element set is at least n/32, n ≥ 2. |
| Corollary 1.2, upper bound | `TopComb.realizationDim_square_le` | proved | It is at most (1/2 + ε)n for large n. |
| Lower bound for almost all systems | `TopComb.card_realizableMatrices_square_le` | proved | For n ≥ 65 at most 2^(n²-n) of the 2^(n²) families are realizable in a dimension less than n/32. |
| Corollary 1.3 | `SignRank.half_sub_lt_realizationDim` | proved | For ε > 0 the least dimension is more than (1/2 − ε)n if m ≥ K n² and n ≥ N; with Theorem 1.1 (i) this is the printed limit. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.realizationDim_le_half_add` | [Lean file](../../lib/TopComb/Arrangement/HyperplaneRealizationCount.lean) | [Audit](../../lib/Audit/HyperplaneRealizations.lean) |
| `SignRank.two_pow_le_entropy` | [Lean file](../../papers/2604.01510/SignRank/OrderTypes.lean) | [Audit](../../papers/2604.01510/Audit.lean) |
| `TopComb.two_pow_le_realizationDim` | [Lean file](../../lib/TopComb/Arrangement/HyperplaneRealizationCount.lean) | [Audit](../../lib/Audit/HyperplaneRealizations.lean) |
| `TopComb.le_realizationDim_square` | [Lean file](../../lib/TopComb/Arrangement/HyperplaneRealizationCount.lean) | [Audit](../../lib/Audit/HyperplaneRealizations.lean) |
| `TopComb.realizationDim_square_le` | [Lean file](../../lib/TopComb/Arrangement/HyperplaneRealizationCount.lean) | [Audit](../../lib/Audit/HyperplaneRealizations.lean) |
| `TopComb.card_realizableMatrices_square_le` | [Lean file](../../lib/TopComb/Arrangement/HyperplaneRealizationCount.lean) | [Audit](../../lib/Audit/HyperplaneRealizations.lean) |
| `SignRank.half_sub_lt_realizationDim` | [Lean file](../../papers/2604.01510/SignRank/OrderTypes.lean) | [Audit](../../papers/2604.01510/Audit.lean) |

## Differences from the paper

The normal vector of a hyperplane may be zero, so constant rows are realizable in dimension 0;
Corollary 1.2 is for n ≥ 2.

The O(n²) of Theorem 1.1 (ii) is explicit, and the inequality is stated for 2d ≤ n.


## Not formalized

- Theorems 5.1 and 5.2 on unbounded-error communication complexity.

## Sources consulted

- https://web.math.princeton.edu/~nalon/PDFS/Publications2/Geometrical%20realization%20of%20set%20systems%20and%20probabilistic%20communication%20complexity.pdf
