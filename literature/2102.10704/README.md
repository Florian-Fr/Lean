# On well-connected sets of strings

Peter Frankl, János Pach, *On well-connected sets of strings*, arXiv (2021).

Source: arXiv:2102.10704 — https://arxiv.org/abs/2102.10704

Formalized in this collection; the authors of the paper were not involved.

A set of strings is well-connected if every string in it can be changed in any one coordinate
without leaving the set. Every set with more strings than an explicit number has a nonempty
well-connected subset, and this number is best possible. Theorems 1 and 6 with the optimality of the
bounds, and Corollary 5.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.WellConnected.exists_subset_isWellConnected` | proved | If the coordinates have d_i possible values, every set of more than ∏ d_i − ∏ (d_i − 1) strings has a nonempty well-connected subset. |
| Theorem 1, the bound cannot be improved | `TopComb.WellConnected.exists_card_eq_forall_not_isWellConnected` | proved | There is a set of exactly ∏ d_i − ∏ (d_i − 1) strings without a nonempty well-connected subset. |
| Theorem 6 | `TopComb.WellConnected.exists_subset_hasOddNeighbors` | proved | The subset can be chosen such that for every string and every coordinate the number of strings that differ only in this coordinate is odd. |
| Theorem 6, the bound cannot be improved | `TopComb.WellConnected.exists_card_eq_forall_not_hasOddNeighbors` | proved | The bound is optimal for this property as well. |
| Corollary 5 | `TopComb.WellConnected.finrank_range_lineSum` | proved | The map that sums functions over all lines in coordinate directions has rank ∏ d_i − ∏ (d_i − 1), over every field. |
| Corollary 5, dimension of the kernel | `TopComb.WellConnected.finrank_ker_lineSum` | proved | The kernel of this map has dimension ∏ (d_i − 1). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.WellConnected.exists_subset_isWellConnected` | [Lean file](../../lib/TopComb/Combinatorics/WellConnectedStrings.lean) | [Audit](../../lib/Audit/WellConnectedStrings.lean) |
| `TopComb.WellConnected.exists_card_eq_forall_not_isWellConnected` | [Lean file](../../lib/TopComb/Combinatorics/WellConnectedStrings.lean) | [Audit](../../lib/Audit/WellConnectedStrings.lean) |
| `TopComb.WellConnected.exists_subset_hasOddNeighbors` | [Lean file](../../lib/TopComb/Combinatorics/WellConnectedStrings.lean) | [Audit](../../lib/Audit/WellConnectedStrings.lean) |
| `TopComb.WellConnected.exists_card_eq_forall_not_hasOddNeighbors` | [Lean file](../../lib/TopComb/Combinatorics/WellConnectedStrings.lean) | [Audit](../../lib/Audit/WellConnectedStrings.lean) |
| `TopComb.WellConnected.finrank_range_lineSum` | [Lean file](../../lib/TopComb/Combinatorics/WellConnectedStrings.lean) | [Audit](../../lib/Audit/WellConnectedStrings.lean) |
| `TopComb.WellConnected.finrank_ker_lineSum` | [Lean file](../../lib/TopComb/Combinatorics/WellConnectedStrings.lean) | [Audit](../../lib/Audit/WellConnectedStrings.lean) |

## Differences from the paper

The statements hold for all finite sets of values, also with one element or empty, and for an empty
set of coordinates; the paper assumes at least two values for every coordinate.

Corollary 5 is stated for sums over lines, over every field. In the paper it is about the boundary
map of a simplicial complex over the field with two elements; both maps have the same kernel.

The proof follows the direct argument of Section 3.


## Not formalized

- Lemma 3 and Corollary 4, on the exact sequence of the join of discrete sets, which belong to the
  first of the two proofs of Theorem 6.

## Sources consulted

- arXiv:2102.10704v2 (full text)
