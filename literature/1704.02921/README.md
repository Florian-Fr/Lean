# Fair splitting of colored paths

Meysam Alishahi, Frédéric Meunier, *Fair splitting of colored paths*, Electronic Journal of
Combinatorics 24(3), Paper 3.41 (2017).

Source: arXiv:1704.02921 — https://arxiv.org/abs/1704.02921

Formalized in this collection; the authors of the paper were not involved.

After removal of one vertex of each color a colored path splits fairly into two independent sets,
and necklaces have splittings with prescribed advantages if the remainders are 0, 1 or q − 1.
Theorem 1 with its corollary for cycles, the proposition on products and its corollary for powers of
two, and Theorem 2 with its corollary for three thieves.

Formalization: TopComb library and papers/1809.03268.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `FairSplittings.amConjectureExact_two` | proved | For a path with nonempty color classes there are two disjoint independent sets whose sizes differ by at most one, that cover all but exactly one vertex of each class and contain at least half of each class minus one. |
| Corollary of Theorem 1 (cycles) | `TopComb.exists_fair_splitting_cycle` | proved | For n ≥ 3 and nonempty classes: one set is independent with ⌊(n − m)/2⌋ vertices, the other has ⌈(n − m)/2⌉ vertices and induces at most one edge, none if n − m is even. |
| Proposition | `FairSplittings.amConjectureExact_mul` | proved | The conjecture for q₁ and for q₂ implies it for q₁ q₂, in the form with exactly q − 1 uncovered vertices in each class. |
| Powers of two | `FairSplittings.amConjectureExact_two_pow` | proved | The conjecture for all powers of two. |
| Theorem 2 | `TopComb.Necklace.exists_necklace_splitting_advantage` | proved | If the number of beads of each type is 0, 1 or −1 modulo the number k of the thieves, then (k − 1) q cuts suffice to give each thief exactly the prescribed number of beads of each type, ⌊a/k⌋ or ⌊a/k⌋ + 1. |
| Corollary of Theorem 2 (three thieves) | `TopComb.Necklace.exists_necklace_splitting_advantage_three` | proved | For three thieves there is no condition on the numbers of beads. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `FairSplittings.amConjectureExact_two` | [Lean file](../../papers/1809.03268/FairSplittings/KneserPowers.lean) | [Audit](../../papers/1809.03268/Audit.lean) |
| `TopComb.exists_fair_splitting_cycle` | [Lean file](../../lib/TopComb/Kneser/CycleSplitting.lean) | [Audit](../../lib/Audit/CycleSplitting.lean) |
| `FairSplittings.amConjectureExact_mul` | [Lean file](../../papers/1809.03268/FairSplittings/KneserPowers.lean) | [Audit](../../papers/1809.03268/Audit.lean) |
| `FairSplittings.amConjectureExact_two_pow` | [Lean file](../../papers/1809.03268/FairSplittings/KneserPowers.lean) | [Audit](../../papers/1809.03268/Audit.lean) |
| `TopComb.Necklace.exists_necklace_splitting_advantage` | [Lean file](../../lib/TopComb/Necklace/Quotas.lean) | [Audit](../../lib/Audit/NecklaceQuotas.lean) |
| `TopComb.Necklace.exists_necklace_splitting_advantage_three` | [Lean file](../../lib/TopComb/Necklace/Quotas.lean) | [Audit](../../lib/Audit/NecklaceQuotas.lean) |

## Differences from the paper

The corollary for cycles is proved from Schrijver’s theorem, not from the alternation of the sets
for paths.

Theorem 2 is proved with Hall’s theorem for the assignment of the beads that are cut; the paper
removes cycles from a graph.

Repeated cuts are allowed, so the number of cuts is an upper bound.


## Not formalized

- A remark on a stronger form of the conjecture with an upper bound for the parts of each class is
  not stated.

## Sources consulted

- https://arxiv.org/abs/1704.02921 (TeX e-print, complete)
- https://doi.org/10.37236/7079 (journal reference)
