# Bisection of Circle Colorings

C. H. Goldberg, D. B. West, *Bisection of Circle Colorings*, SIAM Journal on Algebraic Discrete
Methods 6(1), 93–106 (1985).

Source: doi:10.1137/0606010 — https://doi.org/10.1137/0606010

Formalized in this collection; the authors of the paper were not involved.

A circle with an even number of beads of every color admits a fair bisection in which each share is
a union of at most ⌈q/2⌉ arcs, where q is the number of colors. Theorem 1 with the bound ⌈q/2⌉ and
its sharpness, Theorem 2 for continuous cumulative functions, the opened necklace, and odd numbers
of beads.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Opened necklaces, p. 95 | `TopComb.Necklace.exists_isSplitting` | proved | At two recipients, q colors of even multiplicity give at most q interior cuts and exactly half of each color in each share. |
| Linear form related to Theorem 2, p. 94 | `TopComb.Necklace.splits` | proved-weaker | For r=2 this gives equal increments of continuous antiderivatives with q cuts; conversion to alternating circular intervals must be supplied. |
| Opened necklaces, p. 95 | `UsingBorsukUlam.theorem_3_2_2` | proved | A word b : Fin N → Fin d with an even number of stones of each kind has cut positions 0 = c₀ ≤ ⋯ ≤ c_{d+1} = N, repeated cuts allowed (so at most d distinct cuts), and an assignment of the d + 1 pieces to two thieves giving both the same number of stones of each kind. It is the case k = 2 of TopComb.Necklace.exists_isSplitting. |
| Theorem 1 | `TopComb.Necklace.exists_circular_bisection_of_even` | proved | A circle of beads with even numbers of beads of all q colors has a set with half of the beads of each color such that it and its complement have at most ⌈q/2⌉ arcs. |
| Theorem 1 with odd numbers of beads | `TopComb.Necklace.exists_circular_bisection` | proved | For every color with an odd number of beads the share with the additional bead can be prescribed. |
| The bound in Theorem 1 is attained | `TopComb.Necklace.exists_circular_necklace_forall_le` | proved | If the colors are consecutive arcs with 2 a beads each, every such set has at least ⌈q/2⌉ arcs. |
| Theorem 2 | `TopComb.Necklace.exists_circular_bisection_of_continuous` | proved | For q continuous cumulative functions there are ⌈q/2⌉ intervals that together have half of each total increment, and the complement on the circle consists of ⌈q/2⌉ arcs. |
| Opened necklaces with odd numbers of beads | `TopComb.Necklace.exists_necklace_bisection_advantage` | proved | With at most q cuts the additional bead of each odd color goes to the prescribed thief. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Necklace.exists_isSplitting` | [Lean file](../../lib/TopComb/Necklace/BeadRounding.lean) | [Audit](../../lib/Audit/MatousekChapters1to4.lean) |
| `TopComb.Necklace.splits` | [Lean file](../../lib/TopComb/Necklace/Alon.lean) | [Audit](../../lib/Audit/Necklace.lean) |
| `UsingBorsukUlam.theorem_3_2_2` | [Lean file](../../books/using-borsuk-ulam/UsingBorsukUlam/Chapter3.lean) | [Audit](../../books/using-borsuk-ulam/AuditChapter3.lean) |
| `TopComb.Necklace.exists_circular_bisection_of_even` | [Lean file](../../lib/TopComb/Necklace/CircularBisection.lean) | [Audit](../../lib/Audit/CircularBisection.lean) |
| `TopComb.Necklace.exists_circular_bisection` | [Lean file](../../lib/TopComb/Necklace/CircularBisection.lean) | [Audit](../../lib/Audit/CircularBisection.lean) |
| `TopComb.Necklace.exists_circular_necklace_forall_le` | [Lean file](../../lib/TopComb/Necklace/CircularBisection.lean) | [Audit](../../lib/Audit/CircularBisection.lean) |
| `TopComb.Necklace.exists_circular_bisection_of_continuous` | [Lean file](../../lib/TopComb/Necklace/CircularBisection.lean) | [Audit](../../lib/Audit/CircularBisection.lean) |
| `TopComb.Necklace.exists_necklace_bisection_advantage` | [Lean file](../../lib/TopComb/Necklace/Quotas.lean) | [Audit](../../lib/Audit/NecklaceQuotas.lean) |

## Differences from the paper

An arc of a set of beads is counted by its last bead (TopComb.Necklace.arcEnds). If all beads belong
to one share, there is no arc end.

Theorem 2 is stated for the increments of continuous functions on [0, 1]; signed densities with
continuous cumulative functions are included. Intervals may be empty.

The statements on circles were written from descriptions of the paper and have not been compared
with the printed text; the statement on opened necklaces has been.


## Not formalized

- Theorem 3 and the algorithmic results.

## Sources consulted

- https://dwest.web.illinois.edu/pubs/bisect.pdf (article scan, Theorems 1 and 2, pp. 93–94, and the
  opened-necklace statement, p. 95)
