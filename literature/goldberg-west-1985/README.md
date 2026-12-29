# Bisection of Circle Colorings

Charles H. Goldberg, Douglas B. West, *Bisection of Circle Colorings*, SIAM Journal on Algebraic
Discrete Methods 6(1), 93–106 (1985).

Source: doi:10.1137/0606010 — https://doi.org/10.1137/0606010

Formalized in this collection; the authors of the paper were not involved.

A circle with an even number of beads of each of k colors has a bisection into two shares that are
unions of at most ⌈k/2⌉ arcs, with a continuous version and applications to graph separators, curves
and orthogonal functions. Theorems 1 and 3 except for the prescribed cut, Theorem 2 except for its
sharpness, the opened necklace, and Theorem 6.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.Necklace.exists_circular_bisection_of_even` | proved-weaker | A circle of beads with even numbers of beads of all q colors has a set with half of the beads of each color such that it and its complement have at most ⌈q/2⌉ arcs. The addition for odd q, that one interval can be required to end between two given beads, is not part of the statement. |
| Theorem 1, sharpness | `TopComb.Necklace.exists_circular_necklace_forall_le` | proved | If the colors are consecutive arcs with 2 a beads each, every such set has at least ⌈q/2⌉ arcs. |
| Theorem 2 | `TopComb.Necklace.exists_circular_bisection_of_continuous` | proved-weaker | For q continuous cumulative functions there are ⌈q/2⌉ intervals that together have half of each total increment, and the complement on the circle consists of ⌈q/2⌉ arcs. The prescribed endpoint for odd q and the sharpness are not part of the statement. |
| Theorem 2, prescribed endpoint | `TopComb.Necklace.exists_alternating_increment_partition` | proved | For m continuous functions on [0, 1] there are m + 1 consecutive intervals such that the alternating sums of the increments vanish. If m is odd, every second interval, beginning with the one that starts at 0, gives (m + 1)/2 intervals with half of every increment. The point 0 is the prescribed endpoint. |
| Theorem 3 | `TopComb.Necklace.exists_circular_bisection` | proved-weaker | For every color with an odd number of beads the share with the additional bead can be prescribed. The prescribed cut for an odd number of colors is not part of the statement. |
| Opened necklaces (pp. 95 and 105) | `TopComb.Necklace.exists_isSplitting` | proved | At two recipients, q colors of even multiplicity give at most q interior cuts and exactly half of each color in each share. |
| Opened necklaces (pp. 95 and 105), two shares | `UsingBorsukUlam.theorem_3_2_2` | proved | A word b : Fin N → Fin d with an even number of stones of each kind has cut positions 0 = c₀ ≤ ⋯ ≤ c_{d+1} = N, repeated cuts allowed (so at most d distinct cuts), and an assignment of the d + 1 pieces to two thieves giving both the same number of stones of each kind. It is the case k = 2 of TopComb.Necklace.exists_isSplitting. |
| Opened necklaces with odd numbers of beads | `TopComb.Necklace.exists_necklace_bisection_advantage` | proved | With at most q cuts the additional bead of each odd color goes to the prescribed thief. |
| Opened necklaces, continuous form | `TopComb.Necklace.splits` | proved-weaker | For r = 2: a division of [0, 1] with q cuts into two shares with equal increments of q continuous functions. |
| Theorem 6 | `TopComb.hobby_rice_sign` | proved | For n integrable functions on [0, 1] there is a measurable function with values 1 and −1 and at most n changes of sign that is orthogonal to all of them. The paper has k − 1 functions and at most k changes of sign on an interval [a, b]. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Necklace.exists_circular_bisection_of_even` | [Lean file](../../lib/TopComb/Necklace/CircularBisection.lean) | [Audit](../../lib/Audit/CircularBisection.lean) |
| `TopComb.Necklace.exists_circular_necklace_forall_le` | [Lean file](../../lib/TopComb/Necklace/CircularBisection.lean) | [Audit](../../lib/Audit/CircularBisection.lean) |
| `TopComb.Necklace.exists_circular_bisection_of_continuous` | [Lean file](../../lib/TopComb/Necklace/CircularBisection.lean) | [Audit](../../lib/Audit/CircularBisection.lean) |
| `TopComb.Necklace.exists_alternating_increment_partition` | [Lean file](../../lib/TopComb/Necklace/Alternating.lean) | [Audit](../../lib/Audit/Necklace.lean) |
| `TopComb.Necklace.exists_circular_bisection` | [Lean file](../../lib/TopComb/Necklace/CircularBisection.lean) | [Audit](../../lib/Audit/CircularBisection.lean) |
| `TopComb.Necklace.exists_isSplitting` | [Lean file](../../lib/TopComb/Necklace/BeadRounding.lean) | [Audit](../../lib/Audit/MatousekChapters1to4.lean) |
| `UsingBorsukUlam.theorem_3_2_2` | [Lean file](../../books/using-borsuk-ulam/UsingBorsukUlam/Chapter3.lean) | [Audit](../../books/using-borsuk-ulam/AuditChapter3.lean) |
| `TopComb.Necklace.exists_necklace_bisection_advantage` | [Lean file](../../lib/TopComb/Necklace/Quotas.lean) | [Audit](../../lib/Audit/NecklaceQuotas.lean) |
| `TopComb.Necklace.splits` | [Lean file](../../lib/TopComb/Necklace/Alon.lean) | [Audit](../../lib/Audit/Necklace.lean) |
| `TopComb.hobby_rice_sign` | [Lean file](../../lib/TopComb/HobbyRice/Theorem.lean) | [Audit](../../lib/Audit/HobbyRice.lean) |

## Differences from the paper

An arc of a set of beads is counted by its last bead (TopComb.Necklace.arcEnds). If all beads belong
to one share, there is no arc end.

Theorem 2 is stated for the increments of continuous functions on [0, 1]; signed densities with
continuous cumulative functions are included, and the densities need not sum to 1. Intervals may be
empty.

Theorem 6 is stated in Lean for the interval [0, 1]; an affine substitution gives [a, b].

In Theorem 5 the condition that the curve is closed is added. It is used in the proof, and a line
segment does not have the property.


## Not formalized

- The prescribed cut for odd k in Theorems 1 and 3.
- The sharpness of Theorem 2.
- Theorem 4 on graph separators.
- Theorem 5 on parallelograms inscribed in closed curves in ℝ³.
- The algorithm with running time O(n^(k−2)).

## Sources consulted

- Journal text, SIAM J. Algebraic Discrete Methods 6(1) (1985), 93–106
