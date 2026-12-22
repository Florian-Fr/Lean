# Bisection of Circle Colorings

C. H. Goldberg, D. B. West, *Bisection of Circle Colorings*, SIAM Journal on Algebraic Discrete
Methods 6(1), 93–106 (1985).

Source: doi:10.1137/0606010 — https://doi.org/10.1137/0606010

Formalized in this collection; the authors of the paper were not involved.

A circle with an even number of beads of every color admits a fair bisection in which each share is
a union of at most ⌈q/2⌉ arcs, where q is the number of colors. The opened-necklace result
explicitly stated on p. 95, and the corresponding linear continuous statement.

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

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Necklace.exists_isSplitting` | [Lean file](../../lib/TopComb/Necklace/BeadRounding.lean) | [Audit](../../lib/Audit/MatousekChapters1to4.lean) |
| `TopComb.Necklace.splits` | [Lean file](../../lib/TopComb/Necklace/Alon.lean) | [Audit](../../lib/Audit/Necklace.lean) |
| `UsingBorsukUlam.theorem_3_2_2` | [Lean file](../../books/using-borsuk-ulam/UsingBorsukUlam/Chapter3.lean) | [Audit](../../books/using-borsuk-ulam/AuditChapter3.lean) |

## Differences from the paper

Page 95 explicitly opens the necklace at the chosen gap. Lean gives q + 1 pieces, allowing empty
pieces and arbitrary assignments. For a nonempty necklace discard empty pieces and merge adjacent
pieces with the same recipient. There are at most q changes of recipient.

Here is the passage back to the circle. With m changes, choose the share that begins at the opening.
It occupies ⌊m/2⌋ + 1 linear runs. For odd q this is at most ⌈q/2⌉. Keep the first and last runs
separate if they meet at the opening, so the prescribed gap remains an endpoint. For even q, join
those runs if they have the same recipient. This leaves at most q/2 circular intervals. This
argument uses adjacent nonoverlapping intervals and requires no empty interval for the nonempty
discrete case.

Theorem 2 permits signed densities with continuous cumulative functions and sum one. The Lean
theorem splits increments of continuous functions on a segment. The circular interpretation is
external to that theorem.


## Not formalized

- No separate Lean statement for circular intervals, their endpoints or degeneracies, the sharpness
  assertions, Theorem 3 or the algorithmic results.

## Sources consulted

- https://dwest.web.illinois.edu/pubs/bisect.pdf (article scan, Theorems 1 and 2, pp. 93–94, and the
  opened-necklace statement, p. 95)
