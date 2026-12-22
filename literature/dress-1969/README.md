# A characterisation of solvable groups

A. Dress, *A characterisation of solvable groups*, Mathematische Zeitschrift 110, 213–217 (1969).

Source: https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Dress-Solv.pdf — https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Dress-Solv.pdf

Formalized in this collection; the authors of the paper were not involved.

A finite group is solvable exactly when the prime spectrum of its Burnside ring is connected. Both
formulations of the unnumbered assertion in the introduction.

Formalization: TopComb, Burnside ring library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Introduction, p. 213 | `TopComb.BurnsideRing.isSolvable_iff_connected_spectrum` | proved | For every finite group G, solvability is equivalent to connectedness of Spec A(G) with the Zariski topology. |
| Introduction, p. 213, equivalent formulation | `TopComb.BurnsideRing.isSolvable_iff_idempotents` | proved | Every idempotent of A(G) is zero or one if and only if G is solvable. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.BurnsideRing.isSolvable_iff_connected_spectrum` | [Lean file](../../lib/TopComb/BurnsideRing/Connected.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.BurnsideRing.isSolvable_iff_idempotents` | [Lean file](../../lib/TopComb/BurnsideRing/Idempotents.lean) | [Audit](../../lib/Audit/BurnsideRing.lean) |

## Differences from the paper

Both rings are integral Burnside rings of finite G-sets. The two propositions in Lean separate the
two equivalences in the opening paragraph.


## Not formalized

- The intervening description of the prime ideals and connected components is outside this
  comparison.

## Sources consulted

- https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Dress-Solv.pdf (Introduction, p.
  213)
