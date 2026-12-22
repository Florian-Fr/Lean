# Theorem in the additive number theory

P. Erdős, A. Ginzburg, A. Ziv, *Theorem in the additive number theory*, Bulletin of the Research
Council of Israel, Section F, 10F, no. 1, 41–43 (1961).

Source: https://renyi.hu/~p_erdos/1961-25.pdf — https://renyi.hu/~p_erdos/1961-25.pdf

Formalized in this collection; the authors of the paper were not involved.

Among 2n − 1 integers one can choose n whose sum is divisible by n. The unnumbered theorem and its
final extension to finite abelian groups.

Formalization: ZeroSumRamsey, using its cyclic theorem for integers and forgetting the order in the
finite-group result for abelian groups.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem, reprint p. 1 | `ZeroSumRamsey.egz_integer` | proved | For n > 0 select n positions among 2n − 1 so the sum vanishes modulo n. |
| Final assertion, reprint p. 2 | `ZeroSumRamsey.egz_commGroup` | proved | In any abelian group of order n, select n of the 2n − 1 entries with product one. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `ZeroSumRamsey.egz_integer` | [Lean file](../../papers/2310.17065/ZeroSumRamsey/EGZ.lean) | [Audit](../../papers/2310.17065/Audit.lean) |
| `ZeroSumRamsey.egz_commGroup` | [Lean file](../../papers/2310.17065/ZeroSumRamsey/EGZ.lean) | [Audit](../../papers/2310.17065/Audit.lean) |

## Differences from the paper

The selection is a set of indices. This allows equal values, as in the proof and the abelian
statement. The page numbers are those usually cited; the reprint has no visible journal folios.


## Not formalized

- The final question on nonabelian groups is separate.

## Sources consulted

- https://renyi.hu/~p_erdos/1961-25.pdf (author reprint, first and second scanned pages, opening
  theorem and last assertion before the reference)
