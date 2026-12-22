# A Moment Problem in L₁ Approximation

C. R. Hobby, J. R. Rice, *A Moment Problem in L₁ Approximation*, Proceedings of the American
Mathematical Society 16(4), 665–670 (1965).

Source: doi:10.1090/S0002-9939-1965-0178292-5 — https://doi.org/10.1090/S0002-9939-1965-0178292-5

Formalized in this collection; the authors of the paper were not involved.

A simultaneous sign-orthogonality result for a finite family of real integrable functions. The
moment theorem for Lebesgue measure on [0,1].

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem, p. 669, sign form | `TopComb.hobby_rice_sign` | proved-weaker | For n Lebesgue-integrable functions on [0,1] a measurable sign with at most n changes annihilates all n integrals. Lean includes n = 0. |
| Theorem, p. 669, counter form | `TopComb.hobby_rice` | proved-weaker | Equivalent sign encoded as (−1)^g for a monotone integer-valued counter bounded by n. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.hobby_rice_sign` | [Lean file](../../lib/TopComb/HobbyRice/Theorem.lean) | [Audit](../../lib/Audit/HobbyRice.lean) |
| `TopComb.hobby_rice` | [Lean file](../../lib/TopComb/HobbyRice/Theorem.lean) | [Audit](../../lib/Audit/HobbyRice.lean) |

## Differences from the paper

In (MP) the authors assume a finite nonatomic measure on [0,1] for which every indicated step
function is measurable, and n integrable functions. They do not specify a signed measure in this
statement. Both Lean declarations fix Lebesgue measure.

The cut coordinates in (1) may coincide. The sign is zero at the cuts and alternates on the
intervening intervals, starting with +1. Lean uses values ±1 everywhere. Values at finitely many
cuts do not affect the integrals. One may reverse all signs and pad the cut list at 1.


## Not formalized

- The change of measure (by the distribution function F(x) = μ[0, x]) needed for general nonatomic
  measures and the best-approximation discussion.

## Sources consulted

- https://www.ams.org/journals/proc/1965-016-04/S0002-9939-1965-0178292-5/S0002-9939-1965-0178292-5.pdf
  (p. 665, (1) and (MP), §II, p. 667, (4), and unnumbered Theorem, p. 669)
