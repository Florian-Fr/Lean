# A Moment Problem in L₁ Approximation

C. R. Hobby, J. R. Rice, *A Moment Problem in L₁ Approximation*, Proceedings of the American
Mathematical Society 16(4), 665–670 (1965).

Source: doi:10.1090/S0002-9939-1965-0178292-5 — https://doi.org/10.1090/S0002-9939-1965-0178292-5

Formalized in this collection; the authors of the paper were not involved.

A simultaneous sign-orthogonality result for a finite family of real integrable functions. The
moment theorem for finite nonatomic measures on [0,1].

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem, p. 669 (step-function form) | `TopComb.hobby_rice_measure` | proved | For a finite nonatomic measure on [0,1] and n integrable functions there are cut points 0 = t₀ ≤ t₁ ≤ … ≤ tₙ₊₁ = 1 for which the alternating sum of the integrals over the intervals between them vanishes for every function. Cut points may coincide, as in the paper. |
| Theorem, p. 669 (counter form) | `TopComb.hobby_rice_measure_counter` | proved | The same sign written as (−1)^g for a monotone integer-valued g with 0 ≤ g ≤ n, for a finite nonatomic measure. |
| Theorem, p. 669 (Borel sets measurable) | `TopComb.hobby_rice_measure_of_borel_le` | proved | The σ-algebra of the measure may be any σ-algebra that contains the Borel sets. |
| Theorem, p. 669 (measures on the line) | `TopComb.hobby_rice_measure_line` | proved | The statement for a finite nonatomic measure on the real line. |
| Theorem, p. 669, sign form | `TopComb.hobby_rice_sign` | proved-weaker | For n Lebesgue-integrable functions on [0,1] a measurable sign with at most n changes annihilates all n integrals. Lean includes n = 0. |
| Theorem, p. 669, counter form | `TopComb.hobby_rice` | proved-weaker | Equivalent sign encoded as (−1)^g for a monotone integer-valued counter bounded by n. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.hobby_rice_measure` | [Lean file](../../lib/TopComb/HobbyRice/Measure.lean) | [Audit](../../lib/Audit/HobbyRiceMeasure.lean) |
| `TopComb.hobby_rice_measure_counter` | [Lean file](../../lib/TopComb/HobbyRice/Measure.lean) | [Audit](../../lib/Audit/HobbyRiceMeasure.lean) |
| `TopComb.hobby_rice_measure_of_borel_le` | [Lean file](../../lib/TopComb/HobbyRice/Measure.lean) | [Audit](../../lib/Audit/HobbyRiceMeasure.lean) |
| `TopComb.hobby_rice_measure_line` | [Lean file](../../lib/TopComb/HobbyRice/Measure.lean) | [Audit](../../lib/Audit/HobbyRiceMeasure.lean) |
| `TopComb.hobby_rice_sign` | [Lean file](../../lib/TopComb/HobbyRice/Theorem.lean) | [Audit](../../lib/Audit/HobbyRice.lean) |
| `TopComb.hobby_rice` | [Lean file](../../lib/TopComb/HobbyRice/Theorem.lean) | [Audit](../../lib/Audit/HobbyRice.lean) |

## Differences from the paper

The paper assumes a finite nonatomic measure on [0,1] for which every indicated step function is
measurable; hobby_rice_measure is for measures on the Borel sets and hobby_rice_measure_of_borel_le
for any larger σ-algebra.

The cut coordinates in (1) may coincide. The sign is zero at the cuts and alternates on the
intervening intervals, starting with +1. The counter form uses values ±1 everywhere; the cuts have
measure zero.

The Lean proof transports the theorem for Lebesgue measure by the distribution function F(x) = μ[0,
x].


## Not formalized

- The discussion of best L₁ approximation.

## Sources consulted

- https://www.ams.org/journals/proc/1965-016-04/S0002-9939-1965-0178292-5/S0002-9939-1965-0178292-5.pdf
  (p. 665, (1) and (MP), §II, p. 667, (4), and unnumbered Theorem, p. 669)
