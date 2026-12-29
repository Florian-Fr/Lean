# A simple proof of the Hobby–Rice theorem

Allan Pinkus, *A simple proof of the Hobby–Rice theorem*, Proceedings of the American Mathematical
Society 60(1), 82–84 (1976).

Source: doi:10.1090/S0002-9939-1976-0425470-0 — https://doi.org/10.1090/S0002-9939-1976-0425470-0

Formalized in this collection; the authors of the paper were not involved.

A short proof, from Borsuk’s antipodal theorem, that n integrable functions on [0, 1] are orthogonal
to a step function with values ±1 and at most n changes of sign, and a version for matrices. Both
theorems: Theorem A for real measures of any sign with strictly increasing cut points, and the
matrix version, Theorem B.

Formalization: TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem A | `TopComb.hobby_rice_signedMeasure` | proved | For a signed measure μ on the Borel sets of the line for which points have measure zero, and n functions that are integrable on [0, 1] with respect to the total variation of μ, there are r ≤ n and 0 = ξ₀ < … < ξᵣ₊₁ = 1 for which the alternating sums of the integrals vanish. The common sign of the sums differs from the paper. |
| Theorem B | `TopComb.exists_alternatesBetween_mulVec_eq_zero` | proved | For a real n × M matrix A with n < M there is a vector z with maximum norm 1 and Az = 0 that alternates between n indices. |
| Theorem B, the alternation property | `TopComb.HobbyRice.alternatesBetween_iff` | proved | The definition used in Lean, with the number of the chosen indices before a given one, agrees with the definition by the stretches between consecutive indices. |
| Theorem A, cut points | `TopComb.hobby_rice_measure` | proved-weaker | For a finite measure μ on the line without atoms and n functions that are μ-integrable on (0, 1] there are cuts 0 = c₀ ≤ … ≤ c_{n+1} = 1 for which the alternating sums of the integrals vanish. The paper allows a real measure, which may take negative values; Lean has a nonnegative one. |
| Theorem A, counter form | `TopComb.hobby_rice_measure_counter` | proved-weaker | The sign is (−1)^g for a monotone function g with values in {0, …, n}; μ is nonnegative. |
| Theorem A, measures on the line | `TopComb.hobby_rice_measure_line` | proved-weaker | The counter form for a finite nonatomic nonnegative measure on the whole line. |
| Theorem A, larger σ-algebras | `TopComb.hobby_rice_measure_of_borel_le` | proved-weaker | The cut form for a finite nonnegative measure on any σ-algebra that contains the Borel sets, with points of measure zero. |
| Theorem A for Lebesgue measure, partition form | `TopComb.exists_signed_integral_partition` | proved-weaker | There are 0 = t₀ ≤ … ≤ t_{n+1} = 1 and signs εᵢ = ±1 such that ∑ᵢ εᵢ ∫ f over [tᵢ, tᵢ₊₁] vanishes for each function f. |
| Theorem A for Lebesgue measure, sign function | `TopComb.hobby_rice_sign` | proved-weaker | A measurable function with values ±1 and at most n changes of sign annihilates all n functions. |
| Theorem A for Lebesgue measure, counter form | `TopComb.hobby_rice` | proved-weaker | The sign is (−1)^g for a monotone function g with values in {0, …, n}. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.hobby_rice_signedMeasure` | [Lean file](../../lib/TopComb/HobbyRice/SignedMeasure.lean) | [Audit](../../lib/Audit/HobbyRiceSignedMatrix.lean) |
| `TopComb.exists_alternatesBetween_mulVec_eq_zero` | [Lean file](../../lib/TopComb/HobbyRice/MatrixVersion.lean) | [Audit](../../lib/Audit/HobbyRiceSignedMatrix.lean) |
| `TopComb.HobbyRice.alternatesBetween_iff` | [Lean file](../../lib/TopComb/HobbyRice/MatrixVersion.lean) | [Audit](../../lib/Audit/HobbyRiceSignedMatrix.lean) |
| `TopComb.hobby_rice_measure` | [Lean file](../../lib/TopComb/HobbyRice/Measure.lean) | [Audit](../../lib/Audit/HobbyRiceMeasure.lean) |
| `TopComb.hobby_rice_measure_counter` | [Lean file](../../lib/TopComb/HobbyRice/Measure.lean) | [Audit](../../lib/Audit/HobbyRiceMeasure.lean) |
| `TopComb.hobby_rice_measure_line` | [Lean file](../../lib/TopComb/HobbyRice/Measure.lean) | [Audit](../../lib/Audit/HobbyRiceMeasure.lean) |
| `TopComb.hobby_rice_measure_of_borel_le` | [Lean file](../../lib/TopComb/HobbyRice/Measure.lean) | [Audit](../../lib/Audit/HobbyRiceMeasure.lean) |
| `TopComb.exists_signed_integral_partition` | [Lean file](../../lib/TopComb/HobbyRice/Cuts.lean) | [Audit](../../lib/Audit/HobbyRice.lean) |
| `TopComb.hobby_rice_sign` | [Lean file](../../lib/TopComb/HobbyRice/Theorem.lean) | [Audit](../../lib/Audit/HobbyRice.lean) |
| `TopComb.hobby_rice` | [Lean file](../../lib/TopComb/HobbyRice/Theorem.lean) | [Audit](../../lib/Audit/HobbyRice.lean) |

## Differences from the paper

Theorem A for measures of any sign is derived from the case of nonnegative measures: the total
variation of μ takes the place of μ, and the functions are multiplied by the density ±1 of μ. The
other results on Theorem A have nonnegative measures and n cut points that may coincide.

The proof assigns to a point x of the n-sphere the intervals of length xᵢ² with the signs of xᵢ; the
paper uses the lengths |xᵢ| on the sphere of the ℓ₁ norm. The general measure is obtained from
Lebesgue measure by a quantile function.

Theorem B is derived from the theorem for step functions on [0, 1]; the entries of z are the mean
values of the sign function on M intervals of equal length.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- https://doi.org/10.1090/S0002-9939-1976-0425470-0 (journal text, complete)
