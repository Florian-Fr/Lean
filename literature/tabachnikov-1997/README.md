# On functions with zero mean over a finite group

S. Tabachnikov, *On functions with zero mean over a finite group*, Functional Analysis and Its
Applications 31 (1), 73–74; Russian original: Funktsional’nyi Analiz i ego Prilozheniya 31 (1),
93–94 (1997).

Source: doi:10.1007/BF02466011 — https://doi.org/10.1007/BF02466011

Formalized in this collection; the authors of the paper were not involved.

A function whose averages over a finite group of measure-preserving maps vanish is nonpositive on a
set of relative measure at least one over the order of the group; with consequences for
trigonometric polynomials and for polynomials on spheres and tori. The bound for finite groups, its
use for trigonometric polynomials in one variable, and the version for Chebyshev systems.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2 | `TopComb.measure_univ_le_card_mul_measure_nonpos` | proved | If a finite group G preserves μ and the translates of f have sum zero almost everywhere, then μ(X) ≤ \|G\| μ{f ≤ 0}. |
| Theorem 2, nonnegative set | `TopComb.measure_univ_le_card_mul_measure_nonneg` | proved | The same for {f ≥ 0}. |
| Theorem 2, families of measure-preserving maps | `TopComb.measure_univ_le_card_mul_measure_nonneg_of_sum` | proved | The bound for finitely many measure-preserving maps, assuming only a nonnegative sum. |
| Theorem 3, trigonometric polynomials | `TopComb.le_measure_nonneg_trigPoly` | proved-weaker | A trigonometric polynomial without frequencies divisible by m is nonnegative on a set of measure at least 1/m of the circle. The paper has all functions whose Fourier series has no such frequency, and the set where the function is nonpositive; this is the statement for −f. |
| Theorem 3, the bound is attained | `TopComb.isLeast_measure_nonneg_trigPoly` | proved | Among trigonometric polynomials of degree at most d with mean zero the least relative measure of the set where the polynomial is nonnegative is 1/(d + 1). |
| Remark after Theorem 4, Chebyshev systems | `TopComb.le_measure_nonneg_of_chebyshev` | proved-weaker | The bound 1/n for functions with mean zero in a space of continuous functions on the circle that is invariant under the rotation by a full turn over n and in which every nonconstant function takes every value at most 2(n − 1) times. The paper assumes that every nonzero function of the system has at most 2(n − 1) zeros with multiplicity. |
| Finite groups acting on finite sets | `TopComb.exists_sum_smul_eq_zero_card_nonneg` | proved | An addition: equality occurs in the bound of Theorem 2. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.measure_univ_le_card_mul_measure_nonpos` | [Lean file](../../lib/TopComb/Circle/ZeroMeanMeasure.lean) | [Audit](../../lib/Audit/ZeroMeanMeasure.lean) |
| `TopComb.measure_univ_le_card_mul_measure_nonneg` | [Lean file](../../lib/TopComb/Circle/ZeroMeanMeasure.lean) | [Audit](../../lib/Audit/ZeroMeanMeasure.lean) |
| `TopComb.measure_univ_le_card_mul_measure_nonneg_of_sum` | [Lean file](../../lib/TopComb/Circle/ZeroMeanMeasure.lean) | [Audit](../../lib/Audit/ZeroMeanMeasure.lean) |
| `TopComb.le_measure_nonneg_trigPoly` | [Lean file](../../lib/TopComb/Circle/ZeroMeanMeasure.lean) | [Audit](../../lib/Audit/ZeroMeanMeasure.lean) |
| `TopComb.isLeast_measure_nonneg_trigPoly` | [Lean file](../../lib/TopComb/Circle/ZeroMeanMeasure.lean) | [Audit](../../lib/Audit/ZeroMeanMeasure.lean) |
| `TopComb.le_measure_nonneg_of_chebyshev` | [Lean file](../../lib/TopComb/Circle/ZeroMeanMeasure.lean) | [Audit](../../lib/Audit/ZeroMeanMeasure.lean) |
| `TopComb.exists_sum_smul_eq_zero_card_nonneg` | [Lean file](../../lib/TopComb/Circle/ZeroMeanMeasure.lean) | [Audit](../../lib/Audit/ZeroMeanMeasure.lean) |

## Differences from the paper

In Theorem 8 the index sets I with at most one element must be left out: for them skew symmetry in
the variables of I is no condition, and with I = {1} and both factors equal to 1 the function is
constant and positive. For index sets with at least two elements the averages over the symmetric
group vanish and the bound 1/n! follows from Theorem 2.

Lean assumes in Theorem 2 that the averages vanish almost everywhere.


## Not formalized

- Theorem 1 (Arnold): a trigonometric polynomial of degree n with mean zero and exactly two changes
  of sign has arcs whose ratio is at least 1/n, and the polynomial with equality is unique up to a
  factor and a rotation.
- Theorem 3 for functions that are not trigonometric polynomials.
- Theorem 4: in the case of equality in Theorem 3 for a trigonometric polynomial of degree N, the
  set where it is negative has at most N/(n − 1) components.
- Theorems 6 and 7: the bounds for real parts of polynomials on the unit sphere of ℂᵏ and for
  trigonometric polynomials on tori.
- Theorem 8, with index sets of at least two elements.

## Sources consulted

- Funktsional’nyi Analiz i ego Prilozheniya 31 (1) (1997), 93–94 (Russian original, complete)
- https://pure.psu.edu/en/publications/on-functions-with-zero-mean-over-a-finite-group/
  (bibliographic data)
