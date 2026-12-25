# Über den Variabilitätsbereich der Fourier’schen Konstanten von positiven harmonischen Funktionen

C. Carathéodory, *Über den Variabilitätsbereich der Fourier’schen Konstanten von positiven
harmonischen Funktionen*, Rendiconti del Circolo Matematico di Palermo 32, 193–217 (1911).

Source: doi:10.1007/BF03014795 — https://zenodo.org/records/1428450

Formalized in this collection; the authors of the paper were not involved.

The Fourier constants of the positive harmonic functions with value 1/2 at the center form the
convex hull of the trigonometric moment curve; a boundary point belongs to exactly one such
function, a combination of at most n Poisson kernels. §12(b)–(d) on boundary points, for all
probability measures, and the statements on positive harmonic functions.

Formalization: ZeroMeanRoots, paper package 2503.19729.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| §12(b)–(c), p. 203 | `ZeroMeanRoots.mem_frontier_trigMomentBody_iff` | proved | For d ≥ 1 a point lies on the boundary exactly when it has a probability representation on at most d points. |
| §12(d), pp. 203–204 (point masses) | `ZeroMeanRoots.boundary_exists_unique` | proved | The boundary representation is unique among all finitely supported probability weights. |
| §12(d), pp. 203–204 (all distributions) | `ZeroMeanRoots.measure_eq_of_frontier` | proved | A boundary point is the moment vector of exactly one Borel probability measure on the circle, and this measure has at most d atoms and no other part. |
| Moments of distributions | `ZeroMeanRoots.mem_trigMomentBody_iff_exists_measure` | proved | The moment vectors of the probability measures form the convex hull of the curve. |
| Range of the Fourier constants | `ZeroMeanRoots.mem_trigMomentBody_iff_exists_harmonic` | proved | A point lies in the convex hull of the curve iff it consists of the first d pairs of Fourier constants of a positive harmonic function on the open unit disk with value 1/2 at 0. |
| Uniqueness for boundary points | `ZeroMeanRoots.exists_eq_sum_poissonKernel_of_frontier` | proved | For a boundary point there is exactly one such function, half a convex combination of at most d Poisson kernels. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `ZeroMeanRoots.mem_frontier_trigMomentBody_iff` | [Lean file](../../papers/2503.19729/ZeroMeanRoots/TrigMoments.lean) | [Audit](../../papers/2503.19729/Audit.lean) |
| `ZeroMeanRoots.boundary_exists_unique` | [Lean file](../../papers/2503.19729/ZeroMeanRoots/TrigMoments.lean) | [Audit](../../papers/2503.19729/Audit.lean) |
| `ZeroMeanRoots.measure_eq_of_frontier` | [Lean file](../../papers/2503.19729/ZeroMeanRoots/PositiveHarmonic.lean) | [Audit](../../papers/2503.19729/Audit.lean) |
| `ZeroMeanRoots.mem_trigMomentBody_iff_exists_measure` | [Lean file](../../papers/2503.19729/ZeroMeanRoots/PositiveHarmonic.lean) | [Audit](../../papers/2503.19729/Audit.lean) |
| `ZeroMeanRoots.mem_trigMomentBody_iff_exists_harmonic` | [Lean file](../../papers/2503.19729/ZeroMeanRoots/PositiveHarmonic.lean) | [Audit](../../papers/2503.19729/Audit.lean) |
| `ZeroMeanRoots.exists_eq_sum_poissonKernel_of_frontier` | [Lean file](../../papers/2503.19729/ZeroMeanRoots/PositiveHarmonic.lean) | [Audit](../../papers/2503.19729/Audit.lean) |

## Differences from the paper

Put θ = 2πt in (8). In (1) the constant term is 1/2. The coordinates in §13 are the averages of
cos(jθ) and sin(jθ) with positive weights summing to one. Thus no factor of 2 or π is needed in the
Lean moments. Lean orders the coordinates by frequency.

The proof uses the Herglotz representation of holomorphic functions with nonnegative real part,
which is in TauCeti.

The separate declaration trig_quadrature gives d + 1 nodes throughout the body. For an interior
point extend the segment from a point of the curve through the interior point to the boundary and
apply (c). This is a consequence, not one of the assertions (b)–(d).


## Not formalized

- The sections of the paper that are not on the body of the Fourier constants.

## Sources consulted

- https://zenodo.org/records/1428450 (German scan, p. 193, (1), pp. 202–204, (8), §12(b)–(e) and
  §13)
- https://denisevellachemla.eu/ref-Caratheodory-1911-en-anglais.pdf (N. J. Williams translation, pp.
  1 and 9–11, original pagination 193, 202–204, equations (1), (8) and §12(b)–(d))
