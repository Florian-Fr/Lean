# A counterexample to the table conjecture on the sphere

Pablo Soberón, *A counterexample to the table conjecture on the sphere*, research note,
hexagon:2610.00484v1 (2026).

Source: https://hexagonmath.org/pdf/2610.00484v1 — https://hexagonmath.org/pdf/2610.00484v1

Formalized in this collection; the authors of the paper were not involved.

The table conjecture of Matschke says that for every continuous real function on the sphere and
every square with its vertices on the sphere, some rotation of the square has all four vertices on
one level of the function. The note gives a cubic polynomial and a square for which no rotation has
this property. Theorem 1 with its proof in Section 2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.SphereTable.not_constant` | proved | The function 14z³ − 6z + y + xz is not constant on the four points (±√3, ±√3, 1)/√7 after any rotation. |
| Theorem 1 and Conjecture 1 | `TopComb.SphereTable.counterexample` | proved | The restriction of this function to the unit sphere is continuous and does not have the property in the table conjecture for this square. |
| Theorem 1, the square | `TopComb.SphereTable.square_on_sphere` | proved | The four points lie on the unit sphere. |
| Theorem 1, side lengths | `TopComb.SphereTable.corner_dist_sq` | proved | The squared distances of the four points are 12/7 for two neighbors and 24/7 for two opposite points. |
| Section 2, equation (2) | `TopComb.SphereTable.coefficients` | proved | If the function has the same value at the four vertices, three equations for the entries of the rotation matrix hold. |
| Section 2, bound for \|rs\| | `TopComb.SphereTable.product_small` | proved | These equations imply \|rs\| < 1/8. |
| Section 2, determinant | `TopComb.SphereTable.det_zero` | proved | The equations with the orthogonality relations are a linear system with a nonzero solution, so that its determinant vanishes. |
| Section 2, equations (4) and (5) | `TopComb.SphereTable.det_pos` | proved | The determinant is positive if \|rs\| < 1/8. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.SphereTable.not_constant` | [Lean file](../../lib/TopComb/SphereTable/Counterexample.lean) | [Audit](../../lib/Audit/SphereTable.lean) |
| `TopComb.SphereTable.counterexample` | [Lean file](../../lib/TopComb/SphereTable/Counterexample.lean) | [Audit](../../lib/Audit/SphereTable.lean) |
| `TopComb.SphereTable.square_on_sphere` | [Lean file](../../lib/TopComb/SphereTable/Square.lean) | [Audit](../../lib/Audit/SphereTable.lean) |
| `TopComb.SphereTable.corner_dist_sq` | [Lean file](../../lib/TopComb/SphereTable/Square.lean) | [Audit](../../lib/Audit/SphereTable.lean) |
| `TopComb.SphereTable.coefficients` | [Lean file](../../lib/TopComb/SphereTable/Coefficients.lean) | [Audit](../../lib/Audit/SphereTable.lean) |
| `TopComb.SphereTable.product_small` | [Lean file](../../lib/TopComb/SphereTable/Coefficients.lean) | [Audit](../../lib/Audit/SphereTable.lean) |
| `TopComb.SphereTable.det_zero` | [Lean file](../../lib/TopComb/SphereTable/Determinant.lean) | [Audit](../../lib/Audit/SphereTable.lean) |
| `TopComb.SphereTable.det_pos` | [Lean file](../../lib/TopComb/SphereTable/Determinant.lean) | [Audit](../../lib/Audit/SphereTable.lean) |

## Differences from the paper

The formal proof follows Section 2 of the note. It estimates the square of the norm of the
perturbation directly, where the note uses the triangle inequality.


## Not formalized

- Section 3 on the choice of the function and on the search for its parameters.

## Sources consulted

- P. Soberón, A counterexample to the table conjecture on the sphere, hexagonmath.org 2610.00484v1
  (full text)
