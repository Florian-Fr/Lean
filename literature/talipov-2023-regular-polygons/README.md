# Gromov–Hausdorff distance between vertex sets of regular polygons inscribed in a given circle

Talant Talipov, *Gromov–Hausdorff distance between vertex sets of regular polygons inscribed in a
given circle*, Moscow Univ. Math. Bull. 78 (2023), 130–135.

Source: doi:10.3103/S0027132223030075 — https://arxiv.org/abs/2210.09971

Formalized in this collection; the authors of the paper were not involved.

Gromov–Hausdorff distances between the vertex sets of regular polygons in a circle with the arc
length metric. All theorems of the paper.

Formalization: Library module TopComb.GromovHausdorff.RegularPolygon.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.1 | `TopComb.correspondenceEGHDist_regularPolygon_of_dvd` | proved | The distance between the vertex sets of the regular m-gon and n-gon with the arc length metric if m divides n. |
| Theorem 3.2 | `TopComb.correspondenceEGHDist_regularPolygon_two` | proved | The distance to the vertex set of the 2-gon. |
| Theorem 3.3 | `TopComb.correspondenceEGHDist_regularPolygon_three` | proved | The distance to the vertex set of the regular triangle. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.correspondenceEGHDist_regularPolygon_of_dvd` | [Lean file](../../lib/TopComb/GromovHausdorff/RegularPolygon.lean) | [Audit](../../lib/Audit/GromovHausdorffRegularPolygon.lean) |
| `TopComb.correspondenceEGHDist_regularPolygon_two` | [Lean file](../../lib/TopComb/GromovHausdorff/RegularPolygon.lean) | [Audit](../../lib/Audit/GromovHausdorffRegularPolygon.lean) |
| `TopComb.correspondenceEGHDist_regularPolygon_three` | [Lean file](../../lib/TopComb/GromovHausdorff/RegularPolygon.lean) | [Audit](../../lib/Audit/GromovHausdorffRegularPolygon.lean) |

## Differences from the paper

The vertex sets are finite subgroups of the circle ℝ/2πℤ with its quotient metric, which is the arc
length metric.

The proofs of the lower bounds differ from those of the paper.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- https://arxiv.org/abs/2210.09971
