# Distinct distances on two lines

Micha Sharir, Adam Sheffer, József Solymosi, *Distinct distances on two lines*, Journal of
Combinatorial Theory, Series A 120 (2013), no. 7, 1732–1736.

Source: arXiv:1302.3081 — https://arxiv.org/abs/1302.3081

Formalized in this collection; the authors of the paper were not involved.

The paper bounds from below the number of distinct distances between n points on one line of the
plane and m points on another line, if the lines are neither parallel nor orthogonal. The bound is
of order min(n^(2/3) m^(2/3), n², m²), and hence of order m^(4/3) for m points on each line, which
improves the exponent 5/4 of Elekes. Theorem 1.1, Corollary 1.2, and the examples for parallel and
orthogonal lines.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.Incidences.min_le_card_distances_two_lines` | proved | There is a constant c > 0 such that n points on a line and m points on another line, neither parallel nor orthogonal to the first, determine at least c min(n^(2/3) m^(2/3), n², m²) distinct distances. |
| Corollary 1.2 | `TopComb.Incidences.rpow_le_card_distances_two_lines` | proved | For m points on each of the two lines there are at least c m^(4/3) distinct distances. |
| Theorem 1.1, explicit form | `TopComb.Incidences.distanceBound_le` | proved | For points given by their signed distances from the intersection point of the lines the constant 1/171 suffices. |
| Section 2, quadruples | `TopComb.Incidences.card_equal_distances_le` | proved | For finite sets A and B of positive numbers the number of quadruples with equal distances is at most 7(\|A\|\|B\|)^(4/3) + 6\|A\|² + 6\|B\|². |
| Section 2, hyperbolas | `TopComb.Incidences.subsingleton_distanceHyperbola_inter` | proved | The parts u > a + b of two of the hyperbolas have at most one common point. |
| Section 1, parallel lines | `TopComb.Incidences.card_distances_parallel_le` | proved | On two parallel lines there are for every m sets of m points with at most m distinct distances. |
| Section 1, orthogonal lines | `TopComb.Incidences.card_distances_orthogonal_le` | proved | On two orthogonal lines there are for every m sets of m points with at most 2m distinct distances. |
| Section 1, the trivial lower bound | `TopComb.Incidences.card_le_two_mul_card_distancesBetween` | proved | A set of m points on a line has at least m/2 distinct distances from every nonempty set of points. |
| Incidences between points and curves | `TopComb.Incidences.card_incidences_curves_le` | proved | For n points and m simple curves in the plane that pairwise meet at most once there are at most 2^(5/3)(nm)^(2/3) + 4n + m incidences. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Incidences.min_le_card_distances_two_lines` | [Lean file](../../lib/TopComb/Incidences/DistancesTwoLines.lean) | [Audit](../../lib/Audit/DistancesTwoLines.lean) |
| `TopComb.Incidences.rpow_le_card_distances_two_lines` | [Lean file](../../lib/TopComb/Incidences/DistancesTwoLines.lean) | [Audit](../../lib/Audit/DistancesTwoLines.lean) |
| `TopComb.Incidences.distanceBound_le` | [Lean file](../../lib/TopComb/Incidences/DistancesTwoLines.lean) | [Audit](../../lib/Audit/DistancesTwoLines.lean) |
| `TopComb.Incidences.card_equal_distances_le` | [Lean file](../../lib/TopComb/Incidences/DistancesTwoLines.lean) | [Audit](../../lib/Audit/DistancesTwoLines.lean) |
| `TopComb.Incidences.subsingleton_distanceHyperbola_inter` | [Lean file](../../lib/TopComb/Incidences/DistancesTwoLines.lean) | [Audit](../../lib/Audit/DistancesTwoLines.lean) |
| `TopComb.Incidences.card_distances_parallel_le` | [Lean file](../../lib/TopComb/Incidences/DistancesTwoLines.lean) | [Audit](../../lib/Audit/DistancesTwoLines.lean) |
| `TopComb.Incidences.card_distances_orthogonal_le` | [Lean file](../../lib/TopComb/Incidences/DistancesTwoLines.lean) | [Audit](../../lib/Audit/DistancesTwoLines.lean) |
| `TopComb.Incidences.card_le_two_mul_card_distancesBetween` | [Lean file](../../lib/TopComb/Incidences/DistancesTwoLines.lean) | [Audit](../../lib/Audit/DistancesTwoLines.lean) |
| `TopComb.Incidences.card_incidences_curves_le` | [Lean file](../../lib/TopComb/Incidences/Curves.lean) | [Audit](../../lib/Audit/DistancesTwoLines.lean) |

## Differences from the paper

The constant is explicit, 1/171.

The paper applies a theorem of Pach and Sharir to hyperbolas that meet at most twice. The formal
proof uses coordinates in which the condition for equal distances is symmetric, and restricts each
hyperbola to a part on which two of them meet at most once. So the incidence bound for such curves
suffices.

The restriction to points on one side of the intersection point is carried out with the factor 9 in
the constant.

The number of distances contains the distance 0 if both sets contain the intersection point.


## Not formalized

- The incidence theorem of Pach and Sharir for curves with several intersections, quoted as Theorem
  2.1.
- The upper bounds of Elekes for two lines with the angle π/3, which are quoted in the introduction.

## Sources consulted

- arXiv:1302.3081v2 (full text)
