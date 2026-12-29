# Über den kleinsten Kreis, der eine ebene Figur einschließt

H. W. E. Jung, *Über den kleinsten Kreis, der eine ebene Figur einschließt*, Journal für die reine
und angewandte Mathematik 137, 310–313 (1910).

Source: doi:10.1515/crll.1910.137.310 — https://gdz.sub.uni-goettingen.de/de/id/PPN243919689_0137?tify=%7B%22pages%22%3A%5B316%2C317%5D%7D

Formalized in this collection; the authors of the paper were not involved.

The least radius sufficient for every planar set of diameter one is 1/√3. Problem I with the
reduction to triples of points and uniqueness, the optimal bound and example in II, and an
additional equality criterion.

Formalization: TopComb, Jung library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| I, p. 311, uniqueness | `TopComb.Jung.isCircumcenter_unique` | proved | Circumcenters of a bounded nonempty set in Euclidean space are unique when they exist. |
| I, p. 311, two and three points | `TopComb.Jung.isCircumcenter_pair` | proved | The smallest ball that contains two points has the midpoint as its center. |
| I, p. 311, triangles that are not acute | `TopComb.Jung.isCircumcenter_triple_of_pi_div_two_le_angle` | proved | If a triangle has a right or obtuse angle, the smallest circle has the opposite side as diameter. |
| I, p. 311, acute triangles | `TopComb.Jung.dist_eq_circumradius_of_acute` | proved | The smallest circle of an acute triangle passes through the three vertices. |
| I, p. 311, points on the smallest circle | `TopComb.Jung.exists_diameter_or_acute_triangle` | proved | On the smallest circle of a compact plane set with at least two points there are two points that are the ends of a diameter, or three points that form an acute triangle. |
| I, p. 311, converse | `TopComb.Jung.isCircumcenter_of_mem_convexHull` | proved | A ball that contains the set is the smallest one if its center lies in the convex hull of the points of the set on its boundary. |
| I, p. 311, the largest circle of the triples, radius | `TopComb.Jung.isGreatest_circumradius_card_eq` | proved | For a compact set in dimension n with at least n+1 points, the largest circumradius of the subsets with n+1 points is the circumradius of the set; Jung has n = 2 and finite sets. |
| I, p. 311, the largest circle of the triples, circle | `TopComb.Jung.isCircumcenter_iff_of_card_eq` | proved | The smallest ball of a subset with n+1 points and the largest circumradius is the smallest ball of the set. |
| II, pp. 312–313, with the proof of the paper | `TopComb.Jung.circumradius_le_of_acute_triangle` | proved | The radius of the smallest circle of a compact plane set with at least two points is at most its diameter divided by √3. The proof takes the acute triangle on the smallest circle and a side opposite to an angle of at least 60°. |
| II, p. 313, equality, with the proof of the paper | `TopComb.Jung.exists_equilateral_of_circumradius_eq` | proved | In the case of equality the compact set contains the vertices of an equilateral triangle whose sides are equal to the diameter. |
| II, p. 312, the sides of the triangle | `TopComb.Jung.dist_eq_two_mul_mul_sin_angle` | proved | A side of a triangle in the plane is 2R times the sine of the opposite angle, where R is the radius of the circle through the vertices. |
| II, pp. 312–313 | `TopComb.Jung.exists_enclosing_disk` | proved | A nonempty bounded planar set of diameter D lies in a closed disk of radius D/√3. |
| II, p. 313, sharpness | `TopComb.Jung.equilateral_sharp` | proved | The equilateral example has side √3 and circumradius 1 in Lean, a rescaling of Jung’s unit-side triangle. |
| Further consequence of the extremal argument | `TopComb.Jung.planar_jung_eq_iff` | proved | For D > 0 equality holds precisely if the closure contains an equilateral triple of side D. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Jung.isCircumcenter_unique` | [Lean file](../../lib/TopComb/Riemannian/Jung/Euclidean.lean) | [Audit](../../lib/Audit/Riemannian.lean) |
| `TopComb.Jung.isCircumcenter_pair` | [Lean file](../../lib/TopComb/Convex/SmallestDisk.lean) | [Audit](../../lib/Audit/SmallestDisk.lean) |
| `TopComb.Jung.isCircumcenter_triple_of_pi_div_two_le_angle` | [Lean file](../../lib/TopComb/Convex/SmallestDisk.lean) | [Audit](../../lib/Audit/SmallestDisk.lean) |
| `TopComb.Jung.dist_eq_circumradius_of_acute` | [Lean file](../../lib/TopComb/Convex/SmallestDisk.lean) | [Audit](../../lib/Audit/SmallestDisk.lean) |
| `TopComb.Jung.exists_diameter_or_acute_triangle` | [Lean file](../../lib/TopComb/Convex/SmallestDisk.lean) | [Audit](../../lib/Audit/SmallestDisk.lean) |
| `TopComb.Jung.isCircumcenter_of_mem_convexHull` | [Lean file](../../lib/TopComb/Convex/SmallestDisk.lean) | [Audit](../../lib/Audit/SmallestDisk.lean) |
| `TopComb.Jung.isGreatest_circumradius_card_eq` | [Lean file](../../lib/TopComb/Convex/SmallestDisk.lean) | [Audit](../../lib/Audit/SmallestDisk.lean) |
| `TopComb.Jung.isCircumcenter_iff_of_card_eq` | [Lean file](../../lib/TopComb/Convex/SmallestDisk.lean) | [Audit](../../lib/Audit/SmallestDisk.lean) |
| `TopComb.Jung.circumradius_le_of_acute_triangle` | [Lean file](../../lib/TopComb/Convex/AcuteTriangleJung.lean) | [Audit](../../lib/Audit/AcuteTriangleJung.lean) |
| `TopComb.Jung.exists_equilateral_of_circumradius_eq` | [Lean file](../../lib/TopComb/Convex/AcuteTriangleJung.lean) | [Audit](../../lib/Audit/AcuteTriangleJung.lean) |
| `TopComb.Jung.dist_eq_two_mul_mul_sin_angle` | [Lean file](../../lib/TopComb/Convex/AcuteTriangleJung.lean) | [Audit](../../lib/Audit/AcuteTriangleJung.lean) |
| `TopComb.Jung.exists_enclosing_disk` | [Lean file](../../lib/TopComb/Riemannian/Jung/PlanarJung.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.Jung.equilateral_sharp` | [Lean file](../../lib/TopComb/Riemannian/Jung/PlanarJung.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.Jung.planar_jung_eq_iff` | [Lean file](../../lib/TopComb/Riemannian/Jung/PlanarJung.lean) | [Audit](../../lib/Audit/Literature.lean) |

## Differences from the paper

Problem I treats the finite minimum enclosing circle. Jung counts the circumference as part of the
disk, but excludes the degenerate circle in the singleton case. Lean permits radius zero. The
statements on triples are proved for compact sets, and with n+1 points in dimension n.

In II Jung first takes a finite point system and ends on p. 313 by indicating the extension to
infinitely many bounded points. Page 312 bounds the radius by a/(2 sin α) for a longest side a ≤ 1
and opposite angle 60° ≤ α < 90° in the acute case. Equality forces a = 1 and α = 60°. Page 313
gives the equilateral example. The equivalence involving the closure is a strengthening in Lean.

The general bound in Jung (1901) already implies the planar upper bound. This record concerns the
separate planar argument and attainer, and does not credit Jung twice for the same Lean declaration.

For compact sets Problem II is proved with the argument of the paper. The statements for bounded
sets, with the closure in the case of equality, have another proof, by the inequality for all
dimensions.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- https://gdz.sub.uni-goettingen.de/de/id/PPN243919689_0137?tify=%7B%22pages%22%3A%5B316%2C317%5D%7D
  (journal scan, problem I, pp. 310–311, problem II and final statement, pp. 312–313)
