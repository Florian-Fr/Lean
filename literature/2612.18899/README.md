# Disproportionate families of convex partitions in the plane

Grace McCourt, Daniel McGinnis, Shira Zerbib, *Disproportionate families of convex partitions in the
plane*, preprint (2026).

Source: arXiv:2612.18899 — https://arxiv.org/abs/2612.18899

Formalized in this collection; the authors of the paper were not involved.

An n-wheel divides the plane into a convex polygon with n vertices and n unbounded regions between
rays that point away from a point inside the polygon. Every absolutely continuous probability
measure with bounded support has an n-wheel whose regions have any prescribed positive masses. The
same holds for wheels with four spokes whose quadrilateral is cut along a diagonal. Cobwebs consist
of two lines and a quadrilateral with its vertices on them. The four triangles can have mass c/4
each and the four outer regions mass (1 − c)/4 each, but not all positive masses occur. Families of
partitions that realize all positive masses can be nested. Theorems 1.2, 1.3, 1.4 and 1.5,
Proposition 4.3 and Lemma 5.1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `TopComb.WheelPartitions.wheel_partition` | proved | For every n ≥ 3, every absolutely continuous probability measure on the plane with bounded support and all positive masses with sum 1 there is an n-wheel whose regions have these masses. Every assignment of the masses to the regions occurs. |
| Theorem 1.2, geometry | `TopComb.WheelPartitions.Frame.Valid.isWheel` | proved | The regions of the construction are closed and convex, cover the plane, meet only in their boundaries and are given by a convex polygon and the rays away from an interior point. |
| Claim 2.1, for the family in the formal proof | `TopComb.WheelPartitions.vanishing_mass` | proved | The mass of a region tends to zero when its parameter tends to zero. |
| Application of the KKM theorem | `TopComb.WheelPartitions.prescribe` | proved | Continuous mass functions on the open simplex that vanish at the corresponding faces attain every positive vector with sum 1. |
| Theorem 1.2, with the definition of full disproportionality | `TopComb.NestedPartitions.full_wheels` | proved | The family of n-wheels is fully disproportionate. |
| Theorem 1.3 | `TopComb.DissectedWheel.prescribe` | proved | For every absolutely continuous probability measure with bounded support and six positive masses with sum 1 there is a diagonally dissected 4-wheel with these masses in the four outer regions and the two triangles. |
| Theorem 1.3, with the definition of full disproportionality | `TopComb.NestedPartitions.full_dissected` | proved | The family of diagonally dissected 4-wheels is fully disproportionate. |
| Theorem 1.4 | `TopComb.WheelPartitions.Cobweb.cobweb_partition` | proved | For every absolutely continuous probability measure on the plane and 0 < c < 1 there is a cobweb with mass c/4 in each of the four triangles and mass (1 − c)/4 in each of the four outer regions. |
| Theorem 1.4, rotation of two lines | `TopComb.WheelPartitions.Cobweb.rotating` | proved | The pairs of lines that divide the measure into four equal parts contain a compact connected family with two members that differ by a cyclic change of the labels. |
| Theorem 1.4, prescribed masses | `TopComb.WheelPartitions.Cobweb.exists_cobweb_of_quarters` | proved | Such a family contains a pair of lines that belongs to a cobweb with the prescribed masses. |
| Theorem 1.4, convex partition | `TopComb.NestedPartitions.cobweb_convex` | proved | The eight regions of a cobweb with positive masses form a convex partition. |
| Proposition 4.3 | `TopComb.WheelPartitions.Cobweb.no_cobweb` | proved | For the uniform measure on the unit disk no cobweb has the masses 1/16, 1/16, 1/16, 1/8 in the triangles and the complements to 1/4 in the outer regions. |
| Proposition 4.3, the masses | `TopComb.WheelPartitions.Cobweb.obstructed_positive` | proved | These eight masses are positive and have sum 1. |
| Lemma 5.1 | `TopComb.NestedPartitions.Full.cut` | proved | A region of positive mass can be cut by a partition from a fully disproportionate family into parts of any prescribed positive masses with the correct sum. |
| Theorem 1.5 | `TopComb.NestedPartitions.Tree.prescribe` | proved | For a finite rooted tree with a fully disproportionate family at each internal vertex, every positive mass vector on the leaves is realized by a nested convex partition. |
| Theorem 1.5, one step | `TopComb.NestedPartitions.Full.refine` | proved | Simultaneous refinement of all regions of a partition preserves full disproportionality. |
| Definition of convex partitions | `TopComb.NestedPartitions.common_boundary` | proved | Two regions of a convex partition meet only in their boundaries. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.WheelPartitions.wheel_partition` | [Lean file](../../lib/TopComb/WheelPartitions/Prescribe.lean) | [Audit](../../lib/Audit/WheelPartitions.lean) |
| `TopComb.WheelPartitions.Frame.Valid.isWheel` | [Lean file](../../lib/TopComb/WheelPartitions/Prescribe.lean) | [Audit](../../lib/Audit/WheelPartitions.lean) |
| `TopComb.WheelPartitions.vanishing_mass` | [Lean file](../../lib/TopComb/WheelPartitions/Prescribe.lean) | [Audit](../../lib/Audit/WheelPartitions.lean) |
| `TopComb.WheelPartitions.prescribe` | [Lean file](../../lib/TopComb/WheelPartitions/KKM.lean) | [Audit](../../lib/Audit/NestedPartitions.lean) |
| `TopComb.NestedPartitions.full_wheels` | [Lean file](../../lib/TopComb/NestedPartitions/Wheels.lean) | [Audit](../../lib/Audit/NestedPartitions.lean) |
| `TopComb.DissectedWheel.prescribe` | [Lean file](../../lib/TopComb/DissectedWheel/Prescribe.lean) | [Audit](../../lib/Audit/DissectedWheel.lean) |
| `TopComb.NestedPartitions.full_dissected` | [Lean file](../../lib/TopComb/NestedPartitions/Wheels.lean) | [Audit](../../lib/Audit/NestedPartitions.lean) |
| `TopComb.WheelPartitions.Cobweb.cobweb_partition` | [Lean file](../../lib/TopComb/WheelPartitions/PrescribeCobweb.lean) | [Audit](../../lib/Audit/Cobweb.lean) |
| `TopComb.WheelPartitions.Cobweb.rotating` | [Lean file](../../lib/TopComb/WheelPartitions/Rotating.lean) | [Audit](../../lib/Audit/Cobweb.lean) |
| `TopComb.WheelPartitions.Cobweb.exists_cobweb_of_quarters` | [Lean file](../../lib/TopComb/WheelPartitions/Cobweb.lean) | [Audit](../../lib/Audit/WheelPartitions.lean) |
| `TopComb.NestedPartitions.cobweb_convex` | [Lean file](../../lib/TopComb/NestedPartitions/Wheels.lean) | [Audit](../../lib/Audit/NestedPartitions.lean) |
| `TopComb.WheelPartitions.Cobweb.no_cobweb` | [Lean file](../../lib/TopComb/WheelPartitions/Obstruction.lean) | [Audit](../../lib/Audit/WheelPartitions.lean) |
| `TopComb.WheelPartitions.Cobweb.obstructed_positive` | [Lean file](../../lib/TopComb/WheelPartitions/Obstruction.lean) | [Audit](../../lib/Audit/WheelPartitions.lean) |
| `TopComb.NestedPartitions.Full.cut` | [Lean file](../../lib/TopComb/NestedPartitions/Refinement.lean) | [Audit](../../lib/Audit/NestedPartitions.lean) |
| `TopComb.NestedPartitions.Tree.prescribe` | [Lean file](../../lib/TopComb/NestedPartitions/Tree.lean) | [Audit](../../lib/Audit/NestedPartitions.lean) |
| `TopComb.NestedPartitions.Full.refine` | [Lean file](../../lib/TopComb/NestedPartitions/Tree.lean) | [Audit](../../lib/Audit/NestedPartitions.lean) |
| `TopComb.NestedPartitions.common_boundary` | [Lean file](../../lib/TopComb/NestedPartitions/Refinement.lean) | [Audit](../../lib/Audit/NestedPartitions.lean) |

## Differences from the paper

In Theorem 1.2 the vertices of the polygon lie on a parabola. The paper uses points on a circle and
dilates the polygon around the barycenter. Both proofs end with the theorem of Knaster, Kuratowski
and Mazurkiewicz.

In Theorem 1.3 a horizontal line first divides the measure in the correct proportion, and the masses
in the two half-planes are then prescribed separately with a common diagonal on this line. The paper
uses one family with five parameters. The formal statement gives a quadrilateral whose diagonal
between the two triangles is horizontal.

The proof of Theorem 1.4 works directly with the given measure. The paper first treats smooth
positive densities, where the pairs of lines are unique, and then passes to a limit. The formal
proof uses the connected family of all such pairs of lines and a regularized system of equations for
the lengths.

In the definition of a cobweb in the formal statements the labels may run in either direction around
the center. For Theorem 1.4 this makes no difference, and Proposition 4.3 becomes stronger.

In Theorem 1.5 the tree is an inductive structure. A leaf of a tree is given by a child of the root
and a leaf of the subtree at this child.


## Not formalized

- Lemma 3.1 for the family of quadrilaterals in the paper.
- Lemma 4.1 on the uniqueness and continuity of the pairs of lines, and Lemma 4.2 on the uniqueness
  of the lengths, for smooth positive densities.
- The supplement in Section 4 that the quadrilateral of the cobweb can be chosen with equal
  diagonals or with its vertices on a circle.

## Sources consulted

- arXiv:2612.18899v1 (full text)
