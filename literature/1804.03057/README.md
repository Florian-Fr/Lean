# Convex fair partitions into an arbitrary number of pieces

Arseniy Akopyan, Sergey Avvakumov, Roman Karasev, *Convex fair partitions into an arbitrary number
of pieces*, Adv. Math. (2026).

Source: arXiv:1804.03057 — https://arxiv.org/abs/1804.03057

Formalized in this collection; the authors of the paper were not involved.

Every convex body in the plane can be partitioned into m convex parts of equal area and equal
perimeter, for every m ≥ 1. In dimension d there are partitions into m convex parts on which d - 1
measures and one continuous function are equal. Theorems 1.1 and 7.1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.ConvexEquipartitions.exists_convex_partition_area_perimeter` | proved | For every m ≥ 1 a convex body with interior points in the plane is the union of m convex bodies with disjoint interiors, equal area and equal perimeter. The perimeter is the length of the boundary. |
| Theorem 7.1 | `TopComb.ConvexEquipartitions.exists_convex_fair_partition` | proved | For d ≥ 2, d - 1 measures with densities, a real function that is continuous on the convex bodies with interior points in K, and every m ≥ 1: K is the union of m convex bodies with disjoint interiors, on which each measure and the function have equal values. |
| Theorem 7.1, surface area | `TopComb.ConvexEquipartitions.exists_convex_fair_partition_volume_surfaceArea` | proved | The case of the volume and the surface area. |
| Section 5, continuity of the parts | `TopComb.FullBody.continuous_equalPart` | proved | The parts of equal measure of a convex body in the power diagram of n different sites depend continuously on the body and the sites, in the Hausdorff distance. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.ConvexEquipartitions.exists_convex_partition_area_perimeter` | [Lean file](../../lib/TopComb/ConvexEquipartitions/FairPartitions.lean) | [Audit](../../lib/Audit/ConvexFairPartitions.lean) |
| `TopComb.ConvexEquipartitions.exists_convex_fair_partition` | [Lean file](../../lib/TopComb/ConvexEquipartitions/FairPartitions.lean) | [Audit](../../lib/Audit/ConvexFairPartitions.lean) |
| `TopComb.ConvexEquipartitions.exists_convex_fair_partition_volume_surfaceArea` | [Lean file](../../lib/TopComb/ConvexEquipartitions/FairPartitions.lean) | [Audit](../../lib/Audit/ConvexFairPartitions.lean) |
| `TopComb.FullBody.continuous_equalPart` | [Lean file](../../lib/TopComb/PowerDiagrams/ConvexBodyParts.lean) | [Audit](../../lib/Audit/PowerDiagrams.lean) |

## Differences from the paper

The measures in Theorem 7.1 may be zero on K.

The argument for multivalued functions is different. A closed set that every path from the lower to
the upper end meets takes the place of the count of intersections modulo p, and the argument uses
the zeros of equivariant maps on the product of the configuration space and an interval.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- arXiv:1804.03057v9 (full text)
