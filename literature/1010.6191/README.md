# Balanced Convex Partitions of Measures in ℝ^d

Pablo Soberón, *Balanced Convex Partitions of Measures in ℝ^d*, Mathematika 58 (2012), 71–76.

Source: arXiv:1010.6191 — https://arxiv.org/abs/1010.6191

Formalized in this collection; the authors of the paper were not involved.

If d nice measures on ℝ^d have the total mass k, then there is a partition of ℝ^d into k convex
parts that have measure 1 for each of them. The statement for d - 1 measures on the sphere and
convex cones follows. Theorem 1 and Corollary 1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.ManyMeasures.exists_isConvexPartition_measure_eq_one` | proved | Any d ≥ 1 finite measures on ℝ^d with densities and total mass k have a common partition into k closed convex parts of measure 1. |
| Theorem 1, all total masses | `TopComb.ManyMeasures.exists_isConvexPartition_forall_measure_eq` | proved | At most d finite measures on ℝ^d with densities have a common convex equipartition into n parts, for every n ≥ 1. |
| Corollary 1 | `TopComb.ManyMeasures.exists_properCone_partition_sphere_eq_one` | proved | Any d ≥ 1 measures on the unit sphere of ℝ^(d+1) with densities and total mass k have a common partition into k closed convex cones of measure 1. |
| Corollary 1, all total masses | `TopComb.ManyMeasures.exists_properCone_partition_sphere` | proved | The statement for finite measures of arbitrary total mass, with the fraction 1 / k in every cone. |
| Proof of Corollary 1 | `TopComb.ManyMeasures.exists_properCone_partition` | proved | Any d finite measures on ℝ^(d+1) with densities have a common equipartition into k closed convex cones with apex at the origin. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.ManyMeasures.exists_isConvexPartition_measure_eq_one` | [Lean file](../../lib/TopComb/ManyMeasures/SphereEquipartition.lean) | [Audit](../../lib/Audit/BalancedConvexPartitions.lean) |
| `TopComb.ManyMeasures.exists_isConvexPartition_forall_measure_eq` | [Lean file](../../lib/TopComb/ManyMeasures/CommonEquipartition.lean) | [Audit](../../lib/Audit/BalancedConvexPartitions.lean) |
| `TopComb.ManyMeasures.exists_properCone_partition_sphere_eq_one` | [Lean file](../../lib/TopComb/ManyMeasures/SphereEquipartition.lean) | [Audit](../../lib/Audit/BalancedConvexPartitions.lean) |
| `TopComb.ManyMeasures.exists_properCone_partition_sphere` | [Lean file](../../lib/TopComb/ManyMeasures/SphereEquipartition.lean) | [Audit](../../lib/Audit/BalancedConvexPartitions.lean) |
| `TopComb.ManyMeasures.exists_properCone_partition` | [Lean file](../../lib/TopComb/ManyMeasures/SphereEquipartition.lean) | [Audit](../../lib/Audit/BalancedConvexPartitions.lean) |

## Differences from the paper

Only finite measures with densities are needed; a bounded support and positive measure of the open
subsets of the support are not assumed.

Prime factors are treated with partitions into parts of equal measure and a theorem on equivariant
maps for prime powers; the paper uses degenerate configurations of sites and the theorem of Dold.

Corollary 1 is stated for the sphere in ℝ^(d+1) and d measures.


## Not formalized

- Lemma 1 of the paper, on partitions into parts of integral measure, is not needed in this proof
  and is not stated.

## Sources consulted

- arXiv:1010.6191v2 (full text)
