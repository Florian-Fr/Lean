# Convex equipartitions via equivariant obstruction theory

Pavle V. M. Blagojević, Günter M. Ziegler, *Convex equipartitions via equivariant obstruction
theory*, Israel J. Math. 200 (2014), 49–77.

Source: arXiv:1202.5504 — https://arxiv.org/abs/1202.5504

Formalized in this collection; the authors of the paper were not involved.

For a prime power n, every convex body in dimension d has a partition into n convex parts of equal
volume on which d - 1 given continuous functions of convex bodies are equal. The topological core:
an equivariant map from the configuration space of n points to the sphere of the (d - 1)-fold sum of
the reduced permutation representation exists if and only if n is not a prime power. Theorems 1.2,
1.3 and 1.4, Corollary 4.6, and Theorem 3.13 without the regular cell structure.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `TopComb.ConvexEquipartitions.exists_isSrMap_conf_SW_iff` | proved | For d, n ≥ 2 an equivariant map from the configurations of n different points of ℝ^d to the unit sphere of W_n^{⊕(d-1)} exists if and only if n is not a prime power. |
| Theorem 1.3 | `TopComb.ConvexEquipartitions.exists_partition_convexBody_forall_eq` | proved | For a prime power n and d ≥ 2 there is a partition of ℝ^d into n closed convex sets P i of equal measure such that each of the d - 1 functions has the same value on all parts K ∩ P i. Here K is a convex body, the measure has a density and the support K, and the functions are continuous on the convex bodies with interior points in K. The partition can be chosen as a power diagram. |
| Theorem 1.3, d = 2 | `TopComb.ConvexEquipartitions.exists_convexBodies_equal_area_perimeter` | proved | For a prime power n every convex body with interior points in the plane is the union of n convex bodies with disjoint interiors, equal area and equal perimeter. |
| Theorem 1.4 | `TopComb.ConvexEquipartitions.forall_exists_partition_iff_isPrimePow` | proved | For n, d ≥ 2 and a finite nonzero measure with a density: for all d - 1 continuous equivariant functions on the space of the partitions of ℝ^d into n convex sets of equal measure some partition makes the n values of each function equal if and only if n is a prime power. |
| Theorem 3.13 | `TopComb.ConvexEquipartitions.exists_equivariant_strongDeformationRetract` | proved-weaker | For d ≥ 1 and n ≥ 2 the configuration space of n points of ℝ^d has an equivariant strong deformation retraction onto a compact simplicial complex of dimension (d - 1)(n - 1) in W_n^{⊕d}, the realization of the order complex of the poset of cells. The poset has n! elements of dimension 0, n! of the top dimension and, for d ≥ 2, (n - 1) n! of the dimension below. That the poset is the face poset of a regular cell complex is not formalized. |
| Corollary 4.6 | `TopComb.ConvexEquipartitions.not_exists_isSubgroupMap_sylow_conf_SW` | proved | For a prime power n = p^k there is no map from the configuration space to the sphere that is equivariant for a p-Sylow subgroup of 𝔖_n. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.ConvexEquipartitions.exists_isSrMap_conf_SW_iff` | [Lean file](../../lib/TopComb/ConvexEquipartitions/PrimePowerMaps.lean) | [Audit](../../lib/Audit/ConvexEquipartitionsPrimePowers.lean) |
| `TopComb.ConvexEquipartitions.exists_partition_convexBody_forall_eq` | [Lean file](../../lib/TopComb/ConvexEquipartitions/PartitionTheorems.lean) | [Audit](../../lib/Audit/ConvexEquipartitionsPartitions.lean) |
| `TopComb.ConvexEquipartitions.exists_convexBodies_equal_area_perimeter` | [Lean file](../../lib/TopComb/ConvexEquipartitions/PartitionTheorems.lean) | [Audit](../../lib/Audit/ConvexEquipartitionsPartitions.lean) |
| `TopComb.ConvexEquipartitions.forall_exists_partition_iff_isPrimePow` | [Lean file](../../lib/TopComb/ConvexEquipartitions/PartitionTheorems.lean) | [Audit](../../lib/Audit/ConvexEquipartitionsPartitions.lean) |
| `TopComb.ConvexEquipartitions.exists_equivariant_strongDeformationRetract` | [Lean file](../../lib/TopComb/ConvexEquipartitions/ModelRetractOverview.lean) | [Audit](../../lib/Audit/ConvexEquipartitionsRetract.lean) |
| `TopComb.ConvexEquipartitions.not_exists_isSubgroupMap_sylow_conf_SW` | [Lean file](../../lib/TopComb/ConvexEquipartitions/SubgroupMaps.lean) | [Audit](../../lib/Audit/ConvexEquipartitionsSubgroups.lean) |

## Differences from the paper

The space of partitions in Theorem 1.4 has the distance that adds up the measures of the symmetric
differences of the parts.

The density in Theorem 1.3 may vanish at some points of K; the support of the measure is K. The
functions are evaluated on the bodies K ∩ P i.

The obstruction argument uses the order complex of the poset of cells and its suspension with two
fixed points, in place of the cell complex. The equal measure power diagrams are constructed without
optimal transport.

The deformation retraction in Theorem 3.13 is one homotopy along segments; the paper composes a
projection, a radial deformation and a retraction lemma.


## Not formalized

- Theorem 3.13: the cells are balls, so that the complex is a regular cell complex.

## Sources consulted

- arXiv:1202.5504v3 (full text)
