# Tiling ℝ³ with circles and disks

J. B. Wilker, *Tiling ℝ³ with circles and disks*, Geom. Dedicata 32 (1989), 203–209.

Formalized in this collection; the authors of the paper were not involved.

The plane is not a disjoint union of closed topological disks, but three-dimensional space is. The
disks in space can be nonplanar hexagons that are as close as desired to a regular hexagon, or
rhombi with sides of length one. Theorem 1 with the Lemma on countable unions of disjoint closed
subsets of a line, and Theorem 2. Theorem 3 on rhombi is not included.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.not_isPartition_isDisk` | proved | There is no partition of ℝ² into sets that are homeomorphic to [0, 1]². |
| Lemma | `TopComb.mk_compl_iUnion_isClosed_real` | proved | The union of countably many pairwise disjoint nonempty closed subsets of ℝ, at least two in number, omits exactly continuum many points. The Lemma of the paper is for countably infinitely many sets. |
| Theorem 2 | `TopComb.exists_isPartition_regularHexagon` | proved | For every regular hexagon in ℝ³ with center 0 and every ε > 0 there is a partition of ℝ³ into sets that are homeomorphic to [0, 1]², not contained in a plane, and unions of six triangles with a common vertex c, such that the vectors from c to the other six vertices differ by less than ε from the vertices of the hexagon. |
| Theorem 2 for affinely regular hexagons | `TopComb.exists_isPartition_hexagon` | proved | The same for the hexagon with the vertices ±p, ±q, ±(p + q), where p and q are linearly independent vectors of a three-dimensional normed space. |
| Theorem 1 in all dimensions | `TopComb.not_isPartition_cubes` | proved | For n ≥ 1 there is no partition of ℝⁿ into sets that are homeomorphic to [0, 1]ⁿ. |
| Theorem 1 for compact sets | `TopComb.not_isPartition_isCompact` | proved | A real vector space of finite positive dimension has no partition into compact sets with nonempty interior. |
| Countable partitions into closed sets | `TopComb.exists_eq_univ_of_iUnion_isClosed` | proved | A connected and locally connected completely metrizable space is not a union of countably many proper closed subsets that are pairwise disjoint. |
| Lemma for Polish spaces | `TopComb.mk_compl_iUnion_isClosed_eq_continuum` | proved | The statement of the Lemma for connected and locally connected Polish spaces. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.not_isPartition_isDisk` | [Lean file](../../lib/TopComb/Geometry/CountableClosedPartitions.lean) | [Audit](../../lib/Audit/DiskPartitions.lean) |
| `TopComb.mk_compl_iUnion_isClosed_real` | [Lean file](../../lib/TopComb/Geometry/CountableClosedPartitions.lean) | [Audit](../../lib/Audit/DiskPartitions.lean) |
| `TopComb.exists_isPartition_regularHexagon` | [Lean file](../../lib/TopComb/Geometry/HexagonPartition.lean) | [Audit](../../lib/Audit/DiskPartitions.lean) |
| `TopComb.exists_isPartition_hexagon` | [Lean file](../../lib/TopComb/Geometry/HexagonPartition.lean) | [Audit](../../lib/Audit/DiskPartitions.lean) |
| `TopComb.not_isPartition_cubes` | [Lean file](../../lib/TopComb/Geometry/CountableClosedPartitions.lean) | [Audit](../../lib/Audit/DiskPartitions.lean) |
| `TopComb.not_isPartition_isCompact` | [Lean file](../../lib/TopComb/Geometry/CountableClosedPartitions.lean) | [Audit](../../lib/Audit/DiskPartitions.lean) |
| `TopComb.exists_eq_univ_of_iUnion_isClosed` | [Lean file](../../lib/TopComb/Geometry/CountableClosedPartitions.lean) | [Audit](../../lib/Audit/DiskPartitions.lean) |
| `TopComb.mk_compl_iUnion_isClosed_eq_continuum` | [Lean file](../../lib/TopComb/Geometry/CountableClosedPartitions.lean) | [Audit](../../lib/Audit/DiskPartitions.lean) |

## Differences from the paper

The Lemma is stated for nonempty sets. This condition is implicit in the paper.

The proof of Theorem 1 applies Baire’s theorem in the plane. The paper restricts the partition to a
line and uses the Lemma.

The construction of Theorem 2 has a parameter u. The paper allows 0 ≤ u < 1, and the Lean
construction has 0 < u < 1, because for u = 0 one of the pieces is a single point. The theorem needs
only values close to 1.


## Not formalized

- Theorem 3: ℝ³ has a partition into rhombi with sides of length one. The proof uses a partition of
  the plane into closed segments of length one.
- The remarks of Section 4 that the plane has no partition into circles and none into simple closed
  curves, and the constructions with simple closed curves in Section 3.

## Sources consulted

- Printed paper (full text, pp. 203–209)
