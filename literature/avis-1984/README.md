# Non-partitionable point sets

David Avis, *Non-partitionable point sets*, Information Processing Letters 19(3), 125–129 (1984).

Source: doi:10.1016/0020-0190(84)90090-5 — https://doi.org/10.1016/0020-0190(84)90090-5

Formalized in this collection; the authors of the paper were not involved.

Obstructions to partitioning finite point sets in high dimension into many balanced regions
separated by hyperplanes. The Theorem on p. 126, the Corollary on p. 127, the resulting
non-partitionable sets in dimension d ≥ 5, and the partitions of point sets on the moment curve in
dimension four (Section 3).

Formalization: TopComb / papers/2210.15423.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Consequence of the Theorem and Corollary, pp. 126–127 | `TransversalEquipartitions.avis_ramos` | proved-weaker | Put m = 1 and c = k = d in (2ᵏ − 1)m ≤ kc. For d ≥ 5 the resulting inequality is false. Thus some finite set admits no equal upper bound n/2ᵈ on every open orthant. This consequence is not stated as a separate declaration. |
| Same consequence in dimension notation | `TransversalEquipartitions.avis_ramos_pointDelta` | proved-weaker | Any universal point-set equipartition dimension c satisfies k c≥(2^k−1)m. With m=1,k=c≥5 this rules out equipartition as defined by each open orthant containing at most 1/2^k of the points, including points on hyperplanes allowed. |
| Later measure version | `TopComb.MassPartition.avis_ramos_measure` | proved | Analogous lower bound for multiple masses; the paper addresses point sets. |
| Later mass version | `TopComb.MassPartition.MassEquipartPropK.avis_ramos` | proved | The same bound (2^k − 1)j ≤ kd for masses (finite Borel measures for which every affine hyperplane is null) and affine hyperplanes; the paper addresses point sets. |
| Later mass version, Δ form | `TopComb.MassPartition.ramosBound_le_massDelta` | proved | The bound in the form ⌈j(2^k − 1)/k⌉ ≤ Δ(j, k) for k ≥ 1. |
| Theorem, p. 126 | `TopComb.MassPartition.le_card_empty_regions` | proved | For a finite set on the moment curve in ℝ^d, any d hyperplanes leave at least 2^d − d² − 1 open regions empty. The hyperplanes need not be concurrent. |
| Corollary, p. 127 | `TopComb.MassPartition.exists_few_regions` | proved | At most d² + 1 open regions together contain all but at most d² of the points. |
| Remark in the proof, p. 127 (even d) | `TopComb.MassPartition.card_regions_le_of_even` | proved | For even d ≥ 2, k ≥ 1 hyperplanes have at most k d nonempty open regions. |
| Definition of α(n)-partitionable, pp. 125–126 | `TopComb.MassPartition.IsPartitionable` | proved | d hyperplanes with a common point such that no 2^d − 1 of the 2^d open regions together contain more than r points. |
| Consequence for d ≥ 5 | `TopComb.MassPartition.not_strictMono_of_isPartitionable` | proved | If every finite set S in ℝ^d, d ≥ 5, is α(\|S\|)-partitionable, then n − α(n) ≤ d² for all n; hence n − α(n) is not increasing. |
| Section 3, dimension four | `TopComb.MassPartition.exists_four_hyperplanes` | proved | For n points on the moment curve in ℝ⁴ there are four concurrent hyperplanes such that every one of the 16 open regions contains at least ⌊n/16⌋ points. |
| Section 3, in terms of partitionability | `TopComb.MassPartition.isPartitionable_four` | proved | Every set of n points on the moment curve in ℝ⁴ is (n − ⌊n/16⌋)-partitionable. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TransversalEquipartitions.avis_ramos` | [Lean file](../../papers/2210.15423/TransversalEquipartitions/AvisRamos.lean) | [Audit](../../papers/2210.15423/Audit.lean) |
| `TransversalEquipartitions.avis_ramos_pointDelta` | [Lean file](../../papers/2210.15423/TransversalEquipartitions/AvisRamos.lean) | [Audit](../../papers/2210.15423/Audit.lean) |
| `TopComb.MassPartition.avis_ramos_measure` | [Lean file](../../lib/TopComb/MassPartition/MomentCurve/AvisRamos.lean) | [Audit](../../lib/Audit/MomentCurve.lean) |
| `TopComb.MassPartition.MassEquipartPropK.avis_ramos` | [Lean file](../../lib/TopComb/MassPartition/Masses.lean) | [Audit](../../lib/Audit/Masses.lean) |
| `TopComb.MassPartition.ramosBound_le_massDelta` | [Lean file](../../lib/TopComb/MassPartition/Masses.lean) | [Audit](../../lib/Audit/Masses.lean) |
| `TopComb.MassPartition.le_card_empty_regions` | [Lean file](../../lib/TopComb/MassPartition/MomentCurve/EmptyRegions.lean) | [Audit](../../lib/Audit/EmptyRegions.lean) |
| `TopComb.MassPartition.exists_few_regions` | [Lean file](../../lib/TopComb/MassPartition/MomentCurve/EmptyRegions.lean) | [Audit](../../lib/Audit/EmptyRegions.lean) |
| `TopComb.MassPartition.card_regions_le_of_even` | [Lean file](../../lib/TopComb/MassPartition/MomentCurve/EmptyRegions.lean) | [Audit](../../lib/Audit/EmptyRegions.lean) |
| `TopComb.MassPartition.IsPartitionable` | [Lean file](../../lib/TopComb/MassPartition/MomentCurve/EmptyRegions.lean) | [Audit](../../lib/Audit/EmptyRegions.lean) |
| `TopComb.MassPartition.not_strictMono_of_isPartitionable` | [Lean file](../../lib/TopComb/MassPartition/MomentCurve/EmptyRegions.lean) | [Audit](../../lib/Audit/EmptyRegions.lean) |
| `TopComb.MassPartition.exists_four_hyperplanes` | [Lean file](../../lib/TopComb/MassPartition/MomentCurve/EmptyRegions.lean) | [Audit](../../lib/Audit/EmptyRegions.lean) |
| `TopComb.MassPartition.isPartitionable_four` | [Lean file](../../lib/TopComb/MassPartition/MomentCurve/EmptyRegions.lean) | [Audit](../../lib/Audit/EmptyRegions.lean) |

## Differences from the paper

The results on empty regions hold for any d hyperplanes; the paper takes concurrent ones.

The cyclic Gray code used for dimension four differs from the one in Fig. 2 of the paper.

The multiple-set and measure statements are later extensions. The article concerns finite sets.


## Not formalized

- Section 4: statements announced there without a detailed proof, among them prescribed first lines
  and bisectors in the plane, a prescribed first hyperplane in ℝ⁴, and two point sets in ℝ³ with a
  common centre.
- The theorems of Willard, Yao and others that the paper cites.

## Sources consulted

- https://www-cgrl.cs.mcgill.ca/~avis/doc/avis/Av85b.pdf (author scan, definition pp. 125–126,
  unnumbered Theorem p. 126 and Corollary p. 127)
