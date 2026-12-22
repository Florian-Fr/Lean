# Non-partitionable point sets

David Avis, *Non-partitionable point sets*, Information Processing Letters 19(3), 125–129 (1984).

Source: doi:10.1016/0020-0190(84)90090-5 — https://doi.org/10.1016/0020-0190(84)90090-5

Formalized in this collection; the authors of the paper were not involved.

Obstructions to partitioning finite point sets in high dimension into many balanced regions
separated by hyperplanes. The obstruction to equal open-orthant counts for one point set in
dimensions d ≥ 5, as a consequence of a later dimension bound.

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

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TransversalEquipartitions.avis_ramos` | [Lean file](../../papers/2210.15423/TransversalEquipartitions/AvisRamos.lean) | [Audit](../../papers/2210.15423/Audit.lean) |
| `TransversalEquipartitions.avis_ramos_pointDelta` | [Lean file](../../papers/2210.15423/TransversalEquipartitions/AvisRamos.lean) | [Audit](../../papers/2210.15423/Audit.lean) |
| `TopComb.MassPartition.avis_ramos_measure` | [Lean file](../../lib/TopComb/MassPartition/MomentCurve/AvisRamos.lean) | [Audit](../../lib/Audit/MomentCurve.lean) |
| `TopComb.MassPartition.MassEquipartPropK.avis_ramos` | [Lean file](../../lib/TopComb/MassPartition/Masses.lean) | [Audit](../../lib/Audit/Masses.lean) |
| `TopComb.MassPartition.ramosBound_le_massDelta` | [Lean file](../../lib/TopComb/MassPartition/Masses.lean) | [Audit](../../lib/Audit/Masses.lean) |

## Differences from the paper

Avis requires d concurrent hyperplanes cutting space into 2ᵈ open regions. His α(n) bounds the
combined count in any 2ᵈ − 1 regions. He considers functions for which n − α(n) increases. The Lean
predicate bounds each strict sign class separately by n/2ᵈ and allows arbitrary affine hyperplanes
with nonzero normals.

The unnumbered theorem leaves at least 2ᵈ − d² − 1 regions empty on the moment curve. The corollary
puts at least n − d² points in at most d² + 1 regions. For d ≥ 5 and sufficiently large n these
estimates preclude an equal split. The displayed Lean dimension obstruction gives the latter
nonexistence after specializing to m = 1 and c = k = d. It does not imply the two estimates.

The multiple-set and measure statements are later extensions. The article concerns finite sets.


## Not formalized

- The quantitative counts for the specified sets, the full α(n) obstruction and the dimension-four
  analysis in §3.

## Sources consulted

- https://www-cgrl.cs.mcgill.ca/~avis/doc/avis/Av85b.pdf (author scan, definition pp. 125–126,
  unnumbered Theorem p. 126 and Corollary p. 127)
