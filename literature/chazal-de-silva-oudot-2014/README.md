# Persistence stability for geometric complexes

Frédéric Chazal, Vin de Silva, Steve Oudot, *Persistence stability for geometric complexes*, Geom.
Dedicata 173 (2014), 193–214.

Source: arXiv:1207.3885 — https://arxiv.org/abs/1207.3885

Formalized in this collection; the authors of the paper were not involved.

Persistence diagrams of Rips, Čech, Dowker and witness filtrations of totally bounded metric spaces
are defined and stable under Gromov–Hausdorff and Hausdorff distance, although the homology at one
scale can have infinite dimension. Multivalued maps and interleavings, tameness and stability for
all filtrations of the paper, and the examples with large first homology.

Formalization: Library modules TopComb.Persistence and paper package 1706.04876
(MetricReconstruction).

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Proposition 3.3 | `TopComb.Persistence.multivaluedHomologyMap_eq` | proved | An ε-simplicial multivalued map induces a morphism of degree ε of persistent homology modules, computed by any subordinate function. |
| Proposition 3.4 | `TopComb.Persistence.multivaluedHomologyMap_mono` | proved | A multivalued map contained in another one induces the same morphism. |
| Proposition 3.5 | `TopComb.Persistence.multivaluedHomologyMap_comp` | proved | The morphism of a composite is the composite of the morphisms. |
| Proposition 4.2 | `TopComb.Persistence.interleavingOfCorrespondence` | proved | A correspondence that is ε-simplicial in both directions gives an ε-interleaving. |
| Lemma 4.3 | `TopComb.Persistence.ripsInterleaving` | proved | The Rips interleaving, for dissimilarity functions. |
| Remark 4.8, one scale | `TopComb.Persistence.nonempty_homotopyEquiv_dowkerComplex` | proved | The two Dowker complexes of a function on L × W are homotopy equivalent. |
| Lemma 4.9 | `TopComb.Persistence.dowkerInterleaving` | proved | The Dowker interleaving. |
| Corollary 4.10 | `TopComb.Persistence.nonempty_interleaving_ambientCech` | proved | Ambient Čech filtrations of (L, W) and (L′, W) are ε-interleaved if the Hausdorff distance of L and L′ is less than ε. |
| Lemma 4.12 | `TopComb.Persistence.witnessInterleaving` | proved | The witness complex interleaving. |
| Corollary 4.13 | `TopComb.Persistence.nonempty_interleaving_witness` | proved | Witness complexes of two sets of witnesses in a metric space are 2ε-interleaved. |
| Proposition 5.1, Rips | `MetricReconstruction.isQTame_vietorisRipsLe_realization` | proved | The Rips filtration of a totally bounded space has q-tame persistent homology. |
| Proposition 5.1, Čech | `MetricReconstruction.isQTame_cechLe_realization` | proved | The same for the intrinsic Čech filtration. |
| Theorem 5.2, Rips | `MetricReconstruction.functionRips_bottleneckDistance_le` | proved | If two totally bounded spaces have a correspondence of distortion at most ε, then the bottleneck distance of their Rips diagrams is at most ε. The statement allows functions f and g on the spaces; f = g = 0 is the theorem. |
| Theorem 5.2, Čech | `MetricReconstruction.cechLe_realization_bottleneckDistance_le` | proved | The same for the intrinsic Čech filtrations. |
| Proposition 5.4 | `MetricReconstruction.isQTameReal_ambientCech` | proved | The ambient Čech filtration of (L, W) is q-tame if L or W is totally bounded. |
| Theorem 5.6 | `MetricReconstruction.ambientCech_bottleneckDistance_le` | proved | The bottleneck distance of ambient Čech diagrams is at most the Hausdorff distance. |
| Proposition 5.7 | `MetricReconstruction.isQTameReal_dowker` | proved | The Dowker filtration is q-tame if the functions Λ(l, ·) form a totally bounded set. |
| Remark 5.8 | `MetricReconstruction.isQTameReal_dowker_swap` | proved | The same with the roles of the two sets exchanged. |
| Proposition 5.9, first homology | `TopComb.exists_isCompact_continuum_le_rank_homology_vietorisRipsLe` | proved | For 0 < α ≤ β a compact subset of ℝ³ whose closed Rips complexes have first homology of dimension at least the continuum at all scales in [α, β]. |
| Proposition 5.10 | `MetricReconstruction.rank_homology_vietorisRipsLt_le_aleph0` | proved | The homology groups of the open Rips complexes of a totally bounded space have countable dimension. |
| Proposition 5.11 | `TopComb.exists_totallyBounded_aleph0_le_rank_homology_vietorisRipsLt` | proved | For every a > 0 a totally bounded space whose open Rips complex at the scale a has infinite-dimensional first homology. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Persistence.multivaluedHomologyMap_eq` | [Lean file](../../lib/TopComb/Persistence/CorrespondenceInterleaving.lean) | [Audit](../../lib/Audit/PersistenceGeometricComplexes.lean) |
| `TopComb.Persistence.multivaluedHomologyMap_mono` | [Lean file](../../lib/TopComb/Persistence/CorrespondenceInterleaving.lean) | [Audit](../../lib/Audit/PersistenceGeometricComplexes.lean) |
| `TopComb.Persistence.multivaluedHomologyMap_comp` | [Lean file](../../lib/TopComb/Persistence/CorrespondenceInterleaving.lean) | [Audit](../../lib/Audit/PersistenceGeometricComplexes.lean) |
| `TopComb.Persistence.interleavingOfCorrespondence` | [Lean file](../../lib/TopComb/Persistence/CorrespondenceInterleaving.lean) | [Audit](../../lib/Audit/PersistenceGeometricComplexes.lean) |
| `TopComb.Persistence.ripsInterleaving` | [Lean file](../../lib/TopComb/Persistence/GeometricComplexes.lean) | [Audit](../../lib/Audit/PersistenceGeometricComplexes.lean) |
| `TopComb.Persistence.nonempty_homotopyEquiv_dowkerComplex` | [Lean file](../../lib/TopComb/Persistence/GeometricComplexes.lean) | [Audit](../../lib/Audit/PersistenceGeometricComplexes.lean) |
| `TopComb.Persistence.dowkerInterleaving` | [Lean file](../../lib/TopComb/Persistence/GeometricComplexes.lean) | [Audit](../../lib/Audit/PersistenceGeometricComplexes.lean) |
| `TopComb.Persistence.nonempty_interleaving_ambientCech` | [Lean file](../../lib/TopComb/Persistence/GeometricComplexes.lean) | [Audit](../../lib/Audit/PersistenceGeometricComplexes.lean) |
| `TopComb.Persistence.witnessInterleaving` | [Lean file](../../lib/TopComb/Persistence/GeometricComplexes.lean) | [Audit](../../lib/Audit/PersistenceGeometricComplexes.lean) |
| `TopComb.Persistence.nonempty_interleaving_witness` | [Lean file](../../lib/TopComb/Persistence/GeometricComplexes.lean) | [Audit](../../lib/Audit/PersistenceGeometricComplexes.lean) |
| `MetricReconstruction.isQTame_vietorisRipsLe_realization` | [Lean file](../../papers/1706.04876/MetricReconstruction/OpenRipsCountable.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.isQTame_cechLe_realization` | [Lean file](../../papers/1706.04876/MetricReconstruction/CechTamePersistence.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.functionRips_bottleneckDistance_le` | [Lean file](../../papers/1706.04876/MetricReconstruction/GeometricComplexStability.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.cechLe_realization_bottleneckDistance_le` | [Lean file](../../papers/1706.04876/MetricReconstruction/CechTamePersistence.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.isQTameReal_ambientCech` | [Lean file](../../papers/1706.04876/MetricReconstruction/GeometricComplexStability.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.ambientCech_bottleneckDistance_le` | [Lean file](../../papers/1706.04876/MetricReconstruction/GeometricComplexStability.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.isQTameReal_dowker` | [Lean file](../../papers/1706.04876/MetricReconstruction/GeometricComplexStability.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.isQTameReal_dowker_swap` | [Lean file](../../papers/1706.04876/MetricReconstruction/GeometricComplexStability.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `TopComb.exists_isCompact_continuum_le_rank_homology_vietorisRipsLe` | [Lean file](../../lib/TopComb/Rips/InfiniteHomology.lean) | [Audit](../../lib/Audit/PersistenceGeometricComplexes.lean) |
| `MetricReconstruction.rank_homology_vietorisRipsLt_le_aleph0` | [Lean file](../../papers/1706.04876/MetricReconstruction/OpenRipsCountable.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `TopComb.exists_totallyBounded_aleph0_le_rank_homology_vietorisRipsLt` | [Lean file](../../lib/TopComb/Rips/InfiniteHomology.lean) | [Audit](../../lib/Audit/PersistenceGeometricComplexes.lean) |

## Differences from the paper

Homology is singular homology of geometric realizations. The statements on multivalued maps and
interleavings hold for coefficients in any preadditive category with coproducts and homology.

Persistence diagrams of modules indexed by ℝ are those of the restrictions to the scales above c,
for every real number c. The diagrams are undecorated.

The Dowker interleaving allows any ordered commutative monoid of scales for multivalued maps.
Proposition 5.7 needs only total boundedness, which includes the boundedness assumed in the paper.

The examples of Propositions 5.9 and 5.11 are for the first homology group. The spaces carry the ℓ¹
metric; the second space is similar to that of the paper, which uses the Euclidean metric.


## Not formalized

- Proposition 5.9 for homology groups of higher degree, which the paper obtains from products.
- Proposition 5.12: finite generation results for the first homology of Čech complexes at a fixed
  scale.
- The compatibility of Dowker duality with the inclusions of the filtration.
- Section 6: the first homology of Rips complexes of path metric spaces and the second homology for
  δ-hyperbolic spaces.

## Sources consulted

- https://arxiv.org/abs/1207.3885 (version 3)
