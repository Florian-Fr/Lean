# Proximity of persistence modules and their diagrams

Frédéric Chazal, David Cohen-Steiner, Marc Glisse, Leonidas J. Guibas, Steve Y. Oudot, *Proximity of
persistence modules and their diagrams*, Proceedings of the 25th Annual Symposium on Computational
Geometry (SCG ’09, Aarhus, June 8–10, 2009), ACM, 237–246.

Source: doi:10.1145/1542362.1542407 — https://doi.org/10.1145/1542362.1542407

Formalized in this collection; the authors of the paper were not involved.

Persistence modules over the real line that are strongly ε-interleaved have persistence diagrams at
bottleneck distance at most ε, and at most 3ε if they are only weakly ε-interleaved. The Strong
Stability Theorem 4.4, with the converse inequality, and the existence and uniqueness of the
diagram. The Weak Stability Theorem 4.3 and the results on discretizations in Section 3 are not
formalized.

Formalization: Library module TopComb.PersistenceModules.Isometry and paper package 1706.04876
(MetricReconstruction).

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 4.4 (Strong Stability), matching form | `TopComb.PersistenceModules.exists_isBarMatching_of_interleaving` | proved | Two persistence modules over a field, indexed by ℝ and of finite dimension at every index, which is the tameness of Definition 2.2, that are δ-interleaved in the sense of Definition 4.2 have barcodes with a partial matching: matched bars are δ-close, and unmatched bars contain no two points at distance 2δ. |
| Theorem 4.4 (Strong Stability), distance form | `TopComb.PersistenceModules.bottleneckDist_le_of_interleaving` | proved | The bottleneck distance of the barcodes is at most δ. The barcode takes the place of the diagram, which the paper defines by discretizations. |
| Conclusion, the converse inequality | `TopComb.PersistenceModules.interleavingDist_eq_bottleneckDist` | proved | For modules of finite dimension at every index the interleaving distance equals the bottleneck distance. The paper announces the converse of Theorem 4.4 as a subject of further work. |
| Conclusion, isomorphic modules | `TopComb.PersistenceModules.nonempty_iso_iff_barMultiplicity_eq` | proved | Two modules of finite dimension at every index are isomorphic if and only if every interval has the same multiplicity in both. The bars carry the information whether their endpoints belong to them. The paper asks whether modules with the same diagram are isomorphic. |
| Section 3, existence of the diagram | `TopComb.PersistenceModules.exists_intervalDecomposition` | proved | A persistence module of finite dimension at every index is a direct sum of interval modules, so that its barcode exists. The paper obtains the diagram as a limit of diagrams of discretizations. |
| Theorem 4.4 for q-tame modules, matching form | `MetricReconstruction.hasIntervalMatching_of_interleaving` | proved | The same for modules in which only the maps between two different indices have finite rank; matched intervals have endpoints at distance at most δ, and unmatched intervals have length at most 2δ. |
| Theorem 4.4 for q-tame modules, distance form | `MetricReconstruction.intervalBottleneckDistance_le_interleavingDist` | proved | The bottleneck distance of the diagrams is at most the interleaving distance. |
| Existence of the diagram of a q-tame module | `MetricReconstruction.IsRealQTame.exists_isIntervalDiagram` | proved | There is a family of intervals such that for s < t the rank of the map from s to t is the number of intervals that contain s and t. |
| Uniqueness of the diagram of a q-tame module | `MetricReconstruction.IsIntervalDiagram.hasIntervalMatching_zero` | proved | Two diagrams of one module have a matching of cost 0. |
| Theorem 4.4, matching form, index set ℝ≥0 | `MetricReconstruction.nonempty_persistenceDiagramMatching_of_qTame_interleaving` | proved-weaker | The matching for q-tame modules indexed by the nonnegative real numbers instead of ℝ. |
| Theorem 4.4, distance form, index set ℝ≥0 | `MetricReconstruction.persistenceDiagramBottleneckDistance_le_interleavingDist` | proved-weaker | The distance form for q-tame modules indexed by the nonnegative real numbers instead of ℝ. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PersistenceModules.exists_isBarMatching_of_interleaving` | [Lean file](../../lib/TopComb/PersistenceModules/Isometry.lean) | [Audit](../../lib/Audit/PersistenceModules.lean) |
| `TopComb.PersistenceModules.bottleneckDist_le_of_interleaving` | [Lean file](../../lib/TopComb/PersistenceModules/Isometry.lean) | [Audit](../../lib/Audit/PersistenceModules.lean) |
| `TopComb.PersistenceModules.interleavingDist_eq_bottleneckDist` | [Lean file](../../lib/TopComb/PersistenceModules/Isometry.lean) | [Audit](../../lib/Audit/PersistenceModules.lean) |
| `TopComb.PersistenceModules.nonempty_iso_iff_barMultiplicity_eq` | [Lean file](../../lib/TopComb/PersistenceModules/Decomposition.lean) | [Audit](../../lib/Audit/PersistenceModules.lean) |
| `TopComb.PersistenceModules.exists_intervalDecomposition` | [Lean file](../../lib/TopComb/PersistenceModules/Decomposition.lean) | [Audit](../../lib/Audit/PersistenceModules.lean) |
| `MetricReconstruction.hasIntervalMatching_of_interleaving` | [Lean file](../../papers/1706.04876/MetricReconstruction/PersistenceRealLineStability.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.intervalBottleneckDistance_le_interleavingDist` | [Lean file](../../papers/1706.04876/MetricReconstruction/PersistenceRealLineStability.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.IsRealQTame.exists_isIntervalDiagram` | [Lean file](../../papers/1706.04876/MetricReconstruction/PersistenceRealLineExistence.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.IsIntervalDiagram.hasIntervalMatching_zero` | [Lean file](../../papers/1706.04876/MetricReconstruction/PersistenceRealLineExistence.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.nonempty_persistenceDiagramMatching_of_qTame_interleaving` | [Lean file](../../papers/1706.04876/MetricReconstruction/PersistenceTameDiagramStability.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.persistenceDiagramBottleneckDistance_le_interleavingDist` | [Lean file](../../papers/1706.04876/MetricReconstruction/PersistenceTameDiagramStability.lean) | [Audit](../../papers/1706.04876/Audit.lean) |

## Differences from the paper

The paper assumes that the vector spaces have finite dimension at every index, and mentions weaker
hypotheses for its full version. The library has the theorem under this hypothesis and also for
q-tame modules, in which only the maps between two different indices have finite rank.

The paper defines the diagram through the diagrams of discretizations and their pixelizations. In
Lean it is the family of the intervals of a direct sum decomposition, or a family of intervals that
counts the ranks of the maps. For pointwise finite-dimensional modules the bars carry the
information whether an endpoint belongs to them; the distance does not depend on it.

The proof uses matchings of barcodes and not the Box Lemma and the interpolation of modules (Lemmas
4.5–4.7).


## Not formalized

- Theorem 4.3 (Weak Stability): if two modules are compared by maps only at the indices α + 2εℤ,
  with ε > 0 (Definition 4.1), then the bottleneck distance of the diagrams is at most 3ε, and the
  constant 3 is best possible.
- Theorems 3.4 and 3.7 and Corollary 3.5: the pixelization map between the diagrams of a module and
  of its discretization, and the bound ε for an ε-periodic discretization.
- Lemmas 4.5–4.7, the Box Lemma and the interpolation between two interleaved modules, as separate
  statements.

## Sources consulted

- https://doi.org/10.1145/1542362.1542407 (the printed conference paper, all pages)
