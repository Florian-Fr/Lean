# Stability of persistence diagrams

David Cohen-Steiner, Herbert Edelsbrunner, John Harer, *Stability of persistence diagrams*, Discrete
Comput. Geom. 37 (2007), no. 1, 103–120.

Source: doi:10.1007/s00454-006-1276-5 — https://doi.org/10.1007/s00454-006-1276-5

Formalized in this collection; the authors of the paper were not involved.

The persistence diagrams of two tame continuous functions on a triangulable space have bottleneck
distance at most the supremum norm of the difference. The Main Theorem, the k-Triangle Lemma, the
stability for distance functions and a form of the Homology Inference Theorem. The labels are those
of the conference version.

Formalization: Library module TopComb.PersistenceModules.PersistentHomology and paper package
1706.04876 (MetricReconstruction).

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Main Theorem | `TopComb.PersistenceModules.bottleneckDist_sublevel_le` | proved | For two real functions on a topological space whose sublevel sets have homology of finite dimension in degree i, \|f − g\| ≤ δ implies that the barcodes have bottleneck distance at most δ. Continuity, a triangulation and finitely many critical values are not assumed. |
| k-Triangle Lemma | `TopComb.PersistenceModules.IntervalDecomposition.finrank_range_structureMap` | proved | The rank of the map from s to t is the number of the bars that contain s and t, for every decomposition of a pointwise finite-dimensional module into interval modules. |
| Main Theorem for functions with q-tame persistence | `MetricReconstruction.sublevel_bottleneckDistance_le_norm` | proved | For continuous functions f, g on a compact space with q-tame sublevel set persistence the bottleneck distance of the diagrams is at most ‖f − g‖_∞. |
| Main Theorem, arbitrary functions with q-tame persistence | `MetricReconstruction.sublevel_bottleneckDistance_le` | proved | The same for arbitrary functions on a topological space with \|f − g\| ≤ ε. |
| Distance functions of two sets | `MetricReconstruction.infDist_bottleneckDistance_le` | proved | The diagrams of the distance functions of two sets have bottleneck distance at most the Hausdorff distance of the sets. |
| Homology Inference Theorem | `MetricReconstruction.homology_inference` | proved-weaker | If the Hausdorff distance of X and Y is less than ε and the homology of the closed thickenings of X does not change at scales in (0, R), 4ε ≤ R, then the homology of every closed δ-thickening of X, 0 < δ < R, has the dimension of the image of the homology of the ε-thickening of Y in that of the 3ε-thickening. In the paper the condition is ε < hfs(X)/4, where the homological feature size hfs(X) is the smallest positive homological critical value of the distance function, and the thickenings by δ consist of the points at distance less than δ. |
| Stability of persistence modules, used for the Main Theorem | `MetricReconstruction.persistenceDiagramBottleneckDistance_le_interleavingDist` | proved | The bottleneck distance of the diagrams of q-tame modules indexed by ℝ≥0 is at most the interleaving distance. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PersistenceModules.bottleneckDist_sublevel_le` | [Lean file](../../lib/TopComb/PersistenceModules/PersistentHomology.lean) | [Audit](../../lib/Audit/PersistenceModules.lean) |
| `TopComb.PersistenceModules.IntervalDecomposition.finrank_range_structureMap` | [Lean file](../../lib/TopComb/PersistenceModules/Basic.lean) | [Audit](../../lib/Audit/PersistenceModules.lean) |
| `MetricReconstruction.sublevel_bottleneckDistance_le_norm` | [Lean file](../../papers/1706.04876/MetricReconstruction/SublevelStability.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.sublevel_bottleneckDistance_le` | [Lean file](../../papers/1706.04876/MetricReconstruction/SublevelStability.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.infDist_bottleneckDistance_le` | [Lean file](../../papers/1706.04876/MetricReconstruction/SublevelStability.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.homology_inference` | [Lean file](../../papers/1706.04876/MetricReconstruction/SublevelStability.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.persistenceDiagramBottleneckDistance_le_interleavingDist` | [Lean file](../../papers/1706.04876/MetricReconstruction/PersistenceTameDiagramStability.lean) | [Audit](../../papers/1706.04876/Audit.lean) |

## Differences from the paper

The paper assumes a triangulable space, continuous functions, finitely many homological critical
values and homology groups of finite dimension, with coefficients modulo two. Lean needs only
homology groups of finite dimension, or maps of finite rank between different sublevel sets, and
allows every field.

In the version for q-tame persistence the diagrams are those of the modules restricted to the scales
above c, for every real number c; for c below the minimum of the functions they contain all
intervals.

The homology inference theorem has the hypothesis that the inclusions of the thickenings of X at
scales in (0, R) are isomorphisms in homology, in place of the bound by the homological feature
size. Dimensions are cardinal numbers.

The statements in Lean use no homological critical values. In the paper a value is critical if the
maps between the homology of the sublevel sets at a − ε and a + ε are not isomorphisms for all small
ε. The Critical Value Lemma needs the stronger condition for a regular value that all maps between
nearby sublevel sets on both sides, the value itself included, are isomorphisms; see
arXiv:1301.6817. The Main Theorem in Lean does not depend on this choice.

The proof uses the stability theorem for persistence modules instead of the Quadrant Lemma, the Box
Lemma, the Easy Bijection Lemma and the Interpolation Lemma.


## Not formalized

- The Homology Inference Theorem in terms of the homological feature size, and for the open
  thickenings.
- The Barcode Theorem on the normal curvatures of a hypersurface and of its image under a
  diffeomorphism that is close to a rigid motion.
- The Critical Value Lemma and the lemmas of the proof (Quadrant Lemma, Box Lemma, Easy Bijection
  Lemma, Interpolation Lemma) as separate statements.

## Sources consulted

- https://doi.org/10.1145/1064092.1064133 (the conference version, Proceedings of the 21st Annual
  Symposium on Computational Geometry, SCG ’05, Pisa, June 6–8, 2005, 263–271; all pages compared)
