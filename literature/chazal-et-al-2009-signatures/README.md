# Gromov–Hausdorff stable signatures for shapes using persistence

Frédéric Chazal, David Cohen-Steiner, Leonidas J. Guibas, Facundo Mémoli, Steve Y. Oudot,
*Gromov–Hausdorff stable signatures for shapes using persistence*, Comput. Graph. Forum 28 (2009),
no. 5, 1393–1403 (Eurographics Symposium on Geometry Processing 2009).

Source: doi:10.1111/j.1467-8659.2009.01516.x — https://doi.org/10.1111/j.1467-8659.2009.01516.x

Formalized in this collection; the authors of the paper were not involved.

The persistence diagrams of the Rips filtrations of two finite metric spaces have bottleneck
distance at most the Gromov–Hausdorff distance, and a similar bound holds for spaces with functions.
Theorems 3.1 and 3.2. The applications to eccentricities in Section 4 and to spaces with measures in
Section 5 are not formalized.

Formalization: Paper package 1706.04876 (MetricReconstruction) and library modules
TopComb.PersistenceModules, TopComb.Persistence and TopComb.HomologyInference.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.1, open Rips complexes | `MetricReconstruction.corollary_6_13_open_totallyBounded` | proved | For totally bounded metric spaces and the complexes of the sets of diameter less than r the bottleneck distance of the diagrams is at most twice the Gromov–Hausdorff distance. In the paper the complex at scale α has the sets of diameter less than 2α as simplices, so that the scales and the distance of the diagrams are divided by two. |
| Theorem 3.1, finite spaces | `TopComb.PersistenceModules.bottleneckDist_rips_le` | proved | For finite metric spaces and the sets of diameter at most r the whole barcodes have bottleneck distance at most twice the Gromov–Hausdorff distance. |
| Theorem 3.1, closed Rips complexes | `MetricReconstruction.corollary_6_13_closed_totallyBounded` | proved | The same for totally bounded metric spaces and the sets of diameter at most r. |
| Theorem 3.2, tameness | `MetricReconstruction.isQTameReal_functionRips` | proved | The Rips filtration of a totally bounded metric space with a uniformly continuous function is q-tame. |
| Theorem 3.2 | `MetricReconstruction.functionRips_bottleneckDistance_le` | proved | If a correspondence of distortion at most ε changes the function values by at most ε, then the bottleneck distance of the diagrams is at most ε. The simplices at the scale a are the sets of diameter at most a on which f ≤ a. The filtration of the paper, with diameters less than 2a, is obtained up to the closed inequality by applying the statement to half of the metric; the infimum over the correspondences is then the distance d¹ of the paper. |
| Theorem 3.2, interleaving | `TopComb.Persistence.functionRipsInterleaving` | proved | A correspondence as in Theorem 3.2 gives an interleaving of the two persistence modules. |
| Section 3, scale and function value as two parameters | `TopComb.Persistence.functionRipsBifiltrationInterleaving` | proved | The filtration by scale and function value is interleaved with shift (δ, ε). This is not a statement of the paper. |
| Lemma 2.10 (Persistent Nerve Lemma) | `TopComb.HomologyInference.persistentNerveIso` | proved-weaker | For a filtered family of covers for which the nerve theorem holds, the persistent homology of the unions is isomorphic to that of the nerves. The hypothesis is proved for open convex sets in normed spaces; the paper has finite good open covers of paracompact spaces. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `MetricReconstruction.corollary_6_13_open_totallyBounded` | [Lean file](../../papers/1706.04876/MetricReconstruction/RipsDiagramStability.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `TopComb.PersistenceModules.bottleneckDist_rips_le` | [Lean file](../../lib/TopComb/PersistenceModules/PersistentHomology.lean) | [Audit](../../lib/Audit/PersistenceModules.lean) |
| `MetricReconstruction.corollary_6_13_closed_totallyBounded` | [Lean file](../../papers/1706.04876/MetricReconstruction/RipsDiagramStability.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.isQTameReal_functionRips` | [Lean file](../../papers/1706.04876/MetricReconstruction/GeometricComplexStability.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.functionRips_bottleneckDistance_le` | [Lean file](../../papers/1706.04876/MetricReconstruction/GeometricComplexStability.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `TopComb.Persistence.functionRipsInterleaving` | [Lean file](../../lib/TopComb/Persistence/GeometricComplexes.lean) | [Audit](../../lib/Audit/PersistenceGeometricComplexes.lean) |
| `TopComb.Persistence.functionRipsBifiltrationInterleaving` | [Lean file](../../lib/TopComb/Persistence/GeometricComplexes.lean) | [Audit](../../lib/Audit/PersistenceGeometricComplexes.lean) |
| `TopComb.HomologyInference.persistentNerveIso` | [Lean file](../../lib/TopComb/HomologyInference/PersistentNerve.lean) | [Audit](../../lib/Audit/HomologyInference.lean) |

## Differences from the paper

The scale of the complexes in Lean is the bound for the diameter; in the paper it is half of this
bound. This accounts for the factor 2 in front of the Gromov–Hausdorff distance.

Theorem 3.1 is available with the strict inequality of the paper and with the weak one, Theorem 3.2
with the weak one.

The spaces are totally bounded and the functions uniformly continuous; the paper has finite spaces.

The distance d¹ between metric spaces with functions is not defined in Lean. The bound is stated for
every correspondence.

For spaces with functions the diagrams are those of the modules restricted to the scales above c,
for every real number c.


## Not formalized

- Theorem 2.5: the distance d¹ is a metric on the isomorphism classes of compact metric spaces with
  continuous functions, and it is given by correspondences.
- Corollary 4.2: the bound for functions that are defined from the metric with a Lipschitz
  condition, with the diameter and the eccentricities as examples.
- Corollary 5.1 and Lemma 5.2: the analogue for metric spaces with measures and the eccentricities
  with exponent p.
- Lemma 6.1 and inequality (7) on truncated filtrations, and the computational part.

## Sources consulted

- https://doi.org/10.1111/j.1467-8659.2009.01516.x (the published paper, all pages)
