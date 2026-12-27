# Cone and constrained colorful Carathéodory theorems

Pavle V. M. Blagojević, Roman Karasev, Bálint Zsigri, *Cone and constrained colorful Carathéodory
theorems*, preprint (2026).

Source: arXiv:2607.06172 — https://arxiv.org/abs/2607.06172

Formalized in this collection; the authors of the paper were not involved.

Colorful Carathéodory theorems are proved with a matroid in place of the colors, with a cone in
place of a convex hull, and with a graph that restricts the choice of the points of two colors. Most
of them hold for oriented matroids. Theorems 1.5 to 1.10, 2.6 and 3.2, Corollaries 2.8 and 2.9,
Example 2.5 and Propositions 5.7 and 5.14.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.5 | `TopComb.exists_indep_zero_mem_convexHull_of_spanning` | proved | A form with a matroid for points in ℝ^d. |
| Theorem 1.6 | `TopComb.OrientedMatroid.exists_indep_containsPosCircuit` | proved | The theorem of Holmsen for an oriented matroid and a matroid. |
| Theorem 1.7 | `TopComb.exists_constrained_transversal_zero_mem_convexHull` | proved | The points of two colors are joined by an edge of a given connected graph. |
| Theorem 1.7, oriented matroids | `TopComb.OrientedMatroid.exists_transversal_adj_containsPosCircuit` | proved | The same for oriented matroids. |
| Theorem 1.8 | `TopComb.OrientedMatroid.exists_indep_mem_hull` | proved | The cone version with a matroid. |
| Theorem 1.9 | `TopComb.OrientedMatroid.exists_transversal_mem_hull` | proved | The cone version with colors. |
| Theorem 1.10 | `TopComb.OrientedMatroid.exists_transversal_mem_hull_of_pairwise` | proved | The cone version with a condition on pairs of colors. |
| Example 2.5 | `TopComb.not_exists_transversal_cubeGraph` | proved | Two pairs of colors cannot be restricted at the same time. |
| Theorem 2.6 | `TopComb.OrientedMatroid.exists_mem_threeClassComplex_containsPosCircuit` | proved | Three colors with three points each, with one edge excluded for every pair of colors. |
| Corollary 2.8 | `TopComb.exists_constrained_tverberg_partition` | proved | A Tverberg partition in which two points satisfy a restriction given by a graph. |
| Corollary 2.9 | `TopComb.exists_tverberg_partition_ne` | proved | For at least three parts two given points can be put into different parts. |
| Theorem 3.2 | `TopComb.Leray.IsNearPredLeray.exists_notMem` | proved | A highly connected complex is not contained in a complex with the near-Leray property. |
| Proposition 5.7 | `TopComb.OrientedMatroid.isNearPredLeray_supportComplex` | proved | The sets without a positive circuit form a complex with the near-Leray property. |
| Proposition 5.14 | `TopComb.OrientedMatroid.isPredLeray_avoidingComplex` | proved | The sets whose convex hull omits an element form a complex with the Leray property. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exists_indep_zero_mem_convexHull_of_spanning` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/SpanningSets.lean) | [Audit](../../lib/Audit/ConeColorfulCaratheodory.lean) |
| `TopComb.OrientedMatroid.exists_indep_containsPosCircuit` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/OrientedMatroidTheorems.lean) | [Audit](../../lib/Audit/ConeColorfulCaratheodory.lean) |
| `TopComb.exists_constrained_transversal_zero_mem_convexHull` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/Vectors.lean) | [Audit](../../lib/Audit/ConeColorfulCaratheodory.lean) |
| `TopComb.OrientedMatroid.exists_transversal_adj_containsPosCircuit` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/OrientedMatroidTheorems.lean) | [Audit](../../lib/Audit/ConeColorfulCaratheodory.lean) |
| `TopComb.OrientedMatroid.exists_indep_mem_hull` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/OrientedMatroidTheorems.lean) | [Audit](../../lib/Audit/ConeColorfulCaratheodory.lean) |
| `TopComb.OrientedMatroid.exists_transversal_mem_hull` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/OrientedMatroidTheorems.lean) | [Audit](../../lib/Audit/ConeColorfulCaratheodory.lean) |
| `TopComb.OrientedMatroid.exists_transversal_mem_hull_of_pairwise` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/OrientedMatroidTheorems.lean) | [Audit](../../lib/Audit/ConeColorfulCaratheodory.lean) |
| `TopComb.not_exists_transversal_cubeGraph` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/CubeExample.lean) | [Audit](../../lib/Audit/ConeColorfulCaratheodory.lean) |
| `TopComb.OrientedMatroid.exists_mem_threeClassComplex_containsPosCircuit` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/OrientedMatroidThreeClasses.lean) | [Audit](../../lib/Audit/ConeColorfulCaratheodory.lean) |
| `TopComb.exists_constrained_tverberg_partition` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/Tverberg.lean) | [Audit](../../lib/Audit/ConeColorfulCaratheodory.lean) |
| `TopComb.exists_tverberg_partition_ne` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/Tverberg.lean) | [Audit](../../lib/Audit/ConeColorfulCaratheodory.lean) |
| `TopComb.Leray.IsNearPredLeray.exists_notMem` | [Lean file](../../lib/TopComb/Leray/NonContainment.lean) | [Audit](../../lib/Audit/ConeColorfulCaratheodory.lean) |
| `TopComb.OrientedMatroid.isNearPredLeray_supportComplex` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/OrientedMatroidLeray.lean) | [Audit](../../lib/Audit/ConeColorfulCaratheodory.lean) |
| `TopComb.OrientedMatroid.isPredLeray_avoidingComplex` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/OrientedMatroidLeray.lean) | [Audit](../../lib/Audit/ConeColorfulCaratheodory.lean) |

## Differences from the paper

The color classes are nonempty in Theorems 1.9 and 1.10.

Homology is used in place of cohomology.

The Leray properties are proved by induction on the rank and on the number of elements, without
homotopy types.


## Not formalized

- Statements 2.1 to 2.4 on implications between the theorems.
- The homotopy types of links in Section 5.
- The appendix.

## Sources consulted

- arXiv:2607.06172v1 (full text)
