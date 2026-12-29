# Generalised Mycielski graphs and the Borsuk–Ulam theorem

Tobias Müller, Matěj Stehlík, *Generalised Mycielski graphs and the Borsuk–Ulam theorem*, Electronic
Journal of Combinatorics 26(4) (2019), #P4.81 (2017).

Source: arXiv:1710.01072 — https://arxiv.org/abs/1710.01072

Formalized in this collection; the authors of the paper were not involved.

The theorem of Stiebitz that every graph obtained from an edge by k - 2 generalized Mycielski
constructions has chromatic number at least k is equivalent to the Borsuk–Ulam theorem. Theorems
1.1, 1.2 and 2.1, Corollary 3.1, Lemma 4.1 and the equivalence of the theorems of Stiebitz and
Borsuk–Ulam.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 (Stiebitz) | `TopComb.IsIteratedMycielski.le_chromaticNumber` | proved | Every graph obtained from an edge by k - 2 generalized Mycielski constructions has chromatic number at least k. |
| Theorem 1.1, equality | `TopComb.IsIteratedMycielski.chromaticNumber_eq` | proved | The chromatic number is equal to k. |
| Equivalence | `TopComb.forall_le_chromaticNumber_iff_forall_not_exists_odd_map` | proved | The lower bound of Stiebitz for all k holds if and only if for no m there is a continuous odd map from the sphere of dimension m + 1 to the sphere of dimension m. |
| Section 4, Borsuk–Ulam from Stiebitz | `TopComb.not_exists_odd_map_of_not_colorable` | proved | If no graph of the class with parameter m + 3 can be colored with m + 2 colors, there is no continuous odd map from the sphere of dimension m + 1 to the sphere of dimension m. |
| Stiebitz from Borsuk–Ulam | `TopComb.IsIteratedMycielski.not_colorable_of_not_exists_odd_map` | proved | If there is no continuous odd map from the sphere of dimension m + 1 to the sphere of dimension m, no graph of the class with parameter m + 2 can be colored with m + 1 colors. |
| Lemma 4.1 | `TopComb.exists_isIteratedMycielski_almost_antipodal` | proved | For every n and δ > 0 some graph of the class with parameter n + 2 can be placed on the n-sphere such that the ends of every edge are antipodal up to δ. |
| Lemma 4.1, Borsuk graphs | `TopComb.exists_isIteratedMycielski_hom_borsukGraph` | proved | Such a graph is a subgraph of the Borsuk graph with distance √(4 - δ²). |
| Theorem 1.2 | `TopComb.not_exists_odd_map_sphere` | proved | The Borsuk–Ulam theorem for maps that commute with the antipodal maps. |
| Theorem 2.1 | `TopComb.CSTriangulation.odd_ncard_posAlternating` | proved | The lemma of Fan: the number of positive alternating simplices is odd. |
| Corollary 3.1 | `TopComb.CSTriangulation.exists_complementary_edge_of_signs` | proved | If the antisymmetric labels of a symmetric triangulation of the d-sphere are among ±1, …, ±(d + 1) and every d-simplex has labels of both signs, some edge has opposite labels. |
| Section 3 | `TopComb.CSTriangulation.le_chromaticNumber_of_antisymmetric` | proved | The lower bound d + 2 for the chromatic number of a graph that is given by a symmetric triangulation of the d-sphere with an antisymmetric coloring with two colors. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.IsIteratedMycielski.le_chromaticNumber` | [Lean file](../../lib/TopComb/Index/MycielskiBorsukUlam.lean) | [Audit](../../lib/Audit/MycielskiBorsukUlam.lean) |
| `TopComb.IsIteratedMycielski.chromaticNumber_eq` | [Lean file](../../lib/TopComb/Index/MycielskiBorsukUlam.lean) | [Audit](../../lib/Audit/MycielskiBorsukUlam.lean) |
| `TopComb.forall_le_chromaticNumber_iff_forall_not_exists_odd_map` | [Lean file](../../lib/TopComb/Index/MycielskiBorsukUlam.lean) | [Audit](../../lib/Audit/MycielskiBorsukUlam.lean) |
| `TopComb.not_exists_odd_map_of_not_colorable` | [Lean file](../../lib/TopComb/Index/MycielskiBorsukUlam.lean) | [Audit](../../lib/Audit/MycielskiBorsukUlam.lean) |
| `TopComb.IsIteratedMycielski.not_colorable_of_not_exists_odd_map` | [Lean file](../../lib/TopComb/Index/MycielskiBorsukUlam.lean) | [Audit](../../lib/Audit/MycielskiBorsukUlam.lean) |
| `TopComb.exists_isIteratedMycielski_almost_antipodal` | [Lean file](../../lib/TopComb/Index/MycielskiBorsukUlam.lean) | [Audit](../../lib/Audit/MycielskiBorsukUlam.lean) |
| `TopComb.exists_isIteratedMycielski_hom_borsukGraph` | [Lean file](../../lib/TopComb/Index/MycielskiBorsukUlam.lean) | [Audit](../../lib/Audit/MycielskiBorsukUlam.lean) |
| `TopComb.not_exists_odd_map_sphere` | [Lean file](../../lib/TopComb/Index/MycielskiBorsukUlam.lean) | [Audit](../../lib/Audit/MycielskiBorsukUlam.lean) |
| `TopComb.CSTriangulation.odd_ncard_posAlternating` | [Lean file](../../lib/TopComb/Simplicial/FanLemma.lean) | [Audit](../../lib/Audit/MycielskiBorsukUlam.lean) |
| `TopComb.CSTriangulation.exists_complementary_edge_of_signs` | [Lean file](../../lib/TopComb/Simplicial/FanColorings.lean) | [Audit](../../lib/Audit/MycielskiBorsukUlam.lean) |
| `TopComb.CSTriangulation.le_chromaticNumber_of_antisymmetric` | [Lean file](../../lib/TopComb/Simplicial/FanColorings.lean) | [Audit](../../lib/Audit/MycielskiBorsukUlam.lean) |

## Differences from the paper

Corollary 3.1 is proved without the condition that the triangulation is aligned with hemispheres.

The map in Lemma 4.1 is chosen injective.

The lower bound of Stiebitz is derived from the coindex of box complexes, that is, from the
Borsuk–Ulam theorem.


## Not formalized

- Theorem 2.2 of Kaiser and Stehlík, which is quoted: the graphs of the class are given by symmetric
  triangulations of spheres. For this reason the derivation of the theorem of Stiebitz from the
  lemma of Fan is formalized only for graphs that are given by such triangulations.
- Theorem 1.3 on Schrijver graphs, which is quoted.

## Sources consulted

- arXiv:1710.01072v1 (full text)
