# Tropical Carathéodory with Matroids

Georg Loho, Raman Sanyal, *Tropical Carathéodory with Matroids*, arXiv (2019).

Source: arXiv:1912.11262 — https://arxiv.org/abs/1912.11262

Formalized in this collection; the authors of the paper were not involved.

Bárány’s colorful Carathéodory theorem has a generalization of Kalai and Meshulam in which a matroid
replaces the color classes. The paper proves versions of this theorem in tropical convexity by an
exchange argument for bases, describes the support complexes of tropical configurations, and shows
that tropical colorful linear programming is NP-complete. All numbered theorems, lemmas,
propositions and corollaries of Sections 1 to 3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.3 | `TopComb.TropicalConvexity.exists_isBase_zero_mem_tropicalConvexHull` | proved | For a matroid of rank at least d + 1: if 0 is in the tropical convex hull of V(B ∪ C) for all bases B and cocircuits C, then it is in the hull of V(B) for some base B. |
| Theorem 1.3, spanning sets | `TopComb.TropicalConvexity.exists_isBase_coe_mem_tropicalConvexHull_of_spanning` | proved | For every rank it suffices that the point is in the hull of V(S) for all spanning sets S whose complement has rank at most d. |
| Theorem 1.3, small rank | `TopComb.TropicalConvexity.exists_matroid_forall_isBase_notMem_tropicalConvexHull` | proved | For every r ≤ d there is a matroid of rank r such that 0 is in the tropical convex hull of V(C) for every cocircuit C and of V(B) for no base B. |
| Tropical colorful Carathéodory theorem | `TopComb.TropicalConvexity.exists_colorful_coe_mem_tropicalConvexHull` | proved | A point with finite coordinates in the tropical convex hulls of d + 1 sets is in the hull of a set with one point of each of them. |
| Tropical colorful theorem, strong form | `TopComb.TropicalConvexity.exists_colorful_coe_mem_tropicalConvexHull_of_union_transversal` | proved | It suffices that the point is in the hull of each class together with any choice of one point from each other class. |
| Theorem 2.1 | `TopComb.exists_isBase_zero_mem_convexHull_of_isCocircuit` | proved | The statement of Theorem 1.3 for convex hulls in a real vector space of dimension d and rank at least d + 1. |
| Theorem 2.1, small rank | `TopComb.TropicalConvexity.exists_matroid_forall_isBase_notMem_convexHull` | proved | For every r ≤ d there is a matroid of rank r such that 0 is in the convex hull of V(C) for every cocircuit C and of V(B) for no base B. |
| Lemma 2.2 | `TopComb.MatroidGeometry.indep_insert_iff_exists_isCocircuit` | proved | An independent set A stays independent with an additional element e if and only if a cocircuit contains e and is disjoint from A. |
| Corollary 2.3 | `TopComb.exists_isBase_mem_zero_mem_convexHull_of_spanning` | proved | Under the condition of Theorem 1.2 every element that is not a loop is in a base B such that 0 is in the convex hull of V(B). |
| Corollary 2.3, bases and cocircuits | `TopComb.exists_isBase_mem_zero_mem_convexHull_of_isCocircuit` | proved | The same under the condition of Theorem 2.1, for rank at least d + 1. |
| Section 2.1, partition matroids | `TopComb.MatroidGeometry.isCocircuit_partitionMatroid_iff` | proved | The cocircuits of a partition matroid are the classes of the partition. |
| Section 2.1, cocircuits as blocker | `TopComb.MatroidGeometry.blocker_isBase` | proved | The cocircuits are the minimal sets that meet every base. |
| Section 2.1, blocker of the blocker | `TopComb.MatroidGeometry.blocker_blocker` | proved | The blocker of the blocker of a clutter on a finite set is the clutter. |
| Proposition 2.4 | `TopComb.MatroidGeometry.exists_isBase_iff_forall_insert_sdiff_mem` | proved | A nonempty clutter is the set of bases of a matroid if and only if (H \ K) ∪ k is in it for all H in the clutter and K in the blocker with exactly one common element, and all k in K. |
| Lemma 2.6 | `TopComb.TropicalConvexity.coe_mem_tropicalConvexHull_range_iff_covectorGraph` | proved | A point with finite coordinates is in the tropical convex hull of a family of points if and only if no sector is isolated in the covector graph. |
| Corollary 2.7 | `TopComb.TropicalConvexity.exists_isBase_mem_zero_mem_tropicalConvexHull` | proved | Under the conditions of Theorem 1.3, with rank at least d + 1, every element that is not a loop is in a base B such that 0 is in the tropical convex hull of V(B). |
| Corollary 2.10 | `TopComb.exists_isBase_zero_mem_convexHull_of_two_le_encard_inter` | proved | For rank at least d + 1: if 0 is in the convex hull of V(S) for every set S that meets every base in at least two elements, then it is in the hull of V(B) for some base B. |
| Theorem 2.11 | `TopComb.TropicalConvexity.exists_isBase_zero_mem_tropicalConvexHull_of_isCocircuit_union` | proved | For rank at least d + 1: if 0 is in the tropical convex hull of V(C ∪ D) for any two distinct cocircuits C and D, then it is in the hull of V(B) for some base B. |
| Theorem 2.11 for color classes | `TopComb.TropicalConvexity.exists_colorful_coe_mem_tropicalConvexHull_of_pairwise` | proved | A point in the tropical convex hulls of all unions of two of d + 1 nonempty sets is in the hull of a set with one point of each of them. |
| Proposition 2.12 | `TopComb.TropicalConvexity.exists_tropicalSupportComplex_eq_iff` | proved | A simplicial complex with m facets is the support complex of points with m - 1 tropical coordinates if and only if no element is in all facets. |
| Proposition 2.12 with m coordinates | `TopComb.TropicalConvexity.exists_tropicalSupportComplex_eq` | proved | Every simplicial complex with m facets is the support complex of points with m tropical coordinates. |
| Theorem 3.1 | `TopComb.TropicalConvexity.zeroTropicalPrograms_mem_P` | proved | The feasibility of systems of tropical linear inequalities with coefficients and variables in {-∞, 0} is decidable in polynomial time. |
| Theorem 3.1, matrix form | `TopComb.TropicalConvexity.ZeroTropicalProgram.exists_isSolution_ofMatrix_iff` | proved | The instances of the decision problem include all systems A ⊙ x ⊕ a ≤ B ⊙ x ⊕ b. |
| Theorem 3.1, a solution | `TopComb.TropicalConvexity.ZeroTropicalProgram.computableInPolyTime_greatestZeroSet` | proved | The greatest solution of a feasible system is computable in polynomial time. |
| Section 3.2, equation (7) | `TopComb.TropicalConvexity.exists_isColorfulSolution_iff` | proved | A tropical colorful linear program is solvable if and only if a choice of one column of each color has, for every row, a column whose entry in this row is finite and the largest one of the column. |
| Theorem 3.3 | `TopComb.TropicalConvexity.tropicalColorfulProgramming_npComplete` | proved | Tropical colorful linear programming with entries in ℤ ∪ {-∞} is NP-complete. |
| Theorem 3.3, instances | `TopComb.TropicalConvexity.TropicalColorfulInstance.ofMatrix_mem_iff` | proved | The instance of a matrix with colored columns is in the decision problem if and only if the program has a solution with entries in ℝ ∪ {-∞}. |
| Theorem 3.3, entries 0 and -∞ | `TopComb.TropicalConvexity.zeroTropicalColorfulProgramming_npComplete` | proved | The problem remains NP-complete for entries 0 and -∞ and color classes with two elements. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.TropicalConvexity.exists_isBase_zero_mem_tropicalConvexHull` | [Lean file](../../lib/TopComb/TropicalConvexity/MatroidCaratheodory.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.TropicalConvexity.exists_isBase_coe_mem_tropicalConvexHull_of_spanning` | [Lean file](../../lib/TopComb/TropicalConvexity/MatroidCaratheodory.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.TropicalConvexity.exists_matroid_forall_isBase_notMem_tropicalConvexHull` | [Lean file](../../lib/TopComb/TropicalConvexity/RankCondition.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.TropicalConvexity.exists_colorful_coe_mem_tropicalConvexHull` | [Lean file](../../lib/TopComb/TropicalConvexity/MatroidCaratheodory.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.TropicalConvexity.exists_colorful_coe_mem_tropicalConvexHull_of_union_transversal` | [Lean file](../../lib/TopComb/TropicalConvexity/MatroidCaratheodory.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.exists_isBase_zero_mem_convexHull_of_isCocircuit` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/BasesCocircuits.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.TropicalConvexity.exists_matroid_forall_isBase_notMem_convexHull` | [Lean file](../../lib/TopComb/TropicalConvexity/RankCondition.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.MatroidGeometry.indep_insert_iff_exists_isCocircuit` | [Lean file](../../lib/TopComb/MatroidGeometry/BasisCoverings.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.exists_isBase_mem_zero_mem_convexHull_of_spanning` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/BasesCocircuits.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.exists_isBase_mem_zero_mem_convexHull_of_isCocircuit` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/BasesCocircuits.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.MatroidGeometry.isCocircuit_partitionMatroid_iff` | [Lean file](../../lib/TopComb/MatroidGeometry/PartitionMatroid.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.MatroidGeometry.blocker_isBase` | [Lean file](../../lib/TopComb/MatroidGeometry/ClutterBlocker.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.MatroidGeometry.blocker_blocker` | [Lean file](../../lib/TopComb/MatroidGeometry/ClutterBlocker.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.MatroidGeometry.exists_isBase_iff_forall_insert_sdiff_mem` | [Lean file](../../lib/TopComb/MatroidGeometry/ClutterBlocker.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.TropicalConvexity.coe_mem_tropicalConvexHull_range_iff_covectorGraph` | [Lean file](../../lib/TopComb/TropicalConvexity/Hull.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.TropicalConvexity.exists_isBase_mem_zero_mem_tropicalConvexHull` | [Lean file](../../lib/TopComb/TropicalConvexity/MatroidCaratheodory.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.exists_isBase_zero_mem_convexHull_of_two_le_encard_inter` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/BasesCocircuits.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.TropicalConvexity.exists_isBase_zero_mem_tropicalConvexHull_of_isCocircuit_union` | [Lean file](../../lib/TopComb/TropicalConvexity/MatroidCaratheodory.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.TropicalConvexity.exists_colorful_coe_mem_tropicalConvexHull_of_pairwise` | [Lean file](../../lib/TopComb/TropicalConvexity/MatroidCaratheodory.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.TropicalConvexity.exists_tropicalSupportComplex_eq_iff` | [Lean file](../../lib/TopComb/TropicalConvexity/SupportComplex.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.TropicalConvexity.exists_tropicalSupportComplex_eq` | [Lean file](../../lib/TopComb/TropicalConvexity/SupportComplex.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.TropicalConvexity.zeroTropicalPrograms_mem_P` | [Lean file](../../lib/TopComb/TropicalConvexity/ZeroTropicalPrograms.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.TropicalConvexity.ZeroTropicalProgram.exists_isSolution_ofMatrix_iff` | [Lean file](../../lib/TopComb/TropicalConvexity/ZeroTropicalPrograms.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.TropicalConvexity.ZeroTropicalProgram.computableInPolyTime_greatestZeroSet` | [Lean file](../../lib/TopComb/TropicalConvexity/ZeroTropicalPrograms.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.TropicalConvexity.exists_isColorfulSolution_iff` | [Lean file](../../lib/TopComb/TropicalConvexity/ColorfulProgram.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.TropicalConvexity.tropicalColorfulProgramming_npComplete` | [Lean file](../../lib/TopComb/TropicalConvexity/ColorfulProgramNPComplete.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.TropicalConvexity.TropicalColorfulInstance.ofMatrix_mem_iff` | [Lean file](../../lib/TopComb/TropicalConvexity/ColorfulProgramInstance.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |
| `TopComb.TropicalConvexity.zeroTropicalColorfulProgramming_npComplete` | [Lean file](../../lib/TopComb/TropicalConvexity/ColorfulProgramNPComplete.lean) | [Audit](../../lib/Audit/TropicalCaratheodory.lean) |

## Differences from the paper

Theorems 1.3 and 2.1 and Corollaries 2.7 and 2.10 are printed without a condition on the rank; the
text before Theorem 2.1 reduces to rank d + 1. The rank is assumed to be at least d + 1; examples
show that no smaller rank suffices in Theorems 1.3 and 2.1. Theorem 2.11 is printed for rank d + 1.

Corollary 2.7 includes that the base contains the prescribed element, as the text before the
corollary says.

Proposition 2.4 is stated for pairs of sets with exactly one common element, as in its proof, and
for nonempty clutters.

Proposition 2.12 has the condition that no element is in all facets, or one coordinate more.

Theorem 3.1 is proved for all systems of inequalities with constant terms. This covers the equations
of the paper and the inequalities (6), which have different solutions: the vector with all entries
-∞ satisfies only the inequalities, and a vector with exactly one entry 0 satisfies only the
equation.

In Theorem 3.3 the entries are integers in binary or -∞. The reduction starts from the
satisfiability problem; the paper uses three-dimensional matching.

The tropical theorems are proved for every point with finite coordinates in place of 0 and for
matroids on infinite sets.


## Not formalized

- Section 4: Theorem 4.1 on polymatroids, which the paper quotes, Propositions 4.2, 4.3 and 4.5,
  Corollary 4.6 on signed tropical colorful linear programming, and Example 4.4.
- Remark 2.5 on general ordered fields and Puiseux series, Example 3.2 and Remark 3.4.
- The linear running time and the P-completeness of the satisfiability of Horn formulas, which the
  paper quotes.
- Theorems 1.1, 1.2, 2.8 and 2.9, which the paper quotes, are proved in other modules of the
  library.

## Sources consulted

- arXiv:1912.11262v1 (full text)
