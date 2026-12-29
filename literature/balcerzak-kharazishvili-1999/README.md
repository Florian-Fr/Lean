# On uncountable unions and intersections of measurable sets

Marek Balcerzak, Alexander Kharazishvili, *On uncountable unions and intersections of measurable
sets*, Georgian Math. J. 6 (1999), 201–212.

Source: https://emis.univie.ac.at/journals/GMJ/vol6/v6n3-1.pdf — https://emis.univie.ac.at/journals/GMJ/vol6/v6n3-1.pdf

Formalized in this collection; the authors of the paper were not involved.

The union of an arbitrary family of nondegenerate simplices in ℝⁿ is Lebesgue measurable and has the
Baire property. For sets that are homeomorphic to a simplex the union still has the Baire property,
but for n ≥ 2 it need not be Lebesgue measurable. The paper also compares measure and category for
uncountable intersections, and characterizes the topological spaces with a Vitali covering property
for sets that lie in the closure of their interior. All numbered results: unions of simplices and of
convex sets with nonempty interior, unions of admissible sets and of topological simplices, the
nonmeasurable union, the theorem of Goldstern quoted in the paper and its category analogue, and the
characterization of Vitali spaces with its lemmas.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.UncountableUnions.measurable_iUnion_simplex` | proved | The union of any family of nondegenerate closed n-simplices in ℝⁿ is Lebesgue measurable, that is, measurable up to a null set, and has the Baire property. |
| Theorem 1.1, measure of unions of convex sets | `TopComb.UncountableUnions.nullMeasurableSet_sUnion_of_convex` | proved | The remark after Theorem 1.1 for convex bodies, for any family of convex sets with nonempty interior in a finite-dimensional space. The sets need be neither closed nor bounded. |
| Theorem 1.1, category of unions of convex sets | `TopComb.UncountableUnions.baireMeasurableSet_sUnion_of_convex` | proved | The Baire property of the union for convex sets with nonempty interior in any real topological vector space, as in the remark after Theorem 1.1. |
| Theorem 1.1, union of the interiors (further result) | `TopComb.UncountableUnions.measure_sUnion_sdiff_interiors_eq_zero` | proved | The union of the convex sets and the union of their interiors differ by a null set. The proof uses the density theorem in place of the Vitali covering theorem. |
| Theorem 2.1 | `TopComb.UncountableUnions.isOpenModNowhereDense_sUnion` | proved | In any topological space, the union of a family of sets that lie in the closure of their interior differs from an open set by a nowhere dense set. |
| Theorem 2.1, Baire property | `TopComb.UncountableUnions.baireMeasurableSet_sUnion` | proved | Such a union has the Baire property. |
| Corollary 2.1 | `TopComb.UncountableUnions.baireMeasurableSet_sUnion_topologicalSimplex` | proved | The union of any family of topological n-simplices in ℝⁿ has the Baire property. |
| Corollary 2.1, topological simplices are admissible | `TopComb.UncountableUnions.IsTopologicalSimplex.isAdmissible` | proved | A topological n-simplex in an n-dimensional space lies in the closure of its interior, by invariance of domain. |
| Theorem 2.2 | `TopComb.UncountableUnions.exists_topologicalSimplices_not_nullMeasurableSet` | proved | For every n ≥ 2 there is a family of topological n-simplices in ℝⁿ whose union is not Lebesgue measurable. The formal proof constructs the simplices directly in ℝⁿ and does not use the Jordan curve theorem. |
| Theorem 2.2, nonmeasurable subsets | `TopComb.UncountableUnions.exists_subset_not_nullMeasurableSet` | proved | Every set of positive outer measure in ℝⁿ, n ≥ 1, has a subset that is not Lebesgue measurable. The paper quotes this fact. |
| Theorem 3.1 (M. Goldstern) | `TopComb.UncountableUnions.ae_forall_mem_of_analyticSet_compl` | proved | Let W ⊆ ω^ω × E be coanalytic with sections of full measure that decrease in the first variable. Then the intersection of all sections has full measure. The paper quotes the theorem for a perfect Polish space with a probability measure; the formal statement is for every Polish space with a finite Borel measure. |
| Theorem 3.2 | `TopComb.UncountableUnions.exists_isOpen_countable_iInter_sections` | proved | There is an open set W ⊆ ω^ω × [0,1] with comeagre sections that decrease in the first variable and have a countable intersection. The radii in the formal proof are 1/(t(j)+1). |
| Lemma 4.1 | `TopComb.UncountableUnions.exists_baireKernel` | proved | Every topological space is the disjoint union of an open Baire subspace and a closed meagre set. |
| Lemma 4.1, Banach category theorem | `TopComb.UncountableUnions.isMeagre_sUnion_of_isOpen` | proved | The union of any family of open meagre sets is meagre. The paper quotes this theorem. |
| Lemma 4.2 | `TopComb.UncountableUnions.almostSuslin_tfae` | proved | For a Baire kernel of the space, three conditions are equivalent: the space almost satisfies the Suslin condition, the kernel satisfies it, and every disjoint family of open sets has a countable subfamily with the same union up to a meagre set. |
| Lemma 4.3 | `TopComb.UncountableUnions.exists_pairwiseDisjoint_isNowhereDense_sdiff` | proved | A Vitali covering of a set by admissible sets has a disjoint subfamily that covers the set up to a nowhere dense set. |
| Theorem 4.1 | `TopComb.UncountableUnions.vitaliSpace_tfae` | proved | For a topological space the following are equivalent: it almost satisfies the Suslin condition, it is a Vitali space, and every family of admissible sets is countably approximable. |
| Theorem 4.1, separable spaces (further result) | `TopComb.UncountableUnions.isVitaliSpace_of_separableSpace` | proved | Separable spaces are Vitali spaces. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.UncountableUnions.measurable_iUnion_simplex` | [Lean file](../../lib/TopComb/UncountableUnions/ConvexBodies.lean) | [Audit](../../lib/Audit/UncountableUnions.lean) |
| `TopComb.UncountableUnions.nullMeasurableSet_sUnion_of_convex` | [Lean file](../../lib/TopComb/UncountableUnions/ConvexBodies.lean) | [Audit](../../lib/Audit/UncountableUnions.lean) |
| `TopComb.UncountableUnions.baireMeasurableSet_sUnion_of_convex` | [Lean file](../../lib/TopComb/UncountableUnions/ConvexBodies.lean) | [Audit](../../lib/Audit/UncountableUnions.lean) |
| `TopComb.UncountableUnions.measure_sUnion_sdiff_interiors_eq_zero` | [Lean file](../../lib/TopComb/UncountableUnions/ConvexBodies.lean) | [Audit](../../lib/Audit/UncountableUnions.lean) |
| `TopComb.UncountableUnions.isOpenModNowhereDense_sUnion` | [Lean file](../../lib/TopComb/UncountableUnions/AdmissibleSets.lean) | [Audit](../../lib/Audit/UncountableUnions.lean) |
| `TopComb.UncountableUnions.baireMeasurableSet_sUnion` | [Lean file](../../lib/TopComb/UncountableUnions/AdmissibleSets.lean) | [Audit](../../lib/Audit/UncountableUnions.lean) |
| `TopComb.UncountableUnions.baireMeasurableSet_sUnion_topologicalSimplex` | [Lean file](../../lib/TopComb/UncountableUnions/TopologicalSimplices.lean) | [Audit](../../lib/Audit/UncountableUnions.lean) |
| `TopComb.UncountableUnions.IsTopologicalSimplex.isAdmissible` | [Lean file](../../lib/TopComb/UncountableUnions/TopologicalSimplices.lean) | [Audit](../../lib/Audit/UncountableUnions.lean) |
| `TopComb.UncountableUnions.exists_topologicalSimplices_not_nullMeasurableSet` | [Lean file](../../lib/TopComb/UncountableUnions/TopologicalSimplices.lean) | [Audit](../../lib/Audit/UncountableUnions.lean) |
| `TopComb.UncountableUnions.exists_subset_not_nullMeasurableSet` | [Lean file](../../lib/TopComb/UncountableUnions/TopologicalSimplices.lean) | [Audit](../../lib/Audit/UncountableUnions.lean) |
| `TopComb.UncountableUnions.ae_forall_mem_of_analyticSet_compl` | [Lean file](../../lib/TopComb/UncountableUnions/MonotoneSections.lean) | [Audit](../../lib/Audit/UncountableUnions.lean) |
| `TopComb.UncountableUnions.exists_isOpen_countable_iInter_sections` | [Lean file](../../lib/TopComb/UncountableUnions/MonotoneSections.lean) | [Audit](../../lib/Audit/UncountableUnions.lean) |
| `TopComb.UncountableUnions.exists_baireKernel` | [Lean file](../../lib/TopComb/UncountableUnions/AdmissibleSets.lean) | [Audit](../../lib/Audit/UncountableUnions.lean) |
| `TopComb.UncountableUnions.isMeagre_sUnion_of_isOpen` | [Lean file](../../lib/TopComb/UncountableUnions/AdmissibleSets.lean) | [Audit](../../lib/Audit/UncountableUnions.lean) |
| `TopComb.UncountableUnions.almostSuslin_tfae` | [Lean file](../../lib/TopComb/UncountableUnions/AdmissibleSets.lean) | [Audit](../../lib/Audit/UncountableUnions.lean) |
| `TopComb.UncountableUnions.exists_pairwiseDisjoint_isNowhereDense_sdiff` | [Lean file](../../lib/TopComb/UncountableUnions/AdmissibleSets.lean) | [Audit](../../lib/Audit/UncountableUnions.lean) |
| `TopComb.UncountableUnions.vitaliSpace_tfae` | [Lean file](../../lib/TopComb/UncountableUnions/AdmissibleSets.lean) | [Audit](../../lib/Audit/UncountableUnions.lean) |
| `TopComb.UncountableUnions.isVitaliSpace_of_separableSpace` | [Lean file](../../lib/TopComb/UncountableUnions/AdmissibleSets.lean) | [Audit](../../lib/Audit/UncountableUnions.lean) |

## Differences from the paper

“Lebesgue measurable” is Mathlib’s NullMeasurableSet, measurability up to a null set.

A topological n-simplex is a set that is homeomorphic to the convex hull of n + 1 affinely
independent points in ℝⁿ.

Theorem 3.1 is stated for finite measures and without the condition that the Polish space is
perfect.

The countable approximation of families is defined for the σ-ideal of meagre sets, the only case
that the numbered results use.


## Not formalized

- The remark that the union of simplices in ℝⁿ, n ≥ 2, can be nonprojective.

## Sources consulted

- Printed paper (full text, pp. 201–212)
