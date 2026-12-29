import TopComb.UncountableUnions.AdmissibleSets
import TopComb.UncountableUnions.ConvexBodies
import TopComb.UncountableUnions.MonotoneSections
import TopComb.UncountableUnions.TopologicalSimplices

/-! # Axiom audit of the library: uncountable unions and intersections of measurable sets

Source: M. Balcerzak, A. Kharazishvili, *On uncountable unions and intersections of measurable
sets*, Georgian Math. J. 6 (1999), 201–212. Each result is checked to depend on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env
lean -DwarningAsError=true Audit/UncountableUnions.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Theorem 1.1: unions of simplices, and of convex sets with nonempty interior.
#check TopComb.UncountableUnions.measurable_iUnion_simplex

/-- info: 'TopComb.UncountableUnions.measurable_iUnion_simplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UncountableUnions.measurable_iUnion_simplex

#check TopComb.UncountableUnions.nullMeasurableSet_sUnion_of_convex

/-- info: 'TopComb.UncountableUnions.nullMeasurableSet_sUnion_of_convex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UncountableUnions.nullMeasurableSet_sUnion_of_convex

#check TopComb.UncountableUnions.baireMeasurableSet_sUnion_of_convex

/-- info: 'TopComb.UncountableUnions.baireMeasurableSet_sUnion_of_convex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UncountableUnions.baireMeasurableSet_sUnion_of_convex

#check TopComb.UncountableUnions.measure_sUnion_sdiff_interiors_eq_zero

/-- info: 'TopComb.UncountableUnions.measure_sUnion_sdiff_interiors_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UncountableUnions.measure_sUnion_sdiff_interiors_eq_zero

-- Theorem 2.1: unions of admissible sets.
#check TopComb.UncountableUnions.isOpenModNowhereDense_sUnion

/-- info: 'TopComb.UncountableUnions.isOpenModNowhereDense_sUnion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UncountableUnions.isOpenModNowhereDense_sUnion

#check TopComb.UncountableUnions.baireMeasurableSet_sUnion

/-- info: 'TopComb.UncountableUnions.baireMeasurableSet_sUnion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UncountableUnions.baireMeasurableSet_sUnion

-- Corollary 2.1: unions of topological simplices.
#check TopComb.UncountableUnions.IsTopologicalSimplex.isAdmissible

/-- info: 'TopComb.UncountableUnions.IsTopologicalSimplex.isAdmissible' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UncountableUnions.IsTopologicalSimplex.isAdmissible

#check TopComb.UncountableUnions.baireMeasurableSet_sUnion_topologicalSimplex

/-- info: 'TopComb.UncountableUnions.baireMeasurableSet_sUnion_topologicalSimplex'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UncountableUnions.baireMeasurableSet_sUnion_topologicalSimplex

-- Theorem 2.2: a union of topological simplices that is not Lebesgue measurable.
#check TopComb.UncountableUnions.exists_topologicalSimplices_not_nullMeasurableSet

/-- info: 'TopComb.UncountableUnions.exists_topologicalSimplices_not_nullMeasurableSet'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UncountableUnions.exists_topologicalSimplices_not_nullMeasurableSet

#check TopComb.UncountableUnions.exists_subset_not_nullMeasurableSet

/-- info: 'TopComb.UncountableUnions.exists_subset_not_nullMeasurableSet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UncountableUnions.exists_subset_not_nullMeasurableSet

-- Theorem 3.1 (M. Goldstern).
#check TopComb.UncountableUnions.ae_forall_mem_of_analyticSet_compl

/-- info: 'TopComb.UncountableUnions.ae_forall_mem_of_analyticSet_compl' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UncountableUnions.ae_forall_mem_of_analyticSet_compl

-- Theorem 3.2.
#check TopComb.UncountableUnions.exists_isOpen_countable_iInter_sections

/-- info: 'TopComb.UncountableUnions.exists_isOpen_countable_iInter_sections' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UncountableUnions.exists_isOpen_countable_iInter_sections

-- Lemmas 4.1 to 4.3.
#check TopComb.UncountableUnions.isMeagre_sUnion_of_isOpen

/-- info: 'TopComb.UncountableUnions.isMeagre_sUnion_of_isOpen' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UncountableUnions.isMeagre_sUnion_of_isOpen

#check TopComb.UncountableUnions.exists_baireKernel

/-- info: 'TopComb.UncountableUnions.exists_baireKernel' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UncountableUnions.exists_baireKernel

#check TopComb.UncountableUnions.almostSuslin_tfae

/-- info: 'TopComb.UncountableUnions.almostSuslin_tfae' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UncountableUnions.almostSuslin_tfae

#check TopComb.UncountableUnions.exists_pairwiseDisjoint_isNowhereDense_sdiff

/-- info: 'TopComb.UncountableUnions.exists_pairwiseDisjoint_isNowhereDense_sdiff'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UncountableUnions.exists_pairwiseDisjoint_isNowhereDense_sdiff

-- Theorem 4.1.
#check TopComb.UncountableUnions.vitaliSpace_tfae

/-- info: 'TopComb.UncountableUnions.vitaliSpace_tfae' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UncountableUnions.vitaliSpace_tfae

#check TopComb.UncountableUnions.isVitaliSpace_of_separableSpace

/-- info: 'TopComb.UncountableUnions.isVitaliSpace_of_separableSpace' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UncountableUnions.isVitaliSpace_of_separableSpace
