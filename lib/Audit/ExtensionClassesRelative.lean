module

import TopComb.EquivariantHopf.ExtensionClasses.RelativeDegrees
import TopComb.EquivariantHopf.ExtensionClasses.RelativeDimension

/-! # Axiom audit of the library: extensions of equivariant maps on a subcomplex

Prints the main results of the modules `TripleClass`, `RelativeGluing`, `RelativeOrbitTypes`,
`RelativeDegrees` and `RelativeDimension` of `TopComb.EquivariantHopf.ExtensionClasses` (the relative form of the
equivariant Hopf theorem for a relative `G`-complex `(X, A)`), from Section 5.3 of Kushkuley and
Balanov's *Geometric Methods in Degree Theory for Equivariant Maps*, and checks that each depends on
no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ExtensionClassesRelative.lean`. -/

#check TopComb.pairToPair
/-- info: 'TopComb.pairToPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairToPair

#check TopComb.pairToSpace_pairToPair
/-- info: 'TopComb.pairToSpace_pairToPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairToSpace_pairToPair

#check TopComb.pairToPair_surjective
/-- info: 'TopComb.pairToPair_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairToPair_surjective

#check TopComb.pairToSpace_empty_bijective
/-- info: 'TopComb.pairToSpace_empty_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairToSpace_empty_bijective

#check TopComb.RelGCWComplex.tripleForgetClass
/-- info: 'TopComb.RelGCWComplex.tripleForgetClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.tripleForgetClass

#check TopComb.RelGCWComplex.exists_weightedNorm_eq_of_homotopy
/-- info: 'TopComb.RelGCWComplex.exists_weightedNorm_eq_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_weightedNorm_eq_of_homotopy

#check TopComb.RelGCWComplex.exists_absoluteWeightedNorm_eq_pairToSpace
/-- info: 'TopComb.RelGCWComplex.exists_absoluteWeightedNorm_eq_pairToSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_absoluteWeightedNorm_eq_pairToSpace

#check TopComb.RelGCWComplex.exists_differenceClass_eq_weightedNorm_pairToPair
/-- info: 'TopComb.RelGCWComplex.exists_differenceClass_eq_weightedNorm_pairToPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_differenceClass_eq_weightedNorm_pairToPair

#check TopComb.RelGCWComplex.tripleForgetClass_injective_iff
/-- info: 'TopComb.RelGCWComplex.tripleForgetClass_injective_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.tripleForgetClass_injective_iff

#check TopComb.RelGCWComplex.exists_equivariant_homotopy_of_triple
/-- info: 'TopComb.RelGCWComplex.exists_equivariant_homotopy_of_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_equivariant_homotopy_of_triple

#check TopComb.RelGCWComplex.tripleForgetClass_injective_iff_homotopicRel
/-- info: 'TopComb.RelGCWComplex.tripleForgetClass_injective_iff_homotopicRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.tripleForgetClass_injective_iff_homotopicRel

#check TopComb.isotropyTypesOff_induction
/-- info: 'TopComb.isotropyTypesOff_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isotropyTypesOff_induction

#check TopComb.union_isotropyIn_addClass
/-- info: 'TopComb.union_isotropyIn_addClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.union_isotropyIn_addClass

#check TopComb.exists_glue_fixedPoints_of_invariant
/-- info: 'TopComb.exists_glue_fixedPoints_of_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_glue_fixedPoints_of_invariant

#check TopComb.IsGHomotopyOnSet
/-- info: 'TopComb.IsGHomotopyOnSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGHomotopyOnSet

#check TopComb.IsGHomotopyOnSet.exists_union_fixedPoints
/-- info: 'TopComb.IsGHomotopyOnSet.exists_union_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGHomotopyOnSet.exists_union_fixedPoints

#check TopComb.RelGCWComplex.isSubcomplex_union_isotropyIn
/-- info: 'TopComb.RelGCWComplex.isSubcomplex_union_isotropyIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isSubcomplex_union_isotropyIn

#check TopComb.relativeWeylSupport
/-- info: 'TopComb.relativeWeylSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relativeWeylSupport

#check TopComb.RelativeExtensionAssumptions
/-- info: 'TopComb.RelativeExtensionAssumptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeExtensionAssumptions

#check TopComb.fixedDifference
/-- info: 'TopComb.fixedDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedDifference

#check TopComb.relativeOrbitComplex
/-- info: 'TopComb.relativeOrbitComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relativeOrbitComplex

#check TopComb.RelativeOrbitInjective
/-- info: 'TopComb.RelativeOrbitInjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeOrbitInjective

#check TopComb.RelativeOrientations
/-- info: 'TopComb.RelativeOrientations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeOrientations

#check TopComb.RelativeExtensionAssumptions.exists_extension
/-- info: 'TopComb.RelativeExtensionAssumptions.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeExtensionAssumptions.exists_extension

#check TopComb.RelativeExtensionAssumptions.exists_weightedNorm_eq
/-- info: 'TopComb.RelativeExtensionAssumptions.exists_weightedNorm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeExtensionAssumptions.exists_weightedNorm_eq

#check TopComb.RelativeExtensionAssumptions.exists_absoluteWeightedNorm_eq_pairToSpace
/-- info: 'TopComb.RelativeExtensionAssumptions.exists_absoluteWeightedNorm_eq_pairToSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeExtensionAssumptions.exists_absoluteWeightedNorm_eq_pairToSpace

#check TopComb.RelativeExtensionAssumptions.exists_fixedDifference_eq
/-- info: 'TopComb.RelativeExtensionAssumptions.exists_fixedDifference_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeExtensionAssumptions.exists_fixedDifference_eq

#check TopComb.RelativeExtensionAssumptions.exists_pair_weightedNorm
/-- info: 'TopComb.RelativeExtensionAssumptions.exists_pair_weightedNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeExtensionAssumptions.exists_pair_weightedNorm

#check TopComb.RelativeExtensionAssumptions.pairToPair_surjective
/-- info: 'TopComb.RelativeExtensionAssumptions.pairToPair_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeExtensionAssumptions.pairToPair_surjective

#check TopComb.RelativeExtensionAssumptions.exists_relativeClasses_equiv
/-- info: 'TopComb.RelativeExtensionAssumptions.exists_relativeClasses_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeExtensionAssumptions.exists_relativeClasses_equiv

#check TopComb.RelativeExtensionAssumptions.exists_relativeClasses_map
/-- info: 'TopComb.RelativeExtensionAssumptions.exists_relativeClasses_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeExtensionAssumptions.exists_relativeClasses_map

#check TopComb.RelativeExtensionAssumptions.relativeOrbitInjective_iff_kernel
/-- info: 'TopComb.RelativeExtensionAssumptions.relativeOrbitInjective_iff_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeExtensionAssumptions.relativeOrbitInjective_iff_kernel

#check TopComb.RelativeExtensionAssumptions.equivariantHomotopicRel_iff
/-- info: 'TopComb.RelativeExtensionAssumptions.equivariantHomotopicRel_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeExtensionAssumptions.equivariantHomotopicRel_iff

#check TopComb.RelativeExtensionAssumptions.relativeOrbitInjective_iff
/-- info: 'TopComb.RelativeExtensionAssumptions.relativeOrbitInjective_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeExtensionAssumptions.relativeOrbitInjective_iff

#check TopComb.RelativeExtensionAssumptions.isGHomotopic_of_homotopy
/-- info: 'TopComb.RelativeExtensionAssumptions.isGHomotopic_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeExtensionAssumptions.isGHomotopic_of_homotopy

#check TopComb.exists_homotopic_eqOn_base
/-- info: 'TopComb.exists_homotopic_eqOn_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopic_eqOn_base

#check TopComb.CellExtensionAssumptions.relative
/-- info: 'TopComb.CellExtensionAssumptions.relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellExtensionAssumptions.relative

#check TopComb.relativeOrbitInjective_empty_iff
/-- info: 'TopComb.relativeOrbitInjective_empty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relativeOrbitInjective_empty_iff

#check TopComb.RelGCWComplex.exists_cube_notMem_base
/-- info: 'TopComb.RelGCWComplex.exists_cube_notMem_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_cube_notMem_base

#check TopComb.RelGCWComplex.add_le_of_hasCoveringDimLE_diff
/-- info: 'TopComb.RelGCWComplex.add_le_of_hasCoveringDimLE_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.add_le_of_hasCoveringDimLE_diff

#check TopComb.RelGCWComplex.fixedAbove_subset_of_hasCoveringDimLE_diff
/-- info: 'TopComb.RelGCWComplex.fixedAbove_subset_of_hasCoveringDimLE_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.fixedAbove_subset_of_hasCoveringDimLE_diff

#check TopComb.exists_gMap_extension_of_hasCoveringDimLE_diff
/-- info: 'TopComb.exists_gMap_extension_of_hasCoveringDimLE_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_gMap_extension_of_hasCoveringDimLE_diff

#check TopComb.RelativeExtensionAssumptions.of_hasCoveringDimLE
/-- info: 'TopComb.RelativeExtensionAssumptions.of_hasCoveringDimLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeExtensionAssumptions.of_hasCoveringDimLE

#check TopComb.RelativeOrbitDegreeInjective
/-- info: 'TopComb.RelativeOrbitDegreeInjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeOrbitDegreeInjective

#check TopComb.RelativeOrbitDegreeInjective.relativeOrbitInjective
/-- info: 'TopComb.RelativeOrbitDegreeInjective.relativeOrbitInjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeOrbitDegreeInjective.relativeOrbitInjective

#check TopComb.RelativeExtensionAssumptions.exists_homotopy_extension_iff
/-- info: 'TopComb.RelativeExtensionAssumptions.exists_homotopy_extension_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeExtensionAssumptions.exists_homotopy_extension_iff

#check TopComb.RelativeExtensionAssumptions.equivariantHomotopicRel_iff_integralPullback
/-- info: 'TopComb.RelativeExtensionAssumptions.equivariantHomotopicRel_iff_integralPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeExtensionAssumptions.equivariantHomotopicRel_iff_integralPullback

#check TopComb.RelativeExtensionAssumptions.relativeOrbitDegreeInjective_iff
/-- info: 'TopComb.RelativeExtensionAssumptions.relativeOrbitDegreeInjective_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeExtensionAssumptions.relativeOrbitDegreeInjective_iff

#check TopComb.RelativeExtensionAssumptions.exists_integralPullback_sub_eq
/-- info: 'TopComb.RelativeExtensionAssumptions.exists_integralPullback_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeExtensionAssumptions.exists_integralPullback_sub_eq

#check TopComb.relativeOrbitDegreeInjective_empty_iff
/-- info: 'TopComb.relativeOrbitDegreeInjective_empty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relativeOrbitDegreeInjective_empty_iff
