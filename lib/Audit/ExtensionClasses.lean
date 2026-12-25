module

import TopComb.EquivariantHopf.ExtensionClasses.OrbitTypes

/-! # Axiom audit of the library: classes of extensions of equivariant maps

Prints the main results of the modules `TopComb.EquivariantHopf.ExtensionClasses.*` (difference
classes in the cohomology of a pair, weighted norms, the classification of equivariant extensions,
and equivariant maps and their classes on fixed point sets), from Section 5.3 of Kushkuley and
Balanov's *Geometric Methods in Degree Theory for Equivariant Maps*, and checks that each depends on
no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ExtensionClasses.lean`. -/

#check TopComb.integralPairCohomology
/-- info: 'TopComb.integralPairCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralPairCohomology

#check TopComb.pairToSpace
/-- info: 'TopComb.pairToSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairToSpace

#check TopComb.pairPullback
/-- info: 'TopComb.pairPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairPullback

#check TopComb.differenceClass
/-- info: 'TopComb.differenceClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.differenceClass

#check TopComb.pairToSpace_differenceClass
/-- info: 'TopComb.pairToSpace_differenceClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairToSpace_differenceClass

#check TopComb.differenceClass_add
/-- info: 'TopComb.differenceClass_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.differenceClass_add

#check TopComb.differenceClass_transport
/-- info: 'TopComb.differenceClass_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.differenceClass_transport

#check TopComb.differenceClass_comp
/-- info: 'TopComb.differenceClass_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.differenceClass_comp

#check TopComb.differenceClass_postcomp
/-- info: 'TopComb.differenceClass_postcomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.differenceClass_postcomp

#check TopComb.weightedNorm
/-- info: 'TopComb.weightedNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weightedNorm

#check TopComb.RelGCWComplex.cochainClass
/-- info: 'TopComb.RelGCWComplex.cochainClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cochainClass

#check TopComb.RelGCWComplex.forgetClass
/-- info: 'TopComb.RelGCWComplex.forgetClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.forgetClass

#check TopComb.RelGCWComplex.exists_normClass
/-- info: 'TopComb.RelGCWComplex.exists_normClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_normClass

#check TopComb.differenceClass
/-- info: 'TopComb.differenceClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.differenceClass

#check TopComb.RelGCWComplex.cochainClass_difference
/-- info: 'TopComb.RelGCWComplex.cochainClass_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cochainClass_difference

#check TopComb.homotopicRel_iff_differenceClass_eq_zero
/-- info: 'TopComb.homotopicRel_iff_differenceClass_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopicRel_iff_differenceClass_eq_zero

#check TopComb.exists_differenceClass_eq
/-- info: 'TopComb.exists_differenceClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_differenceClass_eq

#check TopComb.RelGCWComplex.wholeDifference
/-- info: 'TopComb.RelGCWComplex.wholeDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.wholeDifference

#check TopComb.exists_extensionClasses_equiv
/-- info: 'TopComb.exists_extensionClasses_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extensionClasses_equiv

#check TopComb.RelGCWComplex.exists_weightedNorm_eq_differenceClass
/-- info: 'TopComb.RelGCWComplex.exists_weightedNorm_eq_differenceClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_weightedNorm_eq_differenceClass

#check TopComb.RelGCWComplex.exists_differenceClass_eq_weightedNorm
/-- info: 'TopComb.RelGCWComplex.exists_differenceClass_eq_weightedNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_differenceClass_eq_weightedNorm

#check TopComb.RelGCWComplex.exists_equivariant_homotopy_iff
/-- info: 'TopComb.RelGCWComplex.exists_equivariant_homotopy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_equivariant_homotopy_iff

#check TopComb.RelGCWComplex.exists_equivariantExtensionClasses_equiv
/-- info: 'TopComb.RelGCWComplex.exists_equivariantExtensionClasses_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_equivariantExtensionClasses_equiv

#check TopComb.RelGCWComplex.exists_equivariantExtensionClasses_map
/-- info: 'TopComb.RelGCWComplex.exists_equivariantExtensionClasses_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_equivariantExtensionClasses_map

#check TopComb.RelGCWComplex.exists_coinvariants_classification
/-- info: 'TopComb.RelGCWComplex.exists_coinvariants_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_coinvariants_classification

#check TopComb.RelGCWComplex.exists_absoluteWeightedNorm_eq
/-- info: 'TopComb.RelGCWComplex.exists_absoluteWeightedNorm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_absoluteWeightedNorm_eq

#check TopComb.RelGCWComplex.exists_pair_absoluteWeightedNorm
/-- info: 'TopComb.RelGCWComplex.exists_pair_absoluteWeightedNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_pair_absoluteWeightedNorm

#check TopComb.RelGCWComplex.absoluteForgetClass
/-- info: 'TopComb.RelGCWComplex.absoluteForgetClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.absoluteForgetClass

#check TopComb.RelGCWComplex.absoluteForgetClass_injective_iff
/-- info: 'TopComb.RelGCWComplex.absoluteForgetClass_injective_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.absoluteForgetClass_injective_iff

#check TopComb.RelGCWComplex.exists_equivariant_homotopy_of_absolute
/-- info: 'TopComb.RelGCWComplex.exists_equivariant_homotopy_of_absolute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_equivariant_homotopy_of_absolute

#check TopComb.RelGCWComplex.absoluteForgetClass_injective_iff_homotopicRel
/-- info: 'TopComb.RelGCWComplex.absoluteForgetClass_injective_iff_homotopicRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.absoluteForgetClass_injective_iff_homotopicRel

#check TopComb.CellExtensionAssumptions
/-- info: 'TopComb.CellExtensionAssumptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellExtensionAssumptions

#check TopComb.CellExtensionAssumptions.of_hasCoveringDimLE
/-- info: 'TopComb.CellExtensionAssumptions.of_hasCoveringDimLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellExtensionAssumptions.of_hasCoveringDimLE

#check TopComb.CellExtensionAssumptions.nonempty_gHomotopySet
/-- info: 'TopComb.CellExtensionAssumptions.nonempty_gHomotopySet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellExtensionAssumptions.nonempty_gHomotopySet

#check TopComb.CellExtensionAssumptions.exists_absoluteWeightedNorm_eq
/-- info: 'TopComb.CellExtensionAssumptions.exists_absoluteWeightedNorm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellExtensionAssumptions.exists_absoluteWeightedNorm_eq

#check TopComb.CellExtensionAssumptions.exists_pair_absoluteWeightedNorm
/-- info: 'TopComb.CellExtensionAssumptions.exists_pair_absoluteWeightedNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellExtensionAssumptions.exists_pair_absoluteWeightedNorm

#check TopComb.OrbitInjective
/-- info: 'TopComb.OrbitInjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitInjective

#check TopComb.CellExtensionAssumptions.isGHomotopic_iff
/-- info: 'TopComb.CellExtensionAssumptions.isGHomotopic_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellExtensionAssumptions.isGHomotopic_iff

#check TopComb.CellExtensionAssumptions.orbitInjective_iff
/-- info: 'TopComb.CellExtensionAssumptions.orbitInjective_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellExtensionAssumptions.orbitInjective_iff
