module

import TopComb.PartitionLatticeRepresentation.Overview

/-!
# Axiom audit: configuration spaces and the homology of partition lattices

The main declarations of `TopComb.PartitionLatticeRepresentation` and the axioms on which they
depend.
-/

open TopComb.PartitionRep

#check @IsArnoldSystem
#check @TopComb.PartitionRep.isArnoldSystem_pairClass
#check @TopComb.PartitionRep.LatticeHomology
#check @TopComb.PartitionRep.latticeRep
#check @TopComb.PartitionRep.latticeBasis
#check @TopComb.PartitionRep.latticeToAlgebra_latticeClass
#check @TopComb.PartitionRep.natCard_topForest
#check @TopComb.PartitionRep.exists_basis_configurationClass
#check @TopComb.PartitionRep.exists_topCohomologyEquiv
#check @TopComb.PartitionRep.exists_linearEquiv_topCohomology
#check @TopComb.PartitionRep.blockTensorRep
#check @TopComb.PartitionRep.blockTensorBasis
#check @TopComb.PartitionRep.prod_numberingSign_eq
#check @TopComb.PartitionRep.apply_blockToAlgebra
#check @TopComb.PartitionRep.exists_blockCohomologyEquiv
#check @TopComb.PartitionRep.finrank_cohomology_blockConfiguration
#check @TopComb.PartitionRep.blockSign
#check @TopComb.PartitionRep.exists_partitionSummandEquiv
#check @TopComb.PartitionRep.blockCharacter
#check @TopComb.PartitionRep.blockCharacter_eq_pow_succ
#check @TopComb.PartitionRep.partitionStabilizerRep
#check @TopComb.PartitionRep.exists_sum_ind_equiv_of_isInternal
#check @TopComb.PartitionRep.exists_sum_ind_equiv
#check @TopComb.PartitionRep.exists_equiv_of_finrank
#check @TopComb.PartitionRep.finrank_ker_augmentationMap
#check @TopComb.PartitionRep.nonempty_equiv_free_prod_augmentation
#check @TopComb.PartitionRep.finrank_fixed_partitionHomologyRep
#check @TopComb.PartitionRep.nonempty_equiv_partitionHomologyRep
#check @TopComb.PartitionRep.nonempty_equiv_latticeRep
#check @TopComb.PartitionRep.nonempty_equiv_topCohomology

/--
info: 'TopComb.PartitionRep.isArnoldSystem_pairClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.isArnoldSystem_pairClass

/--
info: 'TopComb.PartitionRep.LatticeHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.LatticeHomology

/--
info: 'TopComb.PartitionRep.latticeRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.latticeRep

/--
info: 'TopComb.PartitionRep.latticeBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.latticeBasis

/--
info: 'TopComb.PartitionRep.latticeToAlgebra_latticeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.latticeToAlgebra_latticeClass

/--
info: 'TopComb.PartitionRep.natCard_topForest' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.natCard_topForest

/--
info: 'TopComb.PartitionRep.exists_basis_configurationClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.exists_basis_configurationClass

/--
info: 'TopComb.PartitionRep.exists_topCohomologyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.exists_topCohomologyEquiv

/--
info: 'TopComb.PartitionRep.exists_linearEquiv_topCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.exists_linearEquiv_topCohomology

/--
info: 'TopComb.PartitionRep.blockTensorRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.blockTensorRep

/--
info: 'TopComb.PartitionRep.blockTensorBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.blockTensorBasis

/--
info: 'TopComb.PartitionRep.prod_numberingSign_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.prod_numberingSign_eq

/--
info: 'TopComb.PartitionRep.apply_blockToAlgebra' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.apply_blockToAlgebra

/--
info: 'TopComb.PartitionRep.exists_blockCohomologyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.exists_blockCohomologyEquiv

/--
info: 'TopComb.PartitionRep.finrank_cohomology_blockConfiguration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.finrank_cohomology_blockConfiguration

/--
info: 'TopComb.PartitionRep.blockSign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.blockSign

/--
info: 'TopComb.PartitionRep.exists_partitionSummandEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.exists_partitionSummandEquiv

/--
info: 'TopComb.PartitionRep.blockCharacter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.blockCharacter

/--
info: 'TopComb.PartitionRep.blockCharacter_eq_pow_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.blockCharacter_eq_pow_succ

/--
info: 'TopComb.PartitionRep.partitionStabilizerRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.partitionStabilizerRep

/--
info: 'TopComb.PartitionRep.exists_sum_ind_equiv_of_isInternal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.exists_sum_ind_equiv_of_isInternal

/--
info: 'TopComb.PartitionRep.exists_sum_ind_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.exists_sum_ind_equiv

/--
info: 'TopComb.PartitionRep.exists_equiv_of_finrank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.exists_equiv_of_finrank

/--
info: 'TopComb.PartitionRep.finrank_ker_augmentationMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.finrank_ker_augmentationMap

/--
info: 'TopComb.PartitionRep.nonempty_equiv_free_prod_augmentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.nonempty_equiv_free_prod_augmentation

/--
info: 'TopComb.PartitionRep.finrank_fixed_partitionHomologyRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.finrank_fixed_partitionHomologyRep

/--
info: 'TopComb.PartitionRep.nonempty_equiv_partitionHomologyRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.nonempty_equiv_partitionHomologyRep

/--
info: 'TopComb.PartitionRep.nonempty_equiv_latticeRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.nonempty_equiv_latticeRep

/--
info: 'TopComb.PartitionRep.nonempty_equiv_topCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionRep.nonempty_equiv_topCohomology
