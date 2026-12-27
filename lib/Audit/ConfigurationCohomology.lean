module

import TopComb.ConfigurationCohomology.Overview

/-!
# Axiom audit: the cohomology of configuration spaces and partitions

The main declarations of `TopComb.ConfigurationCohomology` and the axioms on which they depend.
-/

open TopComb.ConfigurationCohomology

#check @exists_ringPull_eq
#check @exists_eq_add_sum_sectionClass_mul
#check @eq_zero_of_add_sum_sectionClass_mul_eq_zero
#check @blockConfigurationHomeomorph
#check @exists_basis_forestClass
#check @card_quotient_forestPartition_add_edgeCount
#check @bijective_toModule_blockInclusion
#check @injective_degPull_blockInclusion
#check @isInternal_partitionSummand
#check @free_cohomology_blockConfiguration
#check @finite_cohomology_blockConfiguration
#check @free_cohomology_injTuple
#check @finite_cohomology_injTuple
#check @subsingleton_cohomology_blockConfiguration
#check @nontrivial_cohomology_injTuple_iff
#check @map_permuteRep_partitionSummand
#check @exists_card_quotient_eq_pow
#check @forall_smul_setoid_eq_iff_exists_subgroup
#check @card_quotient_orbitRel_eq_index
#check @exists_smul_blocks_ne
#check @exists_isInternal_permuted_summands
#check @isProperlyInduced_permuteRep

/--
info: 'TopComb.ConfigurationCohomology.exists_ringPull_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCohomology.exists_ringPull_eq

/--
info: 'TopComb.ConfigurationCohomology.exists_eq_add_sum_sectionClass_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCohomology.exists_eq_add_sum_sectionClass_mul

/--
info: 'TopComb.ConfigurationCohomology.eq_zero_of_add_sum_sectionClass_mul_eq_zero'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCohomology.eq_zero_of_add_sum_sectionClass_mul_eq_zero

/--
info: 'TopComb.ConfigurationCohomology.blockConfigurationHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCohomology.blockConfigurationHomeomorph

/--
info: 'TopComb.ConfigurationCohomology.exists_basis_forestClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCohomology.exists_basis_forestClass

/--
info: 'TopComb.ConfigurationCohomology.card_quotient_forestPartition_add_edgeCount'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCohomology.card_quotient_forestPartition_add_edgeCount

/--
info: 'TopComb.ConfigurationCohomology.bijective_toModule_blockInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCohomology.bijective_toModule_blockInclusion

/--
info: 'TopComb.ConfigurationCohomology.injective_degPull_blockInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCohomology.injective_degPull_blockInclusion

/--
info: 'TopComb.ConfigurationCohomology.isInternal_partitionSummand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCohomology.isInternal_partitionSummand

/--
info: 'TopComb.ConfigurationCohomology.free_cohomology_blockConfiguration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCohomology.free_cohomology_blockConfiguration

/--
info: 'TopComb.ConfigurationCohomology.finite_cohomology_blockConfiguration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCohomology.finite_cohomology_blockConfiguration

/--
info: 'TopComb.ConfigurationCohomology.free_cohomology_injTuple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCohomology.free_cohomology_injTuple

/--
info: 'TopComb.ConfigurationCohomology.finite_cohomology_injTuple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCohomology.finite_cohomology_injTuple

/--
info: 'TopComb.ConfigurationCohomology.subsingleton_cohomology_blockConfiguration'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCohomology.subsingleton_cohomology_blockConfiguration

/--
info: 'TopComb.ConfigurationCohomology.nontrivial_cohomology_injTuple_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCohomology.nontrivial_cohomology_injTuple_iff

/--
info: 'TopComb.ConfigurationCohomology.map_permuteRep_partitionSummand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCohomology.map_permuteRep_partitionSummand

/--
info: 'TopComb.ConfigurationCohomology.exists_card_quotient_eq_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCohomology.exists_card_quotient_eq_pow

/--
info: 'TopComb.ConfigurationCohomology.forall_smul_setoid_eq_iff_exists_subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCohomology.forall_smul_setoid_eq_iff_exists_subgroup

/--
info: 'TopComb.ConfigurationCohomology.card_quotient_orbitRel_eq_index' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCohomology.card_quotient_orbitRel_eq_index

/--
info: 'TopComb.ConfigurationCohomology.exists_smul_blocks_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCohomology.exists_smul_blocks_ne

/--
info: 'TopComb.ConfigurationCohomology.exists_isInternal_permuted_summands' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCohomology.exists_isInternal_permuted_summands

/--
info: 'TopComb.ConfigurationCohomology.isProperlyInduced_permuteRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCohomology.isProperlyInduced_permuteRep
