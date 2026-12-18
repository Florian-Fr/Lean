module

import TopComb.Cech.NewmanIntegral

/-! # Axiom audit of the library: Newman's theorem

Prints the statements of Lemma III.9.1 and Theorems III.9.2 and III.9.3 of Bredon's
*Introduction to Compact Transformation Groups*, with the lemmas of their proofs, and checks that
each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on
no `sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/CechNewman.lean`. -/

#check TopComb.Cech.GCovering.comapVertex
/-- info: 'TopComb.Cech.GCovering.comapVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.comapVertex

#check TopComb.Cech.GCovering.comapVertex_val
/-- info: 'TopComb.Cech.GCovering.comapVertex_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.comapVertex_val

#check TopComb.Cech.GCovering.mem_iInter_image_comapVertex
/-- info: 'TopComb.Cech.GCovering.mem_iInter_image_comapVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_iInter_image_comapVertex

#check TopComb.Cech.GCovering.comapVertexMap
/-- info: 'TopComb.Cech.GCovering.comapVertexMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.comapVertexMap

#check TopComb.Cech.GCovering.coe_comapVertexMap
/-- info: 'TopComb.Cech.GCovering.coe_comapVertexMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.coe_comapVertexMap

#check TopComb.Cech.GCovering.comapVertexMap_mapsTo
/-- info: 'TopComb.Cech.GCovering.comapVertexMap_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.comapVertexMap_mapsTo

#check TopComb.Cech.GCovering.isProjection_comapVertex_comp
/-- info: 'TopComb.Cech.GCovering.isProjection_comapVertex_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isProjection_comapVertex_comp

#check TopComb.Cech.GCovering.cohomologyMap_comapVertexMap_comp
/-- info: 'TopComb.Cech.GCovering.cohomologyMap_comapVertexMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.cohomologyMap_comapVertexMap_comp

#check TopComb.Cech.GCovering.surjective_cohomologyMap_comapProjection
/-- info: 'TopComb.Cech.GCovering.surjective_cohomologyMap_comapProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.surjective_cohomologyMap_comapProjection

#check TopComb.Cech.surjective_cohomologyMap_of_refines
/-- info: 'TopComb.Cech.surjective_cohomologyMap_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_cohomologyMap_of_refines

#check TopComb.Cech.fixedPointsCohomologyMap_comp_fixedChainComplexMap
/-- info: 'TopComb.Cech.fixedPointsCohomologyMap_comp_fixedChainComplexMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPointsCohomologyMap_comp_fixedChainComplexMap

#check TopComb.Cech.smithCohomologyFixedInclusion_snd
/-- info: 'TopComb.Cech.smithCohomologyFixedInclusion_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyFixedInclusion_snd

#check TopComb.Cech.preimage_image_orbit_eq
/-- info: 'TopComb.Cech.preimage_image_orbit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_image_orbit_eq

#check TopComb.Cech.mem_saturated_of_orbitRel
/-- info: 'TopComb.Cech.mem_saturated_of_orbitRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_saturated_of_orbitRel

#check TopComb.Cech.isOpen_setOf_forall_smul_mem
/-- info: 'TopComb.Cech.isOpen_setOf_forall_smul_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOpen_setOf_forall_smul_mem

#check TopComb.Cech.isOpen_image_setOf_forall_smul_mem
/-- info: 'TopComb.Cech.isOpen_image_setOf_forall_smul_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOpen_image_setOf_forall_smul_mem

#check TopComb.Cech.saturatedCovering
/-- info: 'TopComb.Cech.saturatedCovering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.saturatedCovering

#check TopComb.Cech.refines_comap_saturatedCovering
/-- info: 'TopComb.Cech.refines_comap_saturatedCovering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.refines_comap_saturatedCovering

#check TopComb.Cech.false_of_forall_orbit_subset
/-- info: 'TopComb.Cech.false_of_forall_orbit_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.false_of_forall_orbit_subset

#check TopComb.Cech.surjective_coefficientMap_reductionCoeff
/-- info: 'TopComb.Cech.surjective_coefficientMap_reductionCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_coefficientMap_reductionCoeff

#check TopComb.Cech.subsingleton_modCohomology
/-- info: 'TopComb.Cech.subsingleton_modCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_modCohomology

#check TopComb.Cech.nonempty_linearEquiv_modCohomology
/-- info: 'TopComb.Cech.nonempty_linearEquiv_modCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_linearEquiv_modCohomology

#check TopComb.Cech.cohomologyMap_modCohomology_eq_zero
/-- info: 'TopComb.Cech.cohomologyMap_modCohomology_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_modCohomology_eq_zero

#check TopComb.Cech.surjective_toCohomology_modCohomology
/-- info: 'TopComb.Cech.surjective_toCohomology_modCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_toCohomology_modCohomology

#check TopComb.Cech.false_of_forall_orbit_subset_of_prime_orderOf
/-- info: 'TopComb.Cech.false_of_forall_orbit_subset_of_prime_orderOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.false_of_forall_orbit_subset_of_prime_orderOf

#check TopComb.Cech.false_of_forall_orbit_subset_int
/-- info: 'TopComb.Cech.false_of_forall_orbit_subset_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.false_of_forall_orbit_subset_int

#check TopComb.exists_prime_orderOf_of_isMulCommutative
/-- info: 'TopComb.exists_prime_orderOf_of_isMulCommutative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_prime_orderOf_of_isMulCommutative

#check TopComb.exists_prime_orderOf_of_isFiniteDimRealLieGroup
/-- info: 'TopComb.exists_prime_orderOf_of_isFiniteDimRealLieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_prime_orderOf_of_isFiniteDimRealLieGroup
