module

import TopComb.TransformationGroups.ExercisesIAcyclicPeriodic
import TopComb.TransformationGroups.ExercisesIIICechCocycles
import TopComb.TransformationGroups.ExercisesIIIDegreeShift
import TopComb.TransformationGroups.ExercisesIIIDimensionShifting
import TopComb.TransformationGroups.ExercisesIIIGermChains
import TopComb.TransformationGroups.ExercisesIIIGermComplex
import TopComb.TransformationGroups.ExercisesIIIPeriodicity
import TopComb.TransformationGroups.ExercisesIIIPointedCoverings
import TopComb.TransformationGroups.ExercisesIInverseLimits
import TopComb.TransformationGroups.ExercisesIPeriodicMaps
import TopComb.TransformationGroups.ExercisesIVCodimensionOneSlice
import TopComb.TransformationGroups.ExercisesIVConnectedFixedSets
import TopComb.TransformationGroups.ExercisesIVDimensionBound
import TopComb.TransformationGroups.ExercisesIVEvenSpheres
import TopComb.TransformationGroups.ExercisesIVEvenSpheresFixed
import TopComb.TransformationGroups.ExercisesIVRotationFixedSets
import TopComb.TransformationGroups.ExercisesIVRotationFourSphere
import TopComb.TransformationGroups.ExercisesIVRotationOrbitTypes
import TopComb.TransformationGroups.ExercisesIVRotationProjectivePlanes
import TopComb.TransformationGroups.ExercisesIVRotationQuotients
import TopComb.TransformationGroups.ExercisesIVRotationSubgroups
import TopComb.TransformationGroups.ExercisesIVTorusFixedPoints

/-! # Axiom audit of the library: further exercises on transformation groups

Prints the statements behind exercises of Bredon's *Introduction to Compact Transformation Groups*
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ExercisesFour.lean`.
-/

#check TopComb.fixedPoints_ne_singleton_of_isTorus
/-- info: 'TopComb.fixedPoints_ne_singleton_of_isTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_ne_singleton_of_isTorus

#check TopComb.eq_top_of_forall_smul_mk_eq
/-- info: 'TopComb.eq_top_of_forall_smul_mk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_top_of_forall_smul_mk_eq

#check TopComb.exists_isMaximalTorus_le
/-- info: 'TopComb.exists_isMaximalTorus_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isMaximalTorus_le

#check TopComb.forall_smul_eq_of_not_isPrincipalOrbit
/-- info: 'TopComb.forall_smul_eq_of_not_isPrincipalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_smul_eq_of_not_isPrincipalOrbit

#check TopComb.exists_eq_add_connectedComponent_fixedPoints
/-- info: 'TopComb.exists_eq_add_connectedComponent_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_add_connectedComponent_fixedPoints

#check TopComb.preconnectedSpace_or_finite_fixedPoints
/-- info: 'TopComb.preconnectedSpace_or_finite_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.preconnectedSpace_or_finite_fixedPoints

#check TopComb.isConnected_orbit_inter_fixedPoints_of_isIntCohomologySphere
/-- info: 'TopComb.isConnected_orbit_inter_fixedPoints_of_isIntCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnected_orbit_inter_fixedPoints_of_isIntCohomologySphere

#check TopComb.isConnected_orbit_inter_fixedPoints_of_isAcyclic
/-- info: 'TopComb.isConnected_orbit_inter_fixedPoints_of_isAcyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnected_orbit_inter_fixedPoints_of_isAcyclic

#check TopComb.isConnected_orbit_inter_fixedPoints_sphere
/-- info: 'TopComb.isConnected_orbit_inter_fixedPoints_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnected_orbit_inter_fixedPoints_sphere

#check TopComb.isConnected_orbit_inter_fixedPoints_euclideanSpace
/-- info: 'TopComb.isConnected_orbit_inter_fixedPoints_euclideanSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnected_orbit_inter_fixedPoints_euclideanSpace

#check TopComb.preconnectedSpace_or_finite_fixedPoints_of_isModCohomologySphere
/-- info: 'TopComb.preconnectedSpace_or_finite_fixedPoints_of_isModCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.preconnectedSpace_or_finite_fixedPoints_of_isModCohomologySphere

#check TopComb.RotationGroup.isTorus_axisRotations
/-- info: 'TopComb.RotationGroup.isTorus_axisRotations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.isTorus_axisRotations

#check TopComb.RotationGroup.eq_axisRotations_or_eq_axisSymmetries_or_eq_top
/-- info: 'TopComb.RotationGroup.eq_axisRotations_or_eq_axisSymmetries_or_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.eq_axisRotations_or_eq_axisSymmetries_or_eq_top

#check TopComb.RotationGroup.exists_conj_le_of_infinite
/-- info: 'TopComb.RotationGroup.exists_conj_le_of_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.exists_conj_le_of_infinite

#check TopComb.RotationGroup.nonempty_quotient_axisRotations_homeomorph
/-- info: 'TopComb.RotationGroup.nonempty_quotient_axisRotations_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.nonempty_quotient_axisRotations_homeomorph

#check TopComb.RotationGroup.nonempty_quotient_axisSymmetries_homeomorph
/-- info: 'TopComb.RotationGroup.nonempty_quotient_axisSymmetries_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.nonempty_quotient_axisSymmetries_homeomorph

#check TopComb.RotationGroup.finite_of_coveringDim_quotient_eq_three
/-- info: 'TopComb.RotationGroup.finite_of_coveringDim_quotient_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.finite_of_coveringDim_quotient_eq_three

#check TopComb.RotationGroup.finite_or_conj_of_isClosed
/-- info: 'TopComb.RotationGroup.finite_or_conj_of_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.finite_or_conj_of_isClosed

#check TopComb.exists_isOrbitPath
/-- info: 'TopComb.exists_isOrbitPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOrbitPath

#check TopComb.exists_orthogonal_transitive_of_mem_closure
/-- info: 'TopComb.exists_orthogonal_transitive_of_mem_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthogonal_transitive_of_mem_closure

#check TopComb.nonempty_quotient_homeomorph_unit_sphere
/-- info: 'TopComb.nonempty_quotient_homeomorph_unit_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_quotient_homeomorph_unit_sphere

#check TopComb.eq_add_one_of_transitive
/-- info: 'TopComb.eq_add_one_of_transitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_add_one_of_transitive

#check TopComb.not_transitive_of_finite
/-- info: 'TopComb.not_transitive_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_transitive_of_finite

#check TopComb.eq_or_eq_or_eq_of_isClosed
/-- info: 'TopComb.eq_or_eq_or_eq_of_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_or_eq_or_eq_of_isClosed

#check TopComb.stabilizer_zero_ne_top
/-- info: 'TopComb.stabilizer_zero_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_zero_ne_top

#check TopComb.exists_mem_notMem_axisRotations
/-- info: 'TopComb.exists_mem_notMem_axisRotations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_notMem_axisRotations

#check TopComb.inv_mul_mem_of_finite
/-- info: 'TopComb.inv_mul_mem_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inv_mul_mem_of_finite

#check TopComb.exists_two_fixedPoints
/-- info: 'TopComb.exists_two_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_two_fixedPoints

#check TopComb.stabilizer_zero_ne_axisRotations
/-- info: 'TopComb.stabilizer_zero_ne_axisRotations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_zero_ne_axisRotations

#check TopComb.exists_stabilizer_eq_axisSymmetries
/-- info: 'TopComb.exists_stabilizer_eq_axisSymmetries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_stabilizer_eq_axisSymmetries

#check TopComb.rotation_pi_mem
/-- info: 'TopComb.rotation_pi_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotation_pi_mem

#check TopComb.mul_self_eq_one_of_mem
/-- info: 'TopComb.mul_self_eq_one_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_self_eq_one_of_mem

#check TopComb.isKleinFour_and_singular_of_isIntCohomologySphere
/-- info: 'TopComb.isKleinFour_and_singular_of_isIntCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isKleinFour_and_singular_of_isIntCohomologySphere

#check TopComb.nonempty_mulEquiv_and_singular_of_homeomorph_sphere
/-- info: 'TopComb.nonempty_mulEquiv_and_singular_of_homeomorph_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_mulEquiv_and_singular_of_homeomorph_sphere

#check TopComb.coveringDim_eq_finrank_of_lieGroup
/-- info: 'TopComb.coveringDim_eq_finrank_of_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_eq_finrank_of_lieGroup

#check TopComb.coveringDim_le_of_faithfulSMul_quotient
/-- info: 'TopComb.coveringDim_le_of_faithfulSMul_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_le_of_faithfulSMul_quotient

#check TopComb.coveringDim_connectedComponentOfOne_quotient_eq
/-- info: 'TopComb.coveringDim_connectedComponentOfOne_quotient_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_connectedComponentOfOne_quotient_eq

#check TopComb.coveringDim_le_of_isPrincipalIsotropy
/-- info: 'TopComb.coveringDim_le_of_isPrincipalIsotropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_le_of_isPrincipalIsotropy

#check TopComb.lieRank_le_and_coveringDim_le_euclideanSpace
/-- info: 'TopComb.lieRank_le_and_coveringDim_le_euclideanSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lieRank_le_and_coveringDim_le_euclideanSpace

#check TopComb.lieRank_le_and_coveringDim_le_sphere
/-- info: 'TopComb.lieRank_le_and_coveringDim_le_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lieRank_le_and_coveringDim_le_sphere

#check TopComb.GroupCohomology.isZero_groupCohomology_succ_of_sum
/-- info: 'TopComb.GroupCohomology.isZero_groupCohomology_succ_of_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomology.isZero_groupCohomology_succ_of_sum

#check TopComb.GroupCohomology.nonempty_groupCohomology_linearEquiv_of_complex
/-- info: 'TopComb.GroupCohomology.nonempty_groupCohomology_linearEquiv_of_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomology.nonempty_groupCohomology_linearEquiv_of_complex

#check TopComb.Cech.nerveCohomologyMap_eq
/-- info: 'TopComb.Cech.nerveCohomologyMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveCohomologyMap_eq

#check TopComb.Cech.exists_isLimitClass
/-- info: 'TopComb.Cech.exists_isLimitClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isLimitClass

#check TopComb.Cech.exists_isLimitClass_eq
/-- info: 'TopComb.Cech.exists_isLimitClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isLimitClass_eq

#check TopComb.Cech.IsLimitClass.restrict
/-- info: 'TopComb.Cech.IsLimitClass.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLimitClass.restrict

#check TopComb.Cech.IsLimitClass.eq_zero_iff
/-- info: 'TopComb.Cech.IsLimitClass.eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLimitClass.eq_zero_iff

#check TopComb.Cech.IsLimitClass.comp
/-- info: 'TopComb.Cech.IsLimitClass.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLimitClass.comp

#check TopComb.Cech.IsEquivariantFamily.isCofinalFamily_orbitFamily
/-- info: 'TopComb.Cech.IsEquivariantFamily.isCofinalFamily_orbitFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.isCofinalFamily_orbitFamily

#check TopComb.Cech.IsEquivariantFamily.isNerveOf_quotient
/-- info: 'TopComb.Cech.IsEquivariantFamily.isNerveOf_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.isNerveOf_quotient

#check TopComb.Cech.exists_isEquivariantFamily
/-- info: 'TopComb.Cech.exists_isEquivariantFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isEquivariantFamily

#check TopComb.Cech.IsEquivariantFamily.sum_chainRep_firstPart
/-- info: 'TopComb.Cech.IsEquivariantFamily.sum_chainRep_firstPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.sum_chainRep_firstPart

#check TopComb.Cech.IsEquivariantFamily.exists_descend
/-- info: 'TopComb.Cech.IsEquivariantFamily.exists_descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.exists_descend

#check TopComb.Cech.IsEquivariantFamily.quotientChainMap_comp_res
/-- info: 'TopComb.Cech.IsEquivariantFamily.quotientChainMap_comp_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.quotientChainMap_comp_res

#check TopComb.Cech.IsEquivariantFamily.IsGermClass.eq_zero_iff
/-- info: 'TopComb.Cech.IsEquivariantFamily.IsGermClass.eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.IsGermClass.eq_zero_iff

#check TopComb.Cech.IsEquivariantFamily.exists_isGermClass
/-- info: 'TopComb.Cech.IsEquivariantFamily.exists_isGermClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.exists_isGermClass

#check TopComb.Cech.IsEquivariantFamily.exists_isGermClass_eq
/-- info: 'TopComb.Cech.IsEquivariantFamily.exists_isGermClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.exists_isGermClass_eq

#check TopComb.Cech.IsEquivariantFamily.isZero_groupCohomology_germRep
/-- info: 'TopComb.Cech.IsEquivariantFamily.isZero_groupCohomology_germRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.isZero_groupCohomology_germRep

#check TopComb.Cech.IsEquivariantFamily.exists_germD_eq_of_mem_invariants
/-- info: 'TopComb.Cech.IsEquivariantFamily.exists_germD_eq_of_mem_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.exists_germD_eq_of_mem_invariants

#check TopComb.Cech.IsEquivariantFamily.exists_constCochain_eq
/-- info: 'TopComb.Cech.IsEquivariantFamily.exists_constCochain_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.exists_constCochain_eq

#check TopComb.Cech.IsEquivariantFamily.IsGermClass.germRep
/-- info: 'TopComb.Cech.IsEquivariantFamily.IsGermClass.germRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.IsGermClass.germRep

#check TopComb.Cech.nonempty_groupCohomology_cohomologyRep_linearEquiv
/-- info: 'TopComb.Cech.nonempty_groupCohomology_cohomologyRep_linearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_groupCohomology_cohomologyRep_linearEquiv

#check TopComb.GroupCohomology.subsingleton_groupCohomology_trivial_of_odd
/-- info: 'TopComb.GroupCohomology.subsingleton_groupCohomology_trivial_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomology.subsingleton_groupCohomology_trivial_of_odd

#check TopComb.GroupCohomology.not_subsingleton_groupCohomology_of_neg
/-- info: 'TopComb.GroupCohomology.not_subsingleton_groupCohomology_of_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomology.not_subsingleton_groupCohomology_of_neg

#check TopComb.Cech.nonempty_groupCohomology_linearEquiv_of_isIntCohomologySphere
/-- info: 'TopComb.Cech.nonempty_groupCohomology_linearEquiv_of_isIntCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_groupCohomology_linearEquiv_of_isIntCohomologySphere

#check TopComb.Cech.cohomologyRep_eq_self_of_free_of_odd
/-- info: 'TopComb.Cech.cohomologyRep_eq_self_of_free_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyRep_eq_self_of_free_of_odd

#check TopComb.Cech.nonempty_groupCohomology_linearEquiv_of_free_of_odd
/-- info: 'TopComb.Cech.nonempty_groupCohomology_linearEquiv_of_free_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_groupCohomology_linearEquiv_of_free_of_odd

#check TopComb.nonempty_inverseLimit
/-- info: 'TopComb.nonempty_inverseLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_inverseLimit

#check TopComb.exists_partialLimit_subset
/-- info: 'TopComb.exists_partialLimit_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_partialLimit_subset

#check TopComb.coveringDimLE_inverseLimit
/-- info: 'TopComb.coveringDimLE_inverseLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDimLE_inverseLimit

#check TopComb.Cech.subsingleton_cohomology_of_forall_homotopy
/-- info: 'TopComb.Cech.subsingleton_cohomology_of_forall_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_of_forall_homotopy

#check TopComb.Cech.isAcyclic_of_subsingleton_cohomology
/-- info: 'TopComb.Cech.isAcyclic_of_subsingleton_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclic_of_subsingleton_cohomology

#check TopComb.Cech.contractibleSpace_sequences
/-- info: 'TopComb.Cech.contractibleSpace_sequences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.contractibleSpace_sequences

#check TopComb.Cech.isAcyclic_inverseLimit_of_convex
/-- info: 'TopComb.Cech.isAcyclic_inverseLimit_of_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclic_inverseLimit_of_convex

#check TopComb.Cech.isAcyclic_inverseLimit_sphere
/-- info: 'TopComb.Cech.isAcyclic_inverseLimit_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclic_inverseLimit_sphere

#check TopComb.degree_pows_two
/-- info: 'TopComb.degree_pows_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degree_pows_two

#check TopComb.degree_const_eq_zero
/-- info: 'TopComb.degree_const_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degree_const_eq_zero

#check TopComb.exists_equivariant_nullhomotopic
/-- info: 'TopComb.exists_equivariant_nullhomotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_nullhomotopic

#check TopComb.inverseLimitHomeomorph_pow_apply
/-- info: 'TopComb.inverseLimitHomeomorph_pow_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inverseLimitHomeomorph_pow_apply

#check TopComb.diagonalSphere_apply_ne
/-- info: 'TopComb.diagonalSphere_apply_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diagonalSphere_apply_ne

#check TopComb.pow_eq_one_of_forall_inverseLimit
/-- info: 'TopComb.pow_eq_one_of_forall_inverseLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pow_eq_one_of_forall_inverseLimit

#check TopComb.exists_coprime_mul_of_not_isPrimePow
/-- info: 'TopComb.exists_coprime_mul_of_not_isPrimePow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coprime_mul_of_not_isPrimePow

#check TopComb.exists_acyclic_periodic_homeomorph
/-- info: 'TopComb.exists_acyclic_periodic_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_acyclic_periodic_homeomorph

#check TopComb.inverseLimitHomeomorph
/-- info: 'TopComb.inverseLimitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inverseLimitHomeomorph

#check TopComb.diagonalSphere
/-- info: 'TopComb.diagonalSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diagonalSphere

#check TopComb.diagonalSphere_iterate_apply
/-- info: 'TopComb.diagonalSphere_iterate_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diagonalSphere_iterate_apply

#check TopComb.exists_apply_ne_zero
/-- info: 'TopComb.exists_apply_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_apply_ne_zero

#check TopComb.Cech.IsClass
/-- info: 'TopComb.Cech.IsClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsClass

#check TopComb.Cech.exists_isClass
/-- info: 'TopComb.Cech.exists_isClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isClass

#check TopComb.Cech.exists_isClass_eq
/-- info: 'TopComb.Cech.exists_isClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isClass_eq

#check TopComb.Cech.IsClass.add
/-- info: 'TopComb.Cech.IsClass.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsClass.add

#check TopComb.Cech.IsClass.sub
/-- info: 'TopComb.Cech.IsClass.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsClass.sub

#check TopComb.Cech.IsClass.eq_zero_iff
/-- info: 'TopComb.Cech.IsClass.eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsClass.eq_zero_iff

#check TopComb.Cech.IsClass.map
/-- info: 'TopComb.Cech.IsClass.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsClass.map

#check TopComb.Cech.IsNerveOf
/-- info: 'TopComb.Cech.IsNerveOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsNerveOf

#check TopComb.Cech.IsNerveOf.union_image_mem
/-- info: 'TopComb.Cech.IsNerveOf.union_image_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsNerveOf.union_image_mem

#check TopComb.Cech.IsNerveOf.simplicialMap
/-- info: 'TopComb.Cech.IsNerveOf.simplicialMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsNerveOf.simplicialMap

#check TopComb.Cech.nerveCohomologyMap
/-- info: 'TopComb.Cech.nerveCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveCohomologyMap

#check TopComb.Cech.nerveCohomologyMap_comp
/-- info: 'TopComb.Cech.nerveCohomologyMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveCohomologyMap_comp

#check TopComb.Cech.nerveCohomologyMap_comp_eq
/-- info: 'TopComb.Cech.nerveCohomologyMap_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveCohomologyMap_comp_eq

#check TopComb.Cech.nerveCohomologyMap_id
/-- info: 'TopComb.Cech.nerveCohomologyMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveCohomologyMap_id

#check TopComb.Cech.IsCofinalFamily
/-- info: 'TopComb.Cech.IsCofinalFamily' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCofinalFamily

#check TopComb.Cech.IsCofinalFamily.sUnion_range
/-- info: 'TopComb.Cech.IsCofinalFamily.sUnion_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCofinalFamily.sUnion_range

#check TopComb.Cech.IsCofinalFamily.covering
/-- info: 'TopComb.Cech.IsCofinalFamily.covering' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCofinalFamily.covering

#check TopComb.Cech.IsCofinalFamily.toVertex
/-- info: 'TopComb.Cech.IsCofinalFamily.toVertex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCofinalFamily.toVertex

#check TopComb.Cech.IsCofinalFamily.ofVertex
/-- info: 'TopComb.Cech.IsCofinalFamily.ofVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCofinalFamily.ofVertex

#check TopComb.Cech.IsCofinalFamily.ofVertex_spec
/-- info: 'TopComb.Cech.IsCofinalFamily.ofVertex_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCofinalFamily.ofVertex_spec

#check TopComb.Cech.isNerveOf_nerve
/-- info: 'TopComb.Cech.isNerveOf_nerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isNerveOf_nerve

#check TopComb.Cech.notMem_nerve_empty
/-- info: 'TopComb.Cech.notMem_nerve_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.notMem_nerve_empty

#check TopComb.Cech.IsCofinalFamily.toLimit
/-- info: 'TopComb.Cech.IsCofinalFamily.toLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCofinalFamily.toLimit

#check TopComb.Cech.IsLimitClass
/-- info: 'TopComb.Cech.IsLimitClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLimitClass

#check TopComb.Cech.IsLimitClass.add
/-- info: 'TopComb.Cech.IsLimitClass.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLimitClass.add

#check TopComb.Cech.IsLimitClass.sub
/-- info: 'TopComb.Cech.IsLimitClass.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLimitClass.sub

#check TopComb.Cech.restrictChain
/-- info: 'TopComb.Cech.restrictChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrictChain

#check TopComb.Cech.IsCofinalFamily.nerveCohomologyMap_toLimit
/-- info: 'TopComb.Cech.IsCofinalFamily.nerveCohomologyMap_toLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCofinalFamily.nerveCohomologyMap_toLimit

#check TopComb.Cech.preservesColimit_cohomologyDiagram
/-- info: 'TopComb.Cech.preservesColimit_cohomologyDiagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preservesColimit_cohomologyDiagram

#check TopComb.Cech.IsCofinalFamily.exists_comp_eq_nerveCohomologyMap
/-- info: 'TopComb.Cech.IsCofinalFamily.exists_comp_eq_nerveCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCofinalFamily.exists_comp_eq_nerveCohomologyMap

#check TopComb.Cech.constLinearMap
/-- info: 'TopComb.Cech.constLinearMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.constLinearMap

#check TopComb.Cech.constLinearMap_single
/-- info: 'TopComb.Cech.constLinearMap_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.constLinearMap_single

#check TopComb.Cech.IsEquivariantFamily.constCochain
/-- info: 'TopComb.Cech.IsEquivariantFamily.constCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.constCochain

#check TopComb.Cech.IsEquivariantFamily.constCochain_single
/-- info: 'TopComb.Cech.IsEquivariantFamily.constCochain_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.constCochain_single

#check TopComb.Cech.IsEquivariantFamily.cochain_ext
/-- info: 'TopComb.Cech.IsEquivariantFamily.cochain_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.cochain_ext

#check TopComb.Cech.IsEquivariantFamily.vertexCell
/-- info: 'TopComb.Cech.IsEquivariantFamily.vertexCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.vertexCell

#check TopComb.Cech.IsEquivariantFamily.exists_vertexCell_eq
/-- info: 'TopComb.Cech.IsEquivariantFamily.exists_vertexCell_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.exists_vertexCell_eq

#check TopComb.Cech.IsEquivariantFamily.comp_boundary_single
/-- info: 'TopComb.Cech.IsEquivariantFamily.comp_boundary_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.comp_boundary_single

#check TopComb.Cech.IsEquivariantFamily.constGerm
/-- info: 'TopComb.Cech.IsEquivariantFamily.constGerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.constGerm

#check TopComb.Cech.IsEquivariantFamily.constGerm_apply
/-- info: 'TopComb.Cech.IsEquivariantFamily.constGerm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.constGerm_apply

#check TopComb.Cech.IsEquivariantFamily.injective_constGerm
/-- info: 'TopComb.Cech.IsEquivariantFamily.injective_constGerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.injective_constGerm

#check TopComb.Cech.IsEquivariantFamily.germD_constGerm
/-- info: 'TopComb.Cech.IsEquivariantFamily.germD_constGerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.germD_constGerm

#check TopComb.Cech.IsEquivariantFamily.exists_constGerm_eq
/-- info: 'TopComb.Cech.IsEquivariantFamily.exists_constGerm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.exists_constGerm_eq

#check TopComb.Cech.IsEquivariantFamily.germRep_constGerm
/-- info: 'TopComb.Cech.IsEquivariantFamily.germRep_constGerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.germRep_constGerm

#check TopComb.Cech.IsEquivariantFamily.germModule
/-- info: 'TopComb.Cech.IsEquivariantFamily.germModule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.germModule

#check TopComb.Cech.IsEquivariantFamily.germHom
/-- info: 'TopComb.Cech.IsEquivariantFamily.germHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.germHom

#check TopComb.Cech.IsEquivariantFamily.constHom
/-- info: 'TopComb.Cech.IsEquivariantFamily.constHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.constHom

#check TopComb.Cech.IsEquivariantFamily.classHom
/-- info: 'TopComb.Cech.IsEquivariantFamily.classHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.classHom

#check TopComb.Cech.IsEquivariantFamily.classHom_spec
/-- info: 'TopComb.Cech.IsEquivariantFamily.classHom_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.classHom_spec

#check TopComb.GroupCohomology.isZero_groupCohomology_one_of_invariants
/-- info: 'TopComb.GroupCohomology.isZero_groupCohomology_one_of_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomology.isZero_groupCohomology_one_of_invariants

#check TopComb.GroupCohomology.comp_eq_zero_of_forall
/-- info: 'TopComb.GroupCohomology.comp_eq_zero_of_forall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomology.comp_eq_zero_of_forall

#check TopComb.GroupCohomology.shortExact_of_forall
/-- info: 'TopComb.GroupCohomology.shortExact_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomology.shortExact_of_forall

#check TopComb.GroupCohomology.cocycles
/-- info: 'TopComb.GroupCohomology.cocycles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomology.cocycles

#check TopComb.GroupCohomology.coboundaries
/-- info: 'TopComb.GroupCohomology.coboundaries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomology.coboundaries

#check TopComb.GroupCohomology.toCoboundaries
/-- info: 'TopComb.GroupCohomology.toCoboundaries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomology.toCoboundaries

#check TopComb.GroupCohomology.cocyclesι
/-- info: 'TopComb.GroupCohomology.cocyclesι' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomology.cocyclesι

#check TopComb.GroupCohomology.coboundariesι
/-- info: 'TopComb.GroupCohomology.coboundariesι' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomology.coboundariesι

#check TopComb.GroupCohomology.shortExact_cocycles
/-- info: 'TopComb.GroupCohomology.shortExact_cocycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomology.shortExact_cocycles

#check TopComb.GroupCohomology.shortExact_coboundaries
/-- info: 'TopComb.GroupCohomology.shortExact_coboundaries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomology.shortExact_coboundaries

#check TopComb.GroupCohomology.nonempty_linearEquiv_of_shortExact
/-- info: 'TopComb.GroupCohomology.nonempty_linearEquiv_of_shortExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomology.nonempty_linearEquiv_of_shortExact

#check TopComb.GroupCohomology.nonempty_linearEquiv_coboundaries
/-- info: 'TopComb.GroupCohomology.nonempty_linearEquiv_coboundaries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomology.nonempty_linearEquiv_coboundaries

#check TopComb.GroupCohomology.isZero_groupCohomology_cocycles
/-- info: 'TopComb.GroupCohomology.isZero_groupCohomology_cocycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomology.isZero_groupCohomology_cocycles

#check TopComb.Cech.notMem_bot
/-- info: 'TopComb.Cech.notMem_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.notMem_bot

#check TopComb.Cech.relChainMap_comp_eq
/-- info: 'TopComb.Cech.relChainMap_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relChainMap_comp_eq

#check TopComb.Cech.IsEquivariantFamily.Chain
/-- info: 'TopComb.Cech.IsEquivariantFamily.Chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.Chain

#check TopComb.Cech.IsEquivariantFamily.cellMap
/-- info: 'TopComb.Cech.IsEquivariantFamily.cellMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.cellMap

#check TopComb.Cech.IsEquivariantFamily.res
/-- info: 'TopComb.Cech.IsEquivariantFamily.res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.res

#check TopComb.Cech.IsEquivariantFamily.res_single
/-- info: 'TopComb.Cech.IsEquivariantFamily.res_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.res_single

#check TopComb.Cech.IsEquivariantFamily.res_comp
/-- info: 'TopComb.Cech.IsEquivariantFamily.res_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.res_comp

#check TopComb.Cech.IsEquivariantFamily.boundary_comp_res
/-- info: 'TopComb.Cech.IsEquivariantFamily.boundary_comp_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.boundary_comp_res

#check TopComb.Cech.IsEquivariantFamily.ret
/-- info: 'TopComb.Cech.IsEquivariantFamily.ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.ret

#check TopComb.Cech.IsEquivariantFamily.ret_comp_res
/-- info: 'TopComb.Cech.IsEquivariantFamily.ret_comp_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.ret_comp_res

#check TopComb.Cech.IsEquivariantFamily.chainRep_single'
/-- info: 'TopComb.Cech.IsEquivariantFamily.chainRep_single'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.chainRep_single'

#check TopComb.Cech.IsEquivariantFamily.chainRep_comp_res
/-- info: 'TopComb.Cech.IsEquivariantFamily.chainRep_comp_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.chainRep_comp_res

#check TopComb.Cech.IsEquivariantFamily.ret_comp_chainRep
/-- info: 'TopComb.Cech.IsEquivariantFamily.ret_comp_chainRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.ret_comp_chainRep

#check TopComb.Cech.IsEquivariantFamily.IsFirst
/-- info: 'TopComb.Cech.IsEquivariantFamily.IsFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.IsFirst

#check TopComb.Cech.IsEquivariantFamily.firstPart
/-- info: 'TopComb.Cech.IsEquivariantFamily.firstPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.firstPart

#check TopComb.Cech.IsEquivariantFamily.firstPart_comp_res
/-- info: 'TopComb.Cech.IsEquivariantFamily.firstPart_comp_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.firstPart_comp_res

#check TopComb.Cech.IsEquivariantFamily.exists_quotientChainMap_single
/-- info: 'TopComb.Cech.IsEquivariantFamily.exists_quotientChainMap_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.exists_quotientChainMap_single

#check TopComb.Cech.IsEquivariantFamily.surjective_quotientChainMap
/-- info: 'TopComb.Cech.IsEquivariantFamily.surjective_quotientChainMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.surjective_quotientChainMap

#check TopComb.Cech.IsEquivariantFamily.notMem_preQuotient_bot
/-- info: 'TopComb.Cech.IsEquivariantFamily.notMem_preQuotient_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.notMem_preQuotient_bot

#check TopComb.Cech.IsEquivariantFamily.Cochain
/-- info: 'TopComb.Cech.IsEquivariantFamily.Cochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.Cochain

#check TopComb.Cech.IsEquivariantFamily.nullCochain
/-- info: 'TopComb.Cech.IsEquivariantFamily.nullCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.nullCochain

#check TopComb.Cech.IsEquivariantFamily.mem_nullCochain
/-- info: 'TopComb.Cech.IsEquivariantFamily.mem_nullCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.mem_nullCochain

#check TopComb.Cech.IsEquivariantFamily.comp_res_eq_zero
/-- info: 'TopComb.Cech.IsEquivariantFamily.comp_res_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.comp_res_eq_zero

#check TopComb.Cech.IsEquivariantFamily.Germ
/-- info: 'TopComb.Cech.IsEquivariantFamily.Germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.Germ

#check TopComb.Cech.IsEquivariantFamily.germ
/-- info: 'TopComb.Cech.IsEquivariantFamily.germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.germ

#check TopComb.Cech.IsEquivariantFamily.germ_eq_iff
/-- info: 'TopComb.Cech.IsEquivariantFamily.germ_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.germ_eq_iff

#check TopComb.Cech.IsEquivariantFamily.precomp
/-- info: 'TopComb.Cech.IsEquivariantFamily.precomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.precomp

#check TopComb.Cech.IsEquivariantFamily.germMap
/-- info: 'TopComb.Cech.IsEquivariantFamily.germMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.germMap

#check TopComb.Cech.IsEquivariantFamily.germMap_germ
/-- info: 'TopComb.Cech.IsEquivariantFamily.germMap_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.germMap_germ

#check TopComb.Cech.IsEquivariantFamily.germD
/-- info: 'TopComb.Cech.IsEquivariantFamily.germD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.germD

#check TopComb.Cech.IsEquivariantFamily.germD_germ
/-- info: 'TopComb.Cech.IsEquivariantFamily.germD_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.germD_germ

#check TopComb.Cech.IsEquivariantFamily.germD_germ_eq_iff
/-- info: 'TopComb.Cech.IsEquivariantFamily.germD_germ_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.germD_germ_eq_iff

#check TopComb.Cech.IsEquivariantFamily.germD_germ_eq_zero_iff
/-- info: 'TopComb.Cech.IsEquivariantFamily.germD_germ_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.germD_germ_eq_zero_iff

#check TopComb.Cech.IsEquivariantFamily.germD_germD
/-- info: 'TopComb.Cech.IsEquivariantFamily.germD_germD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.germD_germD

#check TopComb.Cech.IsEquivariantFamily.comp_ret_comp_res
/-- info: 'TopComb.Cech.IsEquivariantFamily.comp_ret_comp_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.comp_ret_comp_res

#check TopComb.Cech.IsEquivariantFamily.IsGermClass
/-- info: 'TopComb.Cech.IsEquivariantFamily.IsGermClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.IsGermClass

#check TopComb.Cech.IsEquivariantFamily.IsGermClass.exists_ge
/-- info: 'TopComb.Cech.IsEquivariantFamily.IsGermClass.exists_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.IsGermClass.exists_ge

#check TopComb.Cech.IsEquivariantFamily.IsGermClass.add
/-- info: 'TopComb.Cech.IsEquivariantFamily.IsGermClass.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.IsGermClass.add

#check TopComb.Cech.IsEquivariantFamily.IsGermClass.sub
/-- info: 'TopComb.Cech.IsEquivariantFamily.IsGermClass.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.IsGermClass.sub

#check TopComb.Cech.IsEquivariantFamily.IsGermClass.unique
/-- info: 'TopComb.Cech.IsEquivariantFamily.IsGermClass.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.IsGermClass.unique

#check TopComb.Cech.IsEquivariantFamily.exists_germD_eq
/-- info: 'TopComb.Cech.IsEquivariantFamily.exists_germD_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.exists_germD_eq

#check TopComb.Cech.IsEquivariantFamily.germRep
/-- info: 'TopComb.Cech.IsEquivariantFamily.germRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.germRep

#check TopComb.Cech.IsEquivariantFamily.germRep_germ
/-- info: 'TopComb.Cech.IsEquivariantFamily.germRep_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.germRep_germ

#check TopComb.Cech.IsEquivariantFamily.germD_germRep
/-- info: 'TopComb.Cech.IsEquivariantFamily.germD_germRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.germD_germRep

#check TopComb.Cech.IsEquivariantFamily.sum_germRep_germMap_firstPart
/-- info: 'TopComb.Cech.IsEquivariantFamily.sum_germRep_germMap_firstPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.sum_germRep_germMap_firstPart

#check TopComb.GroupCohomology.apply_eq_mul_of_linearEquiv
/-- info: 'TopComb.GroupCohomology.apply_eq_mul_of_linearEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomology.apply_eq_mul_of_linearEquiv

#check TopComb.GroupCohomology.nonempty_linearEquiv_of_equiv
/-- info: 'TopComb.GroupCohomology.nonempty_linearEquiv_of_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupCohomology.nonempty_linearEquiv_of_equiv

#check TopComb.Cech.IsCofinalFamily.nerve
/-- info: 'TopComb.Cech.IsCofinalFamily.nerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCofinalFamily.nerve

#check TopComb.Cech.IsCofinalFamily.isNerveOf_nerve
/-- info: 'TopComb.Cech.IsCofinalFamily.isNerveOf_nerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCofinalFamily.isNerveOf_nerve

#check TopComb.Cech.IsEquivariantFamily
/-- info: 'TopComb.Cech.IsEquivariantFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily

#check TopComb.Cech.IsEquivariantFamily.isRegularAction
/-- info: 'TopComb.Cech.IsEquivariantFamily.isRegularAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.isRegularAction

#check TopComb.Cech.orbitFamily
/-- info: 'TopComb.Cech.orbitFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitFamily

#check TopComb.Cech.IsEquivariantFamily.orbitFamily_mk
/-- info: 'TopComb.Cech.IsEquivariantFamily.orbitFamily_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsEquivariantFamily.orbitFamily_mk

#check TopComb.Cech.PointedCovering
/-- info: 'TopComb.Cech.PointedCovering' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.PointedCovering

#check TopComb.Cech.exists_isOpen_smul_disjoint
/-- info: 'TopComb.Cech.exists_isOpen_smul_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isOpen_smul_disjoint

#check TopComb.inverseLimit
/-- info: 'TopComb.inverseLimit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inverseLimit

#check TopComb.partialLimit
/-- info: 'TopComb.partialLimit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partialLimit

#check TopComb.shiftFrom
/-- info: 'TopComb.shiftFrom' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shiftFrom

#check TopComb.iInter_partialLimit
/-- info: 'TopComb.iInter_partialLimit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iInter_partialLimit

#check TopComb.antitone_partialLimit
/-- info: 'TopComb.antitone_partialLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.antitone_partialLimit

#check TopComb.shiftFrom_mem
/-- info: 'TopComb.shiftFrom_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shiftFrom_mem

#check TopComb.iterate_apply_of_mem
/-- info: 'TopComb.iterate_apply_of_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iterate_apply_of_mem

#check TopComb.shiftFrom_of_mem
/-- info: 'TopComb.shiftFrom_of_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shiftFrom_of_mem

#check TopComb.continuous_shiftFrom
/-- info: 'TopComb.continuous_shiftFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_shiftFrom

#check TopComb.isClosed_partialLimit
/-- info: 'TopComb.isClosed_partialLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_partialLimit

#check TopComb.isClosed_inverseLimit
/-- info: 'TopComb.isClosed_inverseLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_inverseLimit

#check TopComb.diagonalIsometry
/-- info: 'TopComb.diagonalIsometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diagonalIsometry

#check TopComb.diagonalIsometry_apply
/-- info: 'TopComb.diagonalIsometry_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diagonalIsometry_apply

#check TopComb.sphereIsometry
/-- info: 'TopComb.sphereIsometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereIsometry

#check TopComb.prodIsometry
/-- info: 'TopComb.prodIsometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodIsometry

#check TopComb.IsOrbitPath
/-- info: 'TopComb.IsOrbitPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitPath

#check TopComb.IsOrbitPath.symm
/-- info: 'TopComb.IsOrbitPath.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitPath.symm

#check TopComb.IsOrbitPath.smul
/-- info: 'TopComb.IsOrbitPath.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitPath.smul

#check TopComb.IsOrbitPath.mem_closure
/-- info: 'TopComb.IsOrbitPath.mem_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitPath.mem_closure

#check TopComb.preconnectedSpace_normalizer_quotient
/-- info: 'TopComb.preconnectedSpace_normalizer_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.preconnectedSpace_normalizer_quotient

#check TopComb.isConnected_orbit_inter_fixedPoints
/-- info: 'TopComb.isConnected_orbit_inter_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnected_orbit_inter_fixedPoints

#check TopComb.mem_principalFixedComponents_of_isPreconnected
/-- info: 'TopComb.mem_principalFixedComponents_of_isPreconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_principalFixedComponents_of_isPreconnected

#check TopComb.isConnected_fixedPoints_of_orbit_eq_univ
/-- info: 'TopComb.isConnected_fixedPoints_of_orbit_eq_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnected_fixedPoints_of_orbit_eq_univ

#check TopComb.isEmpty_or_isModCohomologySphere_fixedPoints
/-- info: 'TopComb.isEmpty_or_isModCohomologySphere_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmpty_or_isModCohomologySphere_fixedPoints

#check TopComb.zero_le_coveringDim
/-- info: 'TopComb.zero_le_coveringDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zero_le_coveringDim

#check TopComb.coveringDim_connectedComponentOfOne
/-- info: 'TopComb.coveringDim_connectedComponentOfOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_connectedComponentOfOne

#check TopComb.lieRank_le_and_coveringDim_le
/-- info: 'TopComb.lieRank_le_and_coveringDim_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lieRank_le_and_coveringDim_le

#check TopComb.surjective_quotientMapOfLE
/-- info: 'TopComb.surjective_quotientMapOfLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_quotientMapOfLE

#check TopComb.isOpenQuotientMap_quotientMapOfLE
/-- info: 'TopComb.isOpenQuotientMap_quotientMapOfLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenQuotientMap_quotientMapOfLE

#check TopComb.isOpenEmbedding_subgroup_quotient
/-- info: 'TopComb.isOpenEmbedding_subgroup_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_subgroup_quotient

#check TopComb.nonempty_orbit_homeomorph
/-- info: 'TopComb.nonempty_orbit_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_orbit_homeomorph

#check TopComb.smul_mk_eq_of_finiteIndex
/-- info: 'TopComb.smul_mk_eq_of_finiteIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mk_eq_of_finiteIndex

#check TopComb.exists_mem_connectedComponentOfOne_smul_mk_eq
/-- info: 'TopComb.exists_mem_connectedComponentOfOne_smul_mk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_connectedComponentOfOne_smul_mk_eq

#check TopComb.isLocallyEuclideanAt_fixedPoints
/-- info: 'TopComb.isLocallyEuclideanAt_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclideanAt_fixedPoints

#check TopComb.finrank_eq_of_homeomorph_sphere
/-- info: 'TopComb.finrank_eq_of_homeomorph_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_eq_of_homeomorph_sphere

#check TopComb.exists_eq_add_isLocallyEuclideanAt_fixedPoints
/-- info: 'TopComb.exists_eq_add_isLocallyEuclideanAt_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_add_isLocallyEuclideanAt_fixedPoints

#check TopComb.exists_conj_mem_axisRotations
/-- info: 'TopComb.exists_conj_mem_axisRotations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_conj_mem_axisRotations

#check TopComb.smul_smul_eq_iff_conj_mem
/-- info: 'TopComb.smul_smul_eq_iff_conj_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_smul_eq_iff_conj_mem

#check TopComb.eq_rotation_pi
/-- info: 'TopComb.eq_rotation_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_rotation_pi

#check TopComb.rotation_pi_mul_self
/-- info: 'TopComb.rotation_pi_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotation_pi_mul_self

#check TopComb.rotation_pi_ne_one
/-- info: 'TopComb.rotation_pi_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotation_pi_ne_one

#check TopComb.inv_mul_rotation_pi_mul
/-- info: 'TopComb.inv_mul_rotation_pi_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inv_mul_rotation_pi_mul

#check TopComb.exists_conj_eq_of_notMem
/-- info: 'TopComb.exists_conj_eq_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_conj_eq_of_notMem

#check TopComb.mul_self_eq_one_of_notMem
/-- info: 'TopComb.mul_self_eq_one_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_self_eq_one_of_notMem

#check TopComb.exists_inv_mul_rotation_pi_mul_eq
/-- info: 'TopComb.exists_inv_mul_rotation_pi_mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_inv_mul_rotation_pi_mul_eq

#check TopComb.mem_axisSymmetries_of_inv_mul_rotation_pi_mul
/-- info: 'TopComb.mem_axisSymmetries_of_inv_mul_rotation_pi_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_axisSymmetries_of_inv_mul_rotation_pi_mul

#check TopComb.finite_or_exists_stabilizer_zero_eq
/-- info: 'TopComb.finite_or_exists_stabilizer_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_or_exists_stabilizer_zero_eq

#check TopComb.le_stabilizer_or_exists_of_rotation_pi_smul_eq
/-- info: 'TopComb.le_stabilizer_or_exists_of_rotation_pi_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_stabilizer_or_exists_of_rotation_pi_smul_eq

#check TopComb.exists_transitive_stabilizer_zero
/-- info: 'TopComb.exists_transitive_stabilizer_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_transitive_stabilizer_zero

#check TopComb.mem_axisSymmetries_of_le_stabilizer
/-- info: 'TopComb.mem_axisSymmetries_of_le_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_axisSymmetries_of_le_stabilizer

#check TopComb.eq_of_stabilizer_eq_axisSymmetries
/-- info: 'TopComb.eq_of_stabilizer_eq_axisSymmetries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_stabilizer_eq_axisSymmetries

#check TopComb.eq_or_eq_of_stabilizer_eq_axisRotations
/-- info: 'TopComb.eq_or_eq_of_stabilizer_eq_axisRotations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_or_eq_of_stabilizer_eq_axisRotations

#check TopComb.not_axisRotations_le_of_finite
/-- info: 'TopComb.not_axisRotations_le_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_axisRotations_le_of_finite

#check TopComb.finite_orbit_inter_fixedPoints
/-- info: 'TopComb.finite_orbit_inter_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_orbit_inter_fixedPoints

#check TopComb.mem_orbit_or_mem_orbit_of_axisRotations_le
/-- info: 'TopComb.mem_orbit_or_mem_orbit_of_axisRotations_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_orbit_or_mem_orbit_of_axisRotations_le

#check TopComb.isKleinFour_of_le_axisSymmetries
/-- info: 'TopComb.isKleinFour_of_le_axisSymmetries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isKleinFour_of_le_axisSymmetries

#check TopComb.RotationGroup.poleMap
/-- info: 'TopComb.RotationGroup.poleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.poleMap

#check TopComb.RotationGroup.poleMap_eq_iff
/-- info: 'TopComb.RotationGroup.poleMap_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.poleMap_eq_iff

#check TopComb.RotationGroup.poleMap_eq_neg_iff
/-- info: 'TopComb.RotationGroup.poleMap_eq_neg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.poleMap_eq_neg_iff

#check TopComb.RotationGroup.continuous_poleMap
/-- info: 'TopComb.RotationGroup.continuous_poleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.continuous_poleMap

#check TopComb.RotationGroup.surjective_poleMap
/-- info: 'TopComb.RotationGroup.surjective_poleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.surjective_poleMap

#check TopComb.RotationGroup.inv_mul_mem_axisRotations_iff
/-- info: 'TopComb.RotationGroup.inv_mul_mem_axisRotations_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.inv_mul_mem_axisRotations_iff

#check TopComb.RotationGroup.inv_mul_mem_axisSymmetries_iff
/-- info: 'TopComb.RotationGroup.inv_mul_mem_axisSymmetries_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.inv_mul_mem_axisSymmetries_iff

#check TopComb.RotationGroup.coveringDim_quotient_axisRotations
/-- info: 'TopComb.RotationGroup.coveringDim_quotient_axisRotations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.coveringDim_quotient_axisRotations

#check TopComb.RotationGroup.finite_axisSymmetries_quotient
/-- info: 'TopComb.RotationGroup.finite_axisSymmetries_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.finite_axisSymmetries_quotient

#check TopComb.RotationGroup.coveringDim_quotient_axisSymmetries
/-- info: 'TopComb.RotationGroup.coveringDim_quotient_axisSymmetries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.coveringDim_quotient_axisSymmetries

#check TopComb.RotationGroup.coveringDim_SO3_quotient_bot
/-- info: 'TopComb.RotationGroup.coveringDim_SO3_quotient_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.coveringDim_SO3_quotient_bot

#check TopComb.RotationGroup.continuous_mulVec
/-- info: 'TopComb.RotationGroup.continuous_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.continuous_mulVec

#check TopComb.RotationGroup.axisRotations_le_of_infinite
/-- info: 'TopComb.RotationGroup.axisRotations_le_of_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.axisRotations_le_of_infinite

#check TopComb.RotationGroup.cos_eq_cos_mul_cos_add_sin_mul_sin
/-- info: 'TopComb.RotationGroup.cos_eq_cos_mul_cos_add_sin_mul_sin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.cos_eq_cos_mul_cos_add_sin_mul_sin

#check TopComb.RotationGroup.exists_height
/-- info: 'TopComb.RotationGroup.exists_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.exists_height

#check TopComb.exists_prime_subgroup_fixedPoints_eq
/-- info: 'TopComb.exists_prime_subgroup_fixedPoints_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_prime_subgroup_fixedPoints_eq

#check TopComb.natCard_le_two_of_isModCohomologySphere
/-- info: 'TopComb.natCard_le_two_of_isModCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natCard_le_two_of_isModCohomologySphere

#check TopComb.nonempty_fixedPoints_and_natCard_le_two
/-- info: 'TopComb.nonempty_fixedPoints_and_natCard_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_fixedPoints_and_natCard_le_two

#check TopComb.exists_mk_eq_of_forall_smul_eq
/-- info: 'TopComb.exists_mk_eq_of_forall_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mk_eq_of_forall_smul_eq

#check TopComb.finite_fixedPoints_quotient
/-- info: 'TopComb.finite_fixedPoints_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_fixedPoints_quotient
