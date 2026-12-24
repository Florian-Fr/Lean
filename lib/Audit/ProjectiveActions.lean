module

import TopComb.TransformationGroups.ProjectiveActions.CoordinateSubspaces
import TopComb.TransformationGroups.ProjectiveActions.ComplexLinear
import TopComb.TransformationGroups.ProjectiveActions.QuaternionicLinear
import TopComb.TransformationGroups.ProjectiveActions.ProjectiveRings
import TopComb.TransformationGroups.ProjectiveActions.SphereComplement
import TopComb.TransformationGroups.ProjectiveActions.OrbitComplement

/-! # Axiom audit of the library: linear actions on projective spaces

Prints the statements on the linear actions on real, complex and quaternionic projective spaces, on
the cohomology rings of these spaces and on the circle action on the 4-sphere without a free orbit
(Bredon, *Introduction to Compact Transformation Groups*, Section VII.4, pp. 388 and 391) and checks
that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular
on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ProjectiveActions.lean`. -/

#check TopComb.coordMap
/-- info: 'TopComb.coordMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coordMap

#check TopComb.exists_pieces_map
/-- info: 'TopComb.exists_pieces_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pieces_map

#check TopComb.exists_placeExtend_eq
/-- info: 'TopComb.exists_placeExtend_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_placeExtend_eq

#check TopComb.exists_sigma_map
/-- info: 'TopComb.exists_sigma_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sigma_map

#check TopComb.placeExtend
/-- info: 'TopComb.placeExtend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.placeExtend

#check TopComb.conjugationMap
/-- info: 'TopComb.conjugationMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjugationMap

#check TopComb.linearComplexAction
/-- info: 'TopComb.linearComplexAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearComplexAction

#check TopComb.nonempty_fixedPoints_circle_linearComplexAction
/-- info: 'TopComb.nonempty_fixedPoints_circle_linearComplexAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_fixedPoints_circle_linearComplexAction

#check TopComb.nonempty_fixedPoints_linearComplexAction
/-- info: 'TopComb.nonempty_fixedPoints_linearComplexAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_fixedPoints_linearComplexAction

#check TopComb.nonempty_fixed_conjugationMap
/-- info: 'TopComb.nonempty_fixed_conjugationMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_fixed_conjugationMap

#check TopComb.nonempty_fixed_realSignMap
/-- info: 'TopComb.nonempty_fixed_realSignMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_fixed_realSignMap

#check TopComb.realSignMap
/-- info: 'TopComb.realSignMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realSignMap

#check TopComb.mk_mem_fixedPoints_linearComplexAction
/-- info: 'TopComb.mk_mem_fixedPoints_linearComplexAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_fixedPoints_linearComplexAction

#check TopComb.continuousSMul_linearComplexAction
/-- info: 'TopComb.continuousSMul_linearComplexAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_linearComplexAction

#check TopComb.exists_circleRoots_zpow_eq_one_iff
/-- info: 'TopComb.exists_circleRoots_zpow_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_circleRoots_zpow_eq_one_iff

#check TopComb.absResidue
/-- info: 'TopComb.absResidue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.absResidue

#check TopComb.leftIMap
/-- info: 'TopComb.leftIMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.leftIMap

#check TopComb.linearQuaternionicAction
/-- info: 'TopComb.linearQuaternionicAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearQuaternionicAction

#check TopComb.nonempty_fixedPoints_circle_linearQuaternionicAction
/-- info: 'TopComb.nonempty_fixedPoints_circle_linearQuaternionicAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_fixedPoints_circle_linearQuaternionicAction

#check TopComb.nonempty_fixedPoints_linearQuaternionicAction
/-- info: 'TopComb.nonempty_fixedPoints_linearQuaternionicAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_fixedPoints_linearQuaternionicAction

#check TopComb.nonempty_fixed_leftIMap
/-- info: 'TopComb.nonempty_fixed_leftIMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_fixed_leftIMap

#check TopComb.continuousSMul_linearQuaternionicAction
/-- info: 'TopComb.continuousSMul_linearQuaternionicAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_linearQuaternionicAction

#check TopComb.linearQuaternionicAction_smul_eq_iff
/-- info: 'TopComb.linearQuaternionicAction_smul_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearQuaternionicAction_smul_eq_iff

#check TopComb.Cech.isCohomologyProjectiveSpace_complexProjectiveSpace
/-- info: 'TopComb.Cech.isCohomologyProjectiveSpace_complexProjectiveSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isCohomologyProjectiveSpace_complexProjectiveSpace

#check TopComb.Cech.isCohomologyProjectiveSpace_of_free
/-- info: 'TopComb.Cech.isCohomologyProjectiveSpace_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isCohomologyProjectiveSpace_of_free

#check TopComb.Cech.isCohomologyProjectiveSpace_quaternionicProjectiveSpace
/-- info: 'TopComb.Cech.isCohomologyProjectiveSpace_quaternionicProjectiveSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isCohomologyProjectiveSpace_quaternionicProjectiveSpace

#check TopComb.Cech.quaternionHopfOrbitHomeomorph
/-- info: 'TopComb.Cech.quaternionHopfOrbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quaternionHopfOrbitHomeomorph

#check TopComb.Cech.isLocallyEuclidean_quaternionicProjectiveSpace
/-- info: 'TopComb.Cech.isLocallyEuclidean_quaternionicProjectiveSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isLocallyEuclidean_quaternionicProjectiveSpace

#check TopComb.isIso_singularHomology_of_isCoprime_sphereDegree
/-- info: 'TopComb.isIso_singularHomology_of_isCoprime_sphereDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_singularHomology_of_isCoprime_sphereDegree

#check TopComb.isIso_cohomologyMap_of_isIso_singularHomology
/-- info: 'TopComb.isIso_cohomologyMap_of_isIso_singularHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_cohomologyMap_of_isIso_singularHomology

#check TopComb.exists_degree_orbitComplement
/-- info: 'TopComb.exists_degree_orbitComplement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_degree_orbitComplement

#check TopComb.isIntCohomologySphere_orbitComplement
/-- info: 'TopComb.isIntCohomologySphere_orbitComplement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIntCohomologySphere_orbitComplement

#check TopComb.nonempty_fixedPoints_orbitComplement
/-- info: 'TopComb.nonempty_fixedPoints_orbitComplement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_fixedPoints_orbitComplement

#check TopComb.OrbitComplement.exists_degree_spheres
/-- info: 'TopComb.OrbitComplement.exists_degree_spheres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitComplement.exists_degree_spheres

#check TopComb.OrbitComplement.isIso_singularHomology_toTwoSphere
/-- info: 'TopComb.OrbitComplement.isIso_singularHomology_toTwoSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitComplement.isIso_singularHomology_toTwoSphere

#check TopComb.OrbitComplement.isIso_cohomologyMap_toTwoSphere
/-- info: 'TopComb.OrbitComplement.isIso_cohomologyMap_toTwoSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitComplement.isIso_cohomologyMap_toTwoSphere

#check TopComb.OrbitComplement.sphereDegree_eq_of_powerMap
/-- info: 'TopComb.OrbitComplement.sphereDegree_eq_of_powerMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitComplement.sphereDegree_eq_of_powerMap

#check TopComb.OrbitComplement.range_firstSphere
/-- info: 'TopComb.OrbitComplement.range_firstSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitComplement.range_firstSphere

#check TopComb.OrbitComplement.range_secondSphere
/-- info: 'TopComb.OrbitComplement.range_secondSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitComplement.range_secondSphere

#check TopComb.WeightedSphere.mem_orbit_base
/-- info: 'TopComb.WeightedSphere.mem_orbit_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedSphere.mem_orbit_base

#check TopComb.WeightedSphere.injective_smul_base
/-- info: 'TopComb.WeightedSphere.injective_smul_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedSphere.injective_smul_base
