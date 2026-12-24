module

import TopComb.EquivariantHomotopy.RepresentationSpheresLie.ComplexOrientation
import TopComb.EquivariantHomotopy.RepresentationSpheresLie.HopfAssumptions
import TopComb.EquivariantHomotopy.RepresentationSpheresLie.HopfTheorem
import TopComb.EquivariantHomotopy.RepresentationSpheresLie.InvariantGluing
import TopComb.EquivariantHomotopy.RepresentationSpheresLie.SelfMaps
import TopComb.EquivariantHomotopy.RepresentationSpheresLie.SubspaceForms
import TopComb.EquivariantHomotopy.RepresentationSpheresLie.WeylRepresentation

/-! # Axiom audit: representation spheres of compact Lie groups

Prints the definitions and results of `EquivariantHomotopy/RepresentationSpheresLie/` (the
equivariant Hopf theorem for maps from representation spheres of a compact Lie group, realization of
degrees and congruences between them), after T. tom Dieck, *Transformation Groups*, Section II.4,
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run
with
`lake env lean -DwarningAsError=true Audit/RepresentationSpheresLie.lean`.
-/

#check @TopComb.exists_linearMap_ker_eq
/--
info: 'TopComb.exists_linearMap_ker_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_linearMap_ker_eq

#check @TopComb.RepSphere.subspaceForms
/--
info: 'TopComb.RepSphere.subspaceForms' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.subspaceForms

#check @TopComb.RepSphere.subspaceForms_sub
/--
info: 'TopComb.RepSphere.subspaceForms_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.subspaceForms_sub

#check @TopComb.RepSphere.subspaceForms_smul
/--
info: 'TopComb.RepSphere.subspaceForms_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.subspaceForms_smul

#check @TopComb.RepSphere.eq_of_subspaceForms_eq
/--
info: 'TopComb.RepSphere.eq_of_subspaceForms_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.eq_of_subspaceForms_eq

#check @TopComb.RepSphere.mem_iff_of_mem_orderCone
/--
info: 'TopComb.RepSphere.mem_iff_of_mem_orderCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.mem_iff_of_mem_orderCone

#check @TopComb.RepSphere.isConePartition_subspaceForms
/--
info: 'TopComb.RepSphere.isConePartition_subspaceForms' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.isConePartition_subspaceForms

#check @TopComb.RepSphere.subspaceCW
/--
info: 'TopComb.RepSphere.subspaceCW' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.subspaceCW

#check @TopComb.RepSphere.isCellularAction_subspaceCW
/--
info: 'TopComb.RepSphere.isCellularAction_subspaceCW' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.isCellularAction_subspaceCW

#check @TopComb.RepSphere.exists_openCell_subspaceCW_eq
/--
info: 'TopComb.RepSphere.exists_openCell_subspaceCW_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.exists_openCell_subspaceCW_eq

#check @TopComb.RepSphere.le_finrank_of_forall_mem
/--
info: 'TopComb.RepSphere.le_finrank_of_forall_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.le_finrank_of_forall_mem

#check @TopComb.RepSphere.fst_eq_zero_of_mem_orderCone_pole
/--
info: 'TopComb.RepSphere.fst_eq_zero_of_mem_orderCone_pole' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.fst_eq_zero_of_mem_orderCone_pole

#check @TopComb.RepSphere.eq_pole_of_mem_orderCone
/--
info: 'TopComb.RepSphere.eq_pole_of_mem_orderCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.eq_pole_of_mem_orderCone

#check @TopComb.RepSphere.homeomorph_coe_mem_iff
/--
info: 'TopComb.RepSphere.homeomorph_coe_mem_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.homeomorph_coe_mem_iff

#check @TopComb.RepSphere.exists_relGCWComplex_subspaces
/--
info: 'TopComb.RepSphere.exists_relGCWComplex_subspaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.exists_relGCWComplex_subspaces

#check @TopComb.finite_isotropyGroups_fixedPoints
/--
info: 'TopComb.finite_isotropyGroups_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_isotropyGroups_fixedPoints

#check @TopComb.normalizer_smul_mem_repFixed
/--
info: 'TopComb.normalizer_smul_mem_repFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizer_smul_mem_repFixed

#check @TopComb.weylRepFixedAction
/--
info: 'TopComb.weylRepFixedAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylRepFixedAction

#check @TopComb.coe_weylRepFixedAction_smul
/--
info: 'TopComb.coe_weylRepFixedAction_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_weylRepFixedAction_smul

#check @TopComb.continuousConstSMul_weylRepFixedAction
/--
info: 'TopComb.continuousConstSMul_weylRepFixedAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousConstSMul_weylRepFixedAction

#check @TopComb.smulCommClass_weylRepFixedAction
/--
info: 'TopComb.smulCommClass_weylRepFixedAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulCommClass_weylRepFixedAction

#check @TopComb.onePointFixedHomeomorph_weyl_smul
/--
info: 'TopComb.onePointFixedHomeomorph_weyl_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointFixedHomeomorph_weyl_smul

#check @TopComb.coe_onePointFixedHomeomorph_coe
/--
info: 'TopComb.coe_onePointFixedHomeomorph_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_onePointFixedHomeomorph_coe

#check @TopComb.IsSubspaceArrangement
/--
info: 'TopComb.IsSubspaceArrangement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSubspaceArrangement

#check @TopComb.isSubspaceArrangement_empty
/--
info: 'TopComb.isSubspaceArrangement_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSubspaceArrangement_empty

#check @TopComb.isSubspaceArrangement_infty
/--
info: 'TopComb.isSubspaceArrangement_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSubspaceArrangement_infty

#check @TopComb.isSubspaceArrangement_subspace
/--
info: 'TopComb.isSubspaceArrangement_subspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSubspaceArrangement_subspace

#check @TopComb.fixedSphereSingularPart
/--
info: 'TopComb.fixedSphereSingularPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedSphereSingularPart

#check @TopComb.exists_weylComplex_onePoint
/--
info: 'TopComb.exists_weylComplex_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_weylComplex_onePoint

#check @TopComb.mem_or_orbitTypeOf_eq_iff
/--
info: 'TopComb.mem_or_orbitTypeOf_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_or_orbitTypeOf_eq_iff

#check @TopComb.exists_glue_fixedPoints_of_isClosed
/--
info: 'TopComb.exists_glue_fixedPoints_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_glue_fixedPoints_of_isClosed

#check @TopComb.HomotopyExtends.of_fixedPoints
/--
info: 'TopComb.HomotopyExtends.of_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtends.of_fixedPoints

#check @TopComb.stabilizer_eq_of_notMem_withTypesIn
/--
info: 'TopComb.stabilizer_eq_of_notMem_withTypesIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_eq_of_notMem_withTypesIn

#check @TopComb.IsGENR.withTypesIn_induction
/--
info: 'TopComb.IsGENR.withTypesIn_induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.withTypesIn_induction

#check @TopComb.HasCodimGap
/--
info: 'TopComb.HasCodimGap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasCodimGap

#check @TopComb.hasCodimGap_one
/--
info: 'TopComb.hasCodimGap_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCodimGap_one

#check @TopComb.HasCodimGap.isZero_integralCohomology
/--
info: 'TopComb.HasCodimGap.isZero_integralCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasCodimGap.isZero_integralCohomology

#check @TopComb.exists_stabilizer_eq_of_mem_isotropyTypes
/--
info: 'TopComb.exists_stabilizer_eq_of_mem_isotropyTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_stabilizer_eq_of_mem_isotropyTypes

#check @TopComb.sphereFixedDim_mapConjSubgroup
/--
info: 'TopComb.sphereFixedDim_mapConjSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDim_mapConjSubgroup

#check @TopComb.nonempty_orientation_onePoint_of_pos
/--
info: 'TopComb.nonempty_orientation_onePoint_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_orientation_onePoint_of_pos

#check @TopComb.nonempty_orientation_fixedPoints_of_pos
/--
info: 'TopComb.nonempty_orientation_fixedPoints_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_orientation_fixedPoints_of_pos

#check @TopComb.isClosed_of_mem_isotropyTypes
/--
info: 'TopComb.isClosed_of_mem_isotropyTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_of_mem_isotropyTypes

#check @TopComb.SphereHopfAssumptions
/--
info: 'TopComb.SphereHopfAssumptions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHopfAssumptions

#check @TopComb.SphereHopfAssumptions.nonempty_target
/--
info: 'TopComb.SphereHopfAssumptions.nonempty_target' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHopfAssumptions.nonempty_target

#check @TopComb.SphereHopfAssumptions.nonempty_orientation
/--
info: 'TopComb.SphereHopfAssumptions.nonempty_orientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHopfAssumptions.nonempty_orientation

#check @TopComb.SphereHopfAssumptions.cyclicPair
/--
info: 'TopComb.SphereHopfAssumptions.cyclicPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHopfAssumptions.cyclicPair

#check @TopComb.SphereHopfAssumptions.cyclicPair_degree
/--
info: 'TopComb.SphereHopfAssumptions.cyclicPair_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHopfAssumptions.cyclicPair_degree

#check @TopComb.SphereHopfAssumptions.degree_modEq_fixedPoints
/--
info: 'TopComb.SphereHopfAssumptions.degree_modEq_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHopfAssumptions.degree_modEq_fixedPoints

#check @TopComb.SphereHopfAssumptions.exists_weylMap
/--
info: 'TopComb.SphereHopfAssumptions.exists_weylMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHopfAssumptions.exists_weylMap

#check @TopComb.SphereHopfAssumptions.exists_weylHomotopy
/--
info: 'TopComb.SphereHopfAssumptions.exists_weylHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHopfAssumptions.exists_weylHomotopy

#check @TopComb.isUpperSet_insert_of_lt
/--
info: 'TopComb.isUpperSet_insert_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isUpperSet_insert_of_lt

#check @TopComb.orbitType_mk_lt_mk_of_lt
/--
info: 'TopComb.orbitType_mk_lt_mk_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitType_mk_lt_mk_of_lt

#check @TopComb.preimage_withTypesIn_eq
/--
info: 'TopComb.preimage_withTypesIn_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.preimage_withTypesIn_eq

#check @TopComb.SphereHopfAssumptions.homotopyExtends
/--
info: 'TopComb.SphereHopfAssumptions.homotopyExtends' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHopfAssumptions.homotopyExtends

#check @TopComb.SphereHopfAssumptions.exists_homotopy_extension
/--
info: 'TopComb.SphereHopfAssumptions.exists_homotopy_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHopfAssumptions.exists_homotopy_extension

#check @TopComb.SphereHopfAssumptions.degree_modEq_of_homotopyExtends
/--
info: 'TopComb.SphereHopfAssumptions.degree_modEq_of_homotopyExtends' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHopfAssumptions.degree_modEq_of_homotopyExtends

#check @TopComb.SphereHopfAssumptions.degree_modEq_of_eq
/--
info: 'TopComb.SphereHopfAssumptions.degree_modEq_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHopfAssumptions.degree_modEq_of_eq

#check @TopComb.SphereHopfAssumptions.exists_degree_eq
/--
info: 'TopComb.SphereHopfAssumptions.exists_degree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHopfAssumptions.exists_degree_eq

#check @TopComb.SphereHopfAssumptions.exists_extension
/--
info: 'TopComb.SphereHopfAssumptions.exists_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHopfAssumptions.exists_extension

#check @TopComb.SphereHopfAssumptions.exists_gMap
/--
info: 'TopComb.SphereHopfAssumptions.exists_gMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHopfAssumptions.exists_gMap

#check @TopComb.SphereHopfAssumptions.isGHomotopic_iff
/--
info: 'TopComb.SphereHopfAssumptions.isGHomotopic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHopfAssumptions.isGHomotopic_iff

#check @TopComb.SphereHopfAssumptions.isPointedGHomotopic_iff
/--
info: 'TopComb.SphereHopfAssumptions.isPointedGHomotopic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHopfAssumptions.isPointedGHomotopic_iff

#check @TopComb.isConnBelow_fixedPoints_onePoint
/--
info: 'TopComb.isConnBelow_fixedPoints_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_fixedPoints_onePoint

#check @TopComb.nonempty_homotopyGroup_fixedPoints_onePoint
/--
info: 'TopComb.nonempty_homotopyGroup_fixedPoints_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyGroup_fixedPoints_onePoint

#check @TopComb.HasEvenGaps.hasCodimGap
/--
info: 'TopComb.HasEvenGaps.hasCodimGap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEvenGaps.hasCodimGap

#check @TopComb.HasEvenGaps.mem_degreeSupport
/--
info: 'TopComb.HasEvenGaps.mem_degreeSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEvenGaps.mem_degreeSupport

#check @TopComb.exists_hopfOrientationOn_onePoint
/--
info: 'TopComb.exists_hopfOrientationOn_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_hopfOrientationOn_onePoint

#check @TopComb.sphereHopfAssumptions_onePoint
/--
info: 'TopComb.sphereHopfAssumptions_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereHopfAssumptions_onePoint

#check @TopComb.exists_isotropyTypes_repFixed_eq
/--
info: 'TopComb.exists_isotropyTypes_repFixed_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isotropyTypes_repFixed_eq

#check @TopComb.sphereFixedDegree_eq_of_repFixed_eq
/--
info: 'TopComb.sphereFixedDegree_eq_of_repFixed_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_eq_of_repFixed_eq

#check @TopComb.sphereSelfMap_homotopic_iff_isotropyTypes
/--
info: 'TopComb.sphereSelfMap_homotopic_iff_isotropyTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSelfMap_homotopic_iff_isotropyTypes

#check @TopComb.sphereSelfMap_homotopic_iff_of_lie
/--
info: 'TopComb.sphereSelfMap_homotopic_iff_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSelfMap_homotopic_iff_of_lie

#check @TopComb.sphereFixedDegree_modEq_of_eq
/--
info: 'TopComb.sphereFixedDegree_modEq_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_modEq_of_eq

#check @TopComb.sphereFixedDegree_modEq_of_eqOn
/--
info: 'TopComb.sphereFixedDegree_modEq_of_eqOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_modEq_of_eqOn

#check @TopComb.card_dvd_sphereFixedDegree_of_lie
/--
info: 'TopComb.card_dvd_sphereFixedDegree_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_dvd_sphereFixedDegree_of_lie

#check @TopComb.exists_sphereFixedDegree_eq
/--
info: 'TopComb.exists_sphereFixedDegree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sphereFixedDegree_eq

#check @TopComb.exists_sphereFixedDegree_eq_mul_card
/--
info: 'TopComb.exists_sphereFixedDegree_eq_mul_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sphereFixedDegree_eq_mul_card

#check @TopComb.sphereSelfMap_homotopic_iff_of_complex
/--
info: 'TopComb.sphereSelfMap_homotopic_iff_of_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSelfMap_homotopic_iff_of_complex

#check @TopComb.homotopic_id_onePoint_of_complex
/--
info: 'TopComb.homotopic_id_onePoint_of_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_id_onePoint_of_complex

#check @TopComb.complexRepFixed
/--
info: 'TopComb.complexRepFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexRepFixed

#check @TopComb.normalizerLinearEquiv
/--
info: 'TopComb.normalizerLinearEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerLinearEquiv

#check @TopComb.homotopic_id_weylTranslation
/--
info: 'TopComb.homotopic_id_weylTranslation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_id_weylTranslation

#check @TopComb.integralPullback_weylTranslation
/--
info: 'TopComb.integralPullback_weylTranslation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralPullback_weylTranslation
