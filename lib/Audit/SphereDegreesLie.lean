module

import TopComb.EquivariantHomotopy.SphereDegreesLie.Congruences
import TopComb.EquivariantHomotopy.SphereDegreesLie.Homotopies
import TopComb.EquivariantHomotopy.SphereDegreesLie.OrientedCancellation
import TopComb.EquivariantHomotopy.SphereDegreesLie.Realization
import TopComb.EquivariantHomotopy.SphereDegreesLie.UnitSphereComplex
import TopComb.EquivariantHomotopy.SphereDegreesLie.WeylSphere

/-! # Axiom audit: degrees of maps between representation spheres of compact Lie groups

Prints the definitions and results of `EquivariantHomotopy/SphereDegreesLie/` (degree functions of
equivariant maps between the unit spheres of complex representations of a compact Lie group, the
congruences between the degrees, the Hopf theorem and oriented homotopy equivalences), after
T. tom Dieck, *Transformation Groups*, Section II.5, and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/SphereDegreesLie.lean`.
-/

#check @TopComb.UnitSphere.forms
/--
info: 'TopComb.UnitSphere.forms' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.forms

#check @TopComb.UnitSphere.forms_apply
/--
info: 'TopComb.UnitSphere.forms_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.forms_apply

#check @TopComb.UnitSphere.forms_smul
/--
info: 'TopComb.UnitSphere.forms_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.forms_smul

#check @TopComb.UnitSphere.eq_of_forms_eq
/--
info: 'TopComb.UnitSphere.eq_of_forms_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.eq_of_forms_eq

#check @TopComb.UnitSphere.mem_iff_of_mem_orderCone
/--
info: 'TopComb.UnitSphere.mem_iff_of_mem_orderCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.mem_iff_of_mem_orderCone

#check @TopComb.UnitSphere.isConePartition_forms
/--
info: 'TopComb.UnitSphere.isConePartition_forms' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.isConePartition_forms

#check @TopComb.UnitSphere.mem_sphere_iff_norm
/--
info: 'TopComb.UnitSphere.mem_sphere_iff_norm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.mem_sphere_iff_norm

#check @TopComb.UnitSphere.sphereCW
/--
info: 'TopComb.UnitSphere.sphereCW' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.sphereCW

#check @TopComb.UnitSphere.exists_openCell_eq
/--
info: 'TopComb.UnitSphere.exists_openCell_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.exists_openCell_eq

#check @TopComb.UnitSphere.exists_relGCWComplex
/--
info: 'TopComb.UnitSphere.exists_relGCWComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.exists_relGCWComplex

#check @TopComb.UnitaryRep.realRepresentation
/--
info: 'TopComb.UnitaryRep.realRepresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.realRepresentation

#check @TopComb.UnitaryRep.realRepresentation_apply
/--
info: 'TopComb.UnitaryRep.realRepresentation_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.realRepresentation_apply

#check @TopComb.UnitaryRep.finrank_repFixedSpace
/--
info: 'TopComb.UnitaryRep.finrank_repFixedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.finrank_repFixedSpace

#check @TopComb.UnitaryRep.continuousSMul_sphere
/--
info: 'TopComb.UnitaryRep.continuousSMul_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.continuousSMul_sphere

#check @TopComb.UnitaryRep.isGENR_sphere
/--
info: 'TopComb.UnitaryRep.isGENR_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.isGENR_sphere

#check @TopComb.UnitaryRep.exists_extension_sphere
/--
info: 'TopComb.UnitaryRep.exists_extension_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_extension_sphere

#check @TopComb.UnitaryRep.hasIndex_fixedPoints_sphere
/--
info: 'TopComb.UnitaryRep.hasIndex_fixedPoints_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.hasIndex_fixedPoints_sphere

#check @TopComb.UnitaryRep.isConnBelow_fixedPoints_sphere
/--
info: 'TopComb.UnitaryRep.isConnBelow_fixedPoints_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.isConnBelow_fixedPoints_sphere

#check @TopComb.UnitaryRep.cyclicTarget_fixedPoints_sphere
/--
info: 'TopComb.UnitaryRep.cyclicTarget_fixedPoints_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.cyclicTarget_fixedPoints_sphere

#check @TopComb.UnitaryRep.homotopic_id_sphere_of_isometry
/--
info: 'TopComb.UnitaryRep.homotopic_id_sphere_of_isometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.homotopic_id_sphere_of_isometry

#check @TopComb.UnitaryRep.coe_fixedSphereHomeomorph_symm
/--
info: 'TopComb.UnitaryRep.coe_fixedSphereHomeomorph_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.coe_fixedSphereHomeomorph_symm

#check @TopComb.UnitaryRep.fixedSphereHomeomorph_symm_smul
/--
info: 'TopComb.UnitaryRep.fixedSphereHomeomorph_symm_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedSphereHomeomorph_symm_smul

#check @TopComb.UnitaryRep.homotopic_id_weylTranslation
/--
info: 'TopComb.UnitaryRep.homotopic_id_weylTranslation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.homotopic_id_weylTranslation

#check @TopComb.UnitaryRep.integralPullback_weylTranslation
/--
info: 'TopComb.UnitaryRep.integralPullback_weylTranslation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.integralPullback_weylTranslation

#check @TopComb.UnitaryRep.singularPart
/--
info: 'TopComb.UnitaryRep.singularPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.singularPart

#check @TopComb.UnitaryRep.exists_weylComplex
/--
info: 'TopComb.UnitaryRep.exists_weylComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_weylComplex

#check @TopComb.UnitaryRep.realDim_lt_of_lt
/--
info: 'TopComb.UnitaryRep.realDim_lt_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.realDim_lt_of_lt

#check @TopComb.UnitaryRep.exists_weylMap
/--
info: 'TopComb.UnitaryRep.exists_weylMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_weylMap

#check @TopComb.UnitaryRep.exists_mem_fixed_stabilizer_eq
/--
info: 'TopComb.UnitaryRep.exists_mem_fixed_stabilizer_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_mem_fixed_stabilizer_eq

#check @TopComb.UnitaryRep.exists_fixedDegree_eq_of_modEq
/--
info: 'TopComb.UnitaryRep.exists_fixedDegree_eq_of_modEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_fixedDegree_eq_of_modEq

#check @TopComb.UnitaryRep.nonempty_gMap_sphere
/--
info: 'TopComb.UnitaryRep.nonempty_gMap_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.nonempty_gMap_sphere

#check @TopComb.UnitaryRep.exists_fixedDegree_eq_of_steps
/--
info: 'TopComb.UnitaryRep.exists_fixedDegree_eq_of_steps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_fixedDegree_eq_of_steps

#check @TopComb.UnitaryRep.fixed_le_fixed
/--
info: 'TopComb.UnitaryRep.fixed_le_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixed_le_fixed

#check @TopComb.UnitaryRep.fixed_topologicalClosure
/--
info: 'TopComb.UnitaryRep.fixed_topologicalClosure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixed_topologicalClosure

#check @TopComb.UnitaryRep.finrank_fixed_eq_of_isClosed
/--
info: 'TopComb.UnitaryRep.finrank_fixed_eq_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.finrank_fixed_eq_of_isClosed

#check @TopComb.UnitaryRep.fixed_eq_of_fixedPoints_eq
/--
info: 'TopComb.UnitaryRep.fixed_eq_of_fixedPoints_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixed_eq_of_fixedPoints_eq

#check @TopComb.UnitaryRep.mem_fixed_sumRep
/--
info: 'TopComb.UnitaryRep.mem_fixed_sumRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.mem_fixed_sumRep

#check @TopComb.UnitaryRep.fixed_eq_of_fixed_sumRep_eq
/--
info: 'TopComb.UnitaryRep.fixed_eq_of_fixed_sumRep_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixed_eq_of_fixed_sumRep_eq

#check @TopComb.UnitaryRep.continuous_sumRep
/--
info: 'TopComb.UnitaryRep.continuous_sumRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.continuous_sumRep

#check @TopComb.UnitaryRep.SatisfiesCongruence.modEq_of_weylPreimage
/--
info: 'TopComb.UnitaryRep.SatisfiesCongruence.modEq_of_weylPreimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.SatisfiesCongruence.modEq_of_weylPreimage

#check @TopComb.UnitaryRep.extendClassFunction
/--
info: 'TopComb.UnitaryRep.extendClassFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.extendClassFunction

#check @TopComb.UnitaryRep.extendClassFunction_toSubgroup
/--
info: 'TopComb.UnitaryRep.extendClassFunction_toSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.extendClassFunction_toSubgroup

#check @TopComb.UnitaryRep.extendClassFunction_of_not
/--
info: 'TopComb.UnitaryRep.extendClassFunction_of_not' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.extendClassFunction_of_not

#check @TopComb.UnitaryRep.extendClassFunction_conj
/--
info: 'TopComb.UnitaryRep.extendClassFunction_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.extendClassFunction_conj

#check @TopComb.UnitaryRep.extendClassFunction_rep
/--
info: 'TopComb.UnitaryRep.extendClassFunction_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.extendClassFunction_rep

#check @TopComb.UnitaryRep.finsum_extendClassFunction
/--
info: 'TopComb.UnitaryRep.finsum_extendClassFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.finsum_extendClassFunction

#check @TopComb.UnitaryRep.SatisfiesLieCongruence
/--
info: 'TopComb.UnitaryRep.SatisfiesLieCongruence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.SatisfiesLieCongruence

#check @TopComb.UnitaryRep.satisfiesLieCongruence_iff
/--
info: 'TopComb.UnitaryRep.satisfiesLieCongruence_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.satisfiesLieCongruence_iff

#check @TopComb.UnitaryRep.satisfiesCongruence_iff_of_eq
/--
info: 'TopComb.UnitaryRep.satisfiesCongruence_iff_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.satisfiesCongruence_iff_of_eq

#check @TopComb.UnitaryRep.weylCoefficient_self_of_isClosed
/--
info: 'TopComb.UnitaryRep.weylCoefficient_self_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.weylCoefficient_self_of_isClosed

#check @TopComb.UnitaryRep.satisfiesLieCongruence_iff_int
/--
info: 'TopComb.UnitaryRep.satisfiesLieCongruence_iff_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.satisfiesLieCongruence_iff_int

#check @TopComb.UnitaryRep.satisfiesLieCongruence_rep_iff
/--
info: 'TopComb.UnitaryRep.satisfiesLieCongruence_rep_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.satisfiesLieCongruence_rep_iff

#check @TopComb.UnitaryRep.eventually_exists_fixed_eq
/--
info: 'TopComb.UnitaryRep.eventually_exists_fixed_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.eventually_exists_fixed_eq

#check @TopComb.UnitaryRep.isLocallyConstant_of_fixed_eq
/--
info: 'TopComb.UnitaryRep.isLocallyConstant_of_fixed_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.isLocallyConstant_of_fixed_eq

#check @TopComb.UnitaryRep.degreeFunction
/--
info: 'TopComb.UnitaryRep.degreeFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.degreeFunction

#check @TopComb.UnitaryRep.degreeFunction_mk
/--
info: 'TopComb.UnitaryRep.degreeFunction_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.degreeFunction_mk

#check @TopComb.UnitaryRep.isLocallyConstant_degreeFunction
/--
info: 'TopComb.UnitaryRep.isLocallyConstant_degreeFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.isLocallyConstant_degreeFunction

#check @TopComb.UnitaryRep.satisfiesLieCongruence_degreeFunction
/--
info: 'TopComb.UnitaryRep.satisfiesLieCongruence_degreeFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.satisfiesLieCongruence_degreeFunction

#check @TopComb.UnitaryRep.exists_degreeFunction_eq_iff
/--
info: 'TopComb.UnitaryRep.exists_degreeFunction_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_degreeFunction_eq_iff

#check @TopComb.UnitaryRep.exists_fixedDegree_eq_of_family_of_lie
/--
info: 'TopComb.UnitaryRep.exists_fixedDegree_eq_of_family_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_fixedDegree_eq_of_family_of_lie

#check @TopComb.UnitaryRep.exists_int_weylCoefficient_of_lie
/--
info: 'TopComb.UnitaryRep.exists_int_weylCoefficient_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_int_weylCoefficient_of_lie

#check @TopComb.UnitaryRep.exists_fixedDegree_eq_iff_of_lie_of_finite
/--
info: 'TopComb.UnitaryRep.exists_fixedDegree_eq_iff_of_lie_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_fixedDegree_eq_iff_of_lie_of_finite

#check @TopComb.UnitaryRep.degree_mul_fixedDegree_top_eq
/--
info: 'TopComb.UnitaryRep.degree_mul_fixedDegree_top_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.degree_mul_fixedDegree_top_eq

#check @TopComb.IsTorusExtension.exists_continuousMulEquiv
/--
info: 'TopComb.IsTorusExtension.exists_continuousMulEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTorusExtension.exists_continuousMulEquiv

#check @TopComb.UnitaryRep.fixedDegree_mul_eq_of_isTorusExtension
/--
info: 'TopComb.UnitaryRep.fixedDegree_mul_eq_of_isTorusExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree_mul_eq_of_isTorusExtension

#check @TopComb.UnitaryRep.exists_sign_of_isTorusExtension
/--
info: 'TopComb.UnitaryRep.exists_sign_of_isTorusExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_sign_of_isTorusExtension

#check @TopComb.UnitaryRep.value_sumRep
/--
info: 'TopComb.UnitaryRep.value_sumRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.value_sumRep

#check @TopComb.UnitaryRep.value_weylRep_sumRep
/--
info: 'TopComb.UnitaryRep.value_weylRep_sumRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.value_weylRep_sumRep

#check @TopComb.UnitaryRep.weylCoefficient_sumRep
/--
info: 'TopComb.UnitaryRep.weylCoefficient_sumRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.weylCoefficient_sumRep

#check @TopComb.UnitaryRep.satisfiesLieCongruence_sumRep
/--
info: 'TopComb.UnitaryRep.satisfiesLieCongruence_sumRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.satisfiesLieCongruence_sumRep

#check @TopComb.UnitaryRep.fixedDegree_topologicalClosure
/--
info: 'TopComb.UnitaryRep.fixedDegree_topologicalClosure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree_topologicalClosure

#check @TopComb.UnitaryRep.fixedDegree_eq_one_of_finite
/--
info: 'TopComb.UnitaryRep.fixedDegree_eq_one_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree_eq_one_of_finite

#check @TopComb.UnitaryRep.exists_oriented_of_sum_of_lie
/--
info: 'TopComb.UnitaryRep.exists_oriented_of_sum_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_oriented_of_sum_of_lie

#check @TopComb.UnitaryRep.exists_oriented_symm_of_lie
/--
info: 'TopComb.UnitaryRep.exists_oriented_symm_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_oriented_symm_of_lie

#check @TopComb.UnitaryRep.exists_weylHomotopy
/--
info: 'TopComb.UnitaryRep.exists_weylHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_weylHomotopy

#check @TopComb.UnitaryRep.isGHomotopic_iff_of_lie
/--
info: 'TopComb.UnitaryRep.isGHomotopic_iff_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.isGHomotopic_iff_of_lie

#check @TopComb.UnitaryRep.exists_oriented_inverse_of_lie
/--
info: 'TopComb.UnitaryRep.exists_oriented_inverse_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_oriented_inverse_of_lie
