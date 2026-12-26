module

import TopComb.SemifreeCorollaries.ConeManifolds
import TopComb.SemifreeCorollaries.EuclideanCollars
import TopComb.SemifreeCorollaries.FibreWedge
import TopComb.SemifreeCorollaries.FilledManifolds
import TopComb.SemifreeCorollaries.FiniteOrder
import TopComb.SemifreeCorollaries.FixedSpheres
import TopComb.SemifreeCorollaries.ManifoldTwelve
import TopComb.SemifreeCorollaries.QuaternionicFamilies
import TopComb.SemifreeCorollaries.RotationReduction
import TopComb.SemifreeCorollaries.SphereActions
import TopComb.SemifreeCorollaries.SphereRotations
import TopComb.SemifreeCorollaries.StableRotations
import TopComb.SemifreeCorollaries.SymplecticRotations
import TopComb.SemifreeCorollaries.TrivialActions
import TopComb.SemifreeCorollaries.WedgeFrames

/-! # Axiom audit of the library: corollaries on semifree circle actions

Prints the statements that are used for the corollaries of Section VI.9 of Bredon's *Introduction to
Compact Transformation Groups* and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/SemifreeCorollaries.lean`. -/

#check TopComb.SemifreeCorollaries.IsOrientedFilling
/-- info: 'TopComb.SemifreeCorollaries.IsOrientedFilling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.IsOrientedFilling

#check TopComb.FramedManifolds.IsCircleFilling.isOrientedFilling
/-- info: 'TopComb.FramedManifolds.IsCircleFilling.isOrientedFilling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.IsCircleFilling.isOrientedFilling

#check TopComb.SemifreeCorollaries.HasStandardIndexMultiple
/-- info: 'TopComb.SemifreeCorollaries.HasStandardIndexMultiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.HasStandardIndexMultiple

#check TopComb.SemifreeCorollaries.fillingIndex_eq_or_eq_neg_of_inv
/-- info: 'TopComb.SemifreeCorollaries.fillingIndex_eq_or_eq_neg_of_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.fillingIndex_eq_or_eq_neg_of_inv

#check TopComb.SemifreeCorollaries.nonempty_diffeomorph_sphere_family
/-- info: 'TopComb.SemifreeCorollaries.nonempty_diffeomorph_sphere_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.nonempty_diffeomorph_sphere_family

#check TopComb.SemifreeCorollaries.eq_of_diffeomorph_of_inv
/-- info: 'TopComb.SemifreeCorollaries.eq_of_diffeomorph_of_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.eq_of_diffeomorph_of_inv

#check TopComb.SemifreeCorollaries.exists_semifree_actions_on_sphere
/-- info: 'TopComb.SemifreeCorollaries.exists_semifree_actions_on_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.exists_semifree_actions_on_sphere

#check TopComb.SemifreeCorollaries.exists_eq_zsmul_of_two_nsmul
/-- info: 'TopComb.SemifreeCorollaries.exists_eq_zsmul_of_two_nsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.exists_eq_zsmul_of_two_nsmul

#check TopComb.SemifreeCorollaries.exists_homotopy_of_quaternionic
/-- info: 'TopComb.SemifreeCorollaries.exists_homotopy_of_quaternionic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.exists_homotopy_of_quaternionic

#check TopComb.SemifreeCorollaries.exists_real_homotopy_of_quaternionic
/-- info: 'TopComb.SemifreeCorollaries.exists_real_homotopy_of_quaternionic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.exists_real_homotopy_of_quaternionic

#check TopComb.SemifreeCorollaries.SympTwo
/-- info: 'TopComb.SemifreeCorollaries.SympTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.SympTwo

#check TopComb.SemifreeCorollaries.HermSpace
/-- info: 'TopComb.SemifreeCorollaries.HermSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.HermSpace

#check TopComb.SemifreeCorollaries.finrank_hermSpace
/-- info: 'TopComb.SemifreeCorollaries.finrank_hermSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.finrank_hermSpace

#check TopComb.SemifreeCorollaries.hermMatrix
/-- info: 'TopComb.SemifreeCorollaries.hermMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.hermMatrix

#check TopComb.SemifreeCorollaries.hermMatrix_apply
/-- info: 'TopComb.SemifreeCorollaries.hermMatrix_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.hermMatrix_apply

#check TopComb.SemifreeCorollaries.hermMatrix_injective
/-- info: 'TopComb.SemifreeCorollaries.hermMatrix_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.hermMatrix_injective

#check TopComb.SemifreeCorollaries.star_hermMatrix
/-- info: 'TopComb.SemifreeCorollaries.star_hermMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.star_hermMatrix

#check TopComb.SemifreeCorollaries.hermMatrix_mul_self
/-- info: 'TopComb.SemifreeCorollaries.hermMatrix_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.hermMatrix_mul_self

#check TopComb.SemifreeCorollaries.exists_hermMatrix_eq
/-- info: 'TopComb.SemifreeCorollaries.exists_hermMatrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.exists_hermMatrix_eq

#check TopComb.SemifreeCorollaries.re_trace_mul_comm
/-- info: 'TopComb.SemifreeCorollaries.re_trace_mul_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.re_trace_mul_comm

#check TopComb.SemifreeCorollaries.sympLinear
/-- info: 'TopComb.SemifreeCorollaries.sympLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.sympLinear

#check TopComb.SemifreeCorollaries.hermMatrix_sympLinear
/-- info: 'TopComb.SemifreeCorollaries.hermMatrix_sympLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.hermMatrix_sympLinear

#check TopComb.SemifreeCorollaries.sympLinear_mul
/-- info: 'TopComb.SemifreeCorollaries.sympLinear_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.sympLinear_mul

#check TopComb.SemifreeCorollaries.sympLinear_one
/-- info: 'TopComb.SemifreeCorollaries.sympLinear_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.sympLinear_one

#check TopComb.SemifreeCorollaries.norm_sympLinear
/-- info: 'TopComb.SemifreeCorollaries.norm_sympLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.norm_sympLinear

#check TopComb.SemifreeCorollaries.sympLinear_comp_inv
/-- info: 'TopComb.SemifreeCorollaries.sympLinear_comp_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.sympLinear_comp_inv

#check TopComb.SemifreeCorollaries.sympLinear_inv_comp
/-- info: 'TopComb.SemifreeCorollaries.sympLinear_inv_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.sympLinear_inv_comp

#check TopComb.SemifreeCorollaries.sympEquiv
/-- info: 'TopComb.SemifreeCorollaries.sympEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.sympEquiv

#check TopComb.SemifreeCorollaries.sympRotation
/-- info: 'TopComb.SemifreeCorollaries.sympRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.sympRotation

#check TopComb.SemifreeCorollaries.hermMatrix_sympRotation
/-- info: 'TopComb.SemifreeCorollaries.hermMatrix_sympRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.hermMatrix_sympRotation

#check TopComb.SemifreeCorollaries.continuous_hermMatrix
/-- info: 'TopComb.SemifreeCorollaries.continuous_hermMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.continuous_hermMatrix

#check TopComb.SemifreeCorollaries.continuous_sympRotation
/-- info: 'TopComb.SemifreeCorollaries.continuous_sympRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.continuous_sympRotation

#check TopComb.SemifreeCorollaries.continuous_sympRotation_apply
/-- info: 'TopComb.SemifreeCorollaries.continuous_sympRotation_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.continuous_sympRotation_apply

#check TopComb.SemifreeCorollaries.exists_reflection_eq
/-- info: 'TopComb.SemifreeCorollaries.exists_reflection_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.exists_reflection_eq

#check TopComb.SemifreeCorollaries.det_eq_one_of_continuous
/-- info: 'TopComb.SemifreeCorollaries.det_eq_one_of_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.det_eq_one_of_continuous

#check TopComb.SemifreeCorollaries.det_sympRotation
/-- info: 'TopComb.SemifreeCorollaries.det_sympRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.det_sympRotation

#check TopComb.SemifreeCorollaries.exists_sympRotation_eq
/-- info: 'TopComb.SemifreeCorollaries.exists_sympRotation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.exists_sympRotation_eq

#check TopComb.SemifreeCorollaries.eq_one_or_eq_neg_one_of_sympRotation_eq_one
/-- info: 'TopComb.SemifreeCorollaries.eq_one_or_eq_neg_one_of_sympRotation_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.eq_one_or_eq_neg_one_of_sympRotation_eq_one

#check TopComb.SemifreeCorollaries.isometryUnits
/-- info: 'TopComb.SemifreeCorollaries.isometryUnits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.isometryUnits

#check TopComb.SemifreeCorollaries.isometryUnits_injective
/-- info: 'TopComb.SemifreeCorollaries.isometryUnits_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.isometryUnits_injective

#check TopComb.SemifreeCorollaries.continuous_isometryUnits
/-- info: 'TopComb.SemifreeCorollaries.continuous_isometryUnits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.continuous_isometryUnits

#check TopComb.SemifreeCorollaries.exists_lift_sympRotation
/-- info: 'TopComb.SemifreeCorollaries.exists_lift_sympRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.exists_lift_sympRotation

#check TopComb.SemifreeCorollaries.exists_comp_homotopic
/-- info: 'TopComb.SemifreeCorollaries.exists_comp_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.exists_comp_homotopic

#check TopComb.SemifreeCorollaries.StablyConstant
/-- info: 'TopComb.SemifreeCorollaries.StablyConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.StablyConstant

#check TopComb.SemifreeCorollaries.stablyConstant_of_equiv
/-- info: 'TopComb.SemifreeCorollaries.stablyConstant_of_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.stablyConstant_of_equiv

#check TopComb.SemifreeCorollaries.StablyConstant.conj
/-- info: 'TopComb.SemifreeCorollaries.StablyConstant.conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.StablyConstant.conj

#check TopComb.SemifreeCorollaries.StablyConstant.of_prod
/-- info: 'TopComb.SemifreeCorollaries.StablyConstant.of_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.StablyConstant.of_prod

#check TopComb.SemifreeCorollaries.StablyConstant.prod_left
/-- info: 'TopComb.SemifreeCorollaries.StablyConstant.prod_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.StablyConstant.prod_left

#check TopComb.SemifreeCorollaries.StablyConstant.of_homotopy
/-- info: 'TopComb.SemifreeCorollaries.StablyConstant.of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.StablyConstant.of_homotopy

#check TopComb.SemifreeCorollaries.rightMul
/-- info: 'TopComb.SemifreeCorollaries.rightMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.rightMul

#check TopComb.SemifreeCorollaries.stablyConstant_rightMul
/-- info: 'TopComb.SemifreeCorollaries.stablyConstant_rightMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.stablyConstant_rightMul

#check TopComb.SemifreeCorollaries.sympRotation_unitaryOneBlockSucc
/-- info: 'TopComb.SemifreeCorollaries.sympRotation_unitaryOneBlockSucc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.sympRotation_unitaryOneBlockSucc

#check TopComb.SemifreeCorollaries.exists_unit_quaternion
/-- info: 'TopComb.SemifreeCorollaries.exists_unit_quaternion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.exists_unit_quaternion

#check TopComb.SemifreeCorollaries.stablyConstant_of_rotation
/-- info: 'TopComb.SemifreeCorollaries.stablyConstant_of_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.stablyConstant_of_rotation

#check TopComb.SemifreeCorollaries.StablyConstant.symm
/-- info: 'TopComb.SemifreeCorollaries.StablyConstant.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.StablyConstant.symm

#check TopComb.SemifreeCorollaries.StablyConstant.trans
/-- info: 'TopComb.SemifreeCorollaries.StablyConstant.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.StablyConstant.trans

#check TopComb.SemifreeCorollaries.hyperReflection
/-- info: 'TopComb.SemifreeCorollaries.hyperReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.hyperReflection

#check TopComb.SemifreeCorollaries.hyperReflection_apply
/-- info: 'TopComb.SemifreeCorollaries.hyperReflection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.hyperReflection_apply

#check TopComb.SemifreeCorollaries.hyperReflection_self
/-- info: 'TopComb.SemifreeCorollaries.hyperReflection_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.hyperReflection_self

#check TopComb.SemifreeCorollaries.hyperReflection_hyperReflection
/-- info: 'TopComb.SemifreeCorollaries.hyperReflection_hyperReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.hyperReflection_hyperReflection

#check TopComb.SemifreeCorollaries.continuous_hyperReflection
/-- info: 'TopComb.SemifreeCorollaries.continuous_hyperReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.continuous_hyperReflection

#check TopComb.SemifreeCorollaries.hyperReflection_add
/-- info: 'TopComb.SemifreeCorollaries.hyperReflection_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.hyperReflection_add

#check TopComb.SemifreeCorollaries.hyperReflection_add_self
/-- info: 'TopComb.SemifreeCorollaries.hyperReflection_add_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.hyperReflection_add_self

#check TopComb.SemifreeCorollaries.det_hyperReflection
/-- info: 'TopComb.SemifreeCorollaries.det_hyperReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.det_hyperReflection

#check TopComb.SemifreeCorollaries.isContinuousFamily_of_apply
/-- info: 'TopComb.SemifreeCorollaries.isContinuousFamily_of_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.isContinuousFamily_of_apply

#check TopComb.SemifreeCorollaries.stablyConstant_hyperReflection
/-- info: 'TopComb.SemifreeCorollaries.stablyConstant_hyperReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.stablyConstant_hyperReflection

#check TopComb.SemifreeCorollaries.exists_family_step
/-- info: 'TopComb.SemifreeCorollaries.exists_family_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.exists_family_step

#check TopComb.SemifreeCorollaries.exists_family_of_homotopy
/-- info: 'TopComb.SemifreeCorollaries.exists_family_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.exists_family_of_homotopy

#check TopComb.SemifreeCorollaries.stablyConstant_of_fixed
/-- info: 'TopComb.SemifreeCorollaries.stablyConstant_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.stablyConstant_of_fixed

#check TopComb.SemifreeCorollaries.sphereDegree_comp_prodMk
/-- info: 'TopComb.SemifreeCorollaries.sphereDegree_comp_prodMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.sphereDegree_comp_prodMk

#check TopComb.SemifreeCorollaries.familyMap
/-- info: 'TopComb.SemifreeCorollaries.familyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.familyMap

#check TopComb.SemifreeCorollaries.twoReflections
/-- info: 'TopComb.SemifreeCorollaries.twoReflections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.twoReflections

#check TopComb.SemifreeCorollaries.coe_sphere_ne_zero
/-- info: 'TopComb.SemifreeCorollaries.coe_sphere_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.coe_sphere_ne_zero

#check TopComb.SemifreeCorollaries.isContinuousFamily_hyperReflection
/-- info: 'TopComb.SemifreeCorollaries.isContinuousFamily_hyperReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.isContinuousFamily_hyperReflection

#check TopComb.SemifreeCorollaries.isContinuousFamily_twoReflections
/-- info: 'TopComb.SemifreeCorollaries.isContinuousFamily_twoReflections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.isContinuousFamily_twoReflections

#check TopComb.SemifreeCorollaries.sphereDegree_twoReflections
/-- info: 'TopComb.SemifreeCorollaries.sphereDegree_twoReflections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.sphereDegree_twoReflections

#check TopComb.SemifreeCorollaries.even_sphereDegree_orbit
/-- info: 'TopComb.SemifreeCorollaries.even_sphereDegree_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.even_sphereDegree_orbit

#check TopComb.SemifreeCorollaries.stablyConstant_of_nullhomotopic
/-- info: 'TopComb.SemifreeCorollaries.stablyConstant_of_nullhomotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.stablyConstant_of_nullhomotopic

#check TopComb.SemifreeCorollaries.stablyConstant_of_isometries_six
/-- info: 'TopComb.SemifreeCorollaries.stablyConstant_of_isometries_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.stablyConstant_of_isometries_six

#check TopComb.SemifreeCorollaries.stablyConstant_of_isometries
/-- info: 'TopComb.SemifreeCorollaries.stablyConstant_of_isometries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.stablyConstant_of_isometries

#check TopComb.SemifreeCorollaries.nullhomotopic_specialOrthogonal
/-- info: 'TopComb.SemifreeCorollaries.nullhomotopic_specialOrthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.nullhomotopic_specialOrthogonal

#check TopComb.SemifreeCorollaries.fibrePolynomial
/-- info: 'TopComb.SemifreeCorollaries.fibrePolynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.fibrePolynomial

#check TopComb.SemifreeCorollaries.mem_affine_iff
/-- info: 'TopComb.SemifreeCorollaries.mem_affine_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.mem_affine_iff

#check TopComb.SemifreeCorollaries.surjective_jacobiMatrixAt
/-- info: 'TopComb.SemifreeCorollaries.surjective_jacobiMatrixAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.surjective_jacobiMatrixAt

#check TopComb.SemifreeCorollaries.toAffine
/-- info: 'TopComb.SemifreeCorollaries.toAffine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.toAffine

#check TopComb.SemifreeCorollaries.ofAffine
/-- info: 'TopComb.SemifreeCorollaries.ofAffine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.ofAffine

#check TopComb.SemifreeCorollaries.toAffine_ofAffine
/-- info: 'TopComb.SemifreeCorollaries.toAffine_ofAffine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.toAffine_ofAffine

#check TopComb.SemifreeCorollaries.rePosEquivAffine
/-- info: 'TopComb.SemifreeCorollaries.rePosEquivAffine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.rePosEquivAffine

#check TopComb.SemifreeCorollaries.exists_fibre_homotopyEquiv_sphereWedge
/-- info: 'TopComb.SemifreeCorollaries.exists_fibre_homotopyEquiv_sphereWedge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.exists_fibre_homotopyEquiv_sphereWedge

#check TopComb.SemifreeCorollaries.detEquiv
/-- info: 'TopComb.SemifreeCorollaries.detEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.detEquiv

#check TopComb.SemifreeCorollaries.detEquiv_apply
/-- info: 'TopComb.SemifreeCorollaries.detEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.detEquiv_apply

#check TopComb.SemifreeCorollaries.isContinuousFamily_detEquiv
/-- info: 'TopComb.SemifreeCorollaries.isContinuousFamily_detEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.isContinuousFamily_detEquiv

#check TopComb.SemifreeCorollaries.exists_homotopy_family
/-- info: 'TopComb.SemifreeCorollaries.exists_homotopy_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.exists_homotopy_family

#check TopComb.SemifreeCorollaries.IsTrivialAlong
/-- info: 'TopComb.SemifreeCorollaries.IsTrivialAlong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.IsTrivialAlong

#check TopComb.SemifreeCorollaries.IsTrivialAlong.comp
/-- info: 'TopComb.SemifreeCorollaries.IsTrivialAlong.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.IsTrivialAlong.comp

#check TopComb.SemifreeCorollaries.isTrivialAlong_comp_homeomorph
/-- info: 'TopComb.SemifreeCorollaries.isTrivialAlong_comp_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.isTrivialAlong_comp_homeomorph

#check TopComb.SemifreeCorollaries.IsTrivialAlong.exists_eq
/-- info: 'TopComb.SemifreeCorollaries.IsTrivialAlong.exists_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.IsTrivialAlong.exists_eq

#check TopComb.SemifreeCorollaries.IsTrivialAlong.of_homotopic
/-- info: 'TopComb.SemifreeCorollaries.IsTrivialAlong.of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.IsTrivialAlong.of_homotopic

#check TopComb.SemifreeCorollaries.isTrivialAlong_sphere
/-- info: 'TopComb.SemifreeCorollaries.isTrivialAlong_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.isTrivialAlong_sphere

#check TopComb.SemifreeCorollaries.isTrivialAlong_sphereWedge
/-- info: 'TopComb.SemifreeCorollaries.isTrivialAlong_sphereWedge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.isTrivialAlong_sphereWedge

#check TopComb.SemifreeCorollaries.isTrivialAlong_of_homotopyEquiv
/-- info: 'TopComb.SemifreeCorollaries.isTrivialAlong_of_homotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.isTrivialAlong_of_homotopyEquiv

#check TopComb.SemifreeCorollaries.IsTrivialAlong.exists_coordinates
/-- info: 'TopComb.SemifreeCorollaries.IsTrivialAlong.exists_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.IsTrivialAlong.exists_coordinates

#check TopComb.SemifreeCorollaries.hasFraming_of_homotopyEquiv
/-- info: 'TopComb.SemifreeCorollaries.hasFraming_of_homotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.hasFraming_of_homotopyEquiv

#check TopComb.SemifreeCorollaries.smul_eq_of_homotopyEquiv
/-- info: 'TopComb.SemifreeCorollaries.smul_eq_of_homotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.smul_eq_of_homotopyEquiv

#check TopComb.SemifreeCorollaries.fact_finrank_euclideanSpace
/-- info: 'TopComb.SemifreeCorollaries.fact_finrank_euclideanSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.fact_finrank_euclideanSpace

#check TopComb.SemifreeCorollaries.hemisphereMap
/-- info: 'TopComb.SemifreeCorollaries.hemisphereMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.hemisphereMap

#check TopComb.SemifreeCorollaries.inner_hemisphereMap
/-- info: 'TopComb.SemifreeCorollaries.inner_hemisphereMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.inner_hemisphereMap

#check TopComb.SemifreeCorollaries.inner_hemisphereMap_nonpos_iff
/-- info: 'TopComb.SemifreeCorollaries.inner_hemisphereMap_nonpos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.inner_hemisphereMap_nonpos_iff

#check TopComb.SemifreeCorollaries.inner_hemisphereMap_eq_zero_iff
/-- info: 'TopComb.SemifreeCorollaries.inner_hemisphereMap_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.inner_hemisphereMap_eq_zero_iff

#check TopComb.SemifreeCorollaries.hemisphereMap_surjOn
/-- info: 'TopComb.SemifreeCorollaries.hemisphereMap_surjOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.hemisphereMap_surjOn

#check TopComb.SemifreeCorollaries.hemisphereMap_injective
/-- info: 'TopComb.SemifreeCorollaries.hemisphereMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.hemisphereMap_injective

#check TopComb.SemifreeCorollaries.contMDiff_hemisphereMap
/-- info: 'TopComb.SemifreeCorollaries.contMDiff_hemisphereMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.contMDiff_hemisphereMap

#check TopComb.SemifreeCorollaries.mfderiv_hemisphereMap_injective
/-- info: 'TopComb.SemifreeCorollaries.mfderiv_hemisphereMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.mfderiv_hemisphereMap_injective

#check TopComb.SemifreeCorollaries.exists_isTwistedSphere_of_sphere
/-- info: 'TopComb.SemifreeCorollaries.exists_isTwistedSphere_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.exists_isTwistedSphere_of_sphere

#check TopComb.SemifreeCorollaries.spherePoint
/-- info: 'TopComb.SemifreeCorollaries.spherePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.spherePoint

#check TopComb.SemifreeCorollaries.coe_spherePoint
/-- info: 'TopComb.SemifreeCorollaries.coe_spherePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.coe_spherePoint

#check TopComb.SemifreeCorollaries.norm_smul_spherePoint
/-- info: 'TopComb.SemifreeCorollaries.norm_smul_spherePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.norm_smul_spherePoint

#check TopComb.SemifreeCorollaries.norm_smul_sphere
/-- info: 'TopComb.SemifreeCorollaries.norm_smul_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.norm_smul_sphere

#check TopComb.SemifreeCorollaries.smul_sphere_ne_zero
/-- info: 'TopComb.SemifreeCorollaries.smul_sphere_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.smul_sphere_ne_zero

#check TopComb.SemifreeCorollaries.spherePoint_smul
/-- info: 'TopComb.SemifreeCorollaries.spherePoint_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.spherePoint_smul

#check TopComb.SemifreeCorollaries.contMDiffOn_spherePoint
/-- info: 'TopComb.SemifreeCorollaries.contMDiffOn_spherePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.contMDiffOn_spherePoint

#check TopComb.SemifreeCorollaries.radius_pos
/-- info: 'TopComb.SemifreeCorollaries.radius_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.radius_pos

#check TopComb.SemifreeCorollaries.euclideanDist_lt_iff
/-- info: 'TopComb.SemifreeCorollaries.euclideanDist_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.euclideanDist_lt_iff

#check TopComb.SemifreeCorollaries.euclideanCollar
/-- info: 'TopComb.SemifreeCorollaries.euclideanCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.euclideanCollar

#check TopComb.SemifreeCorollaries.mem_collarSet_euclideanCollar
/-- info: 'TopComb.SemifreeCorollaries.mem_collarSet_euclideanCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.mem_collarSet_euclideanCollar

#check TopComb.SemifreeCorollaries.isSmooth_euclideanCollar
/-- info: 'TopComb.SemifreeCorollaries.isSmooth_euclideanCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.isSmooth_euclideanCollar

#check TopComb.SemifreeCorollaries.coneSMul
/-- info: 'TopComb.SemifreeCorollaries.coneSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.coneSMul

#check TopComb.SemifreeCorollaries.norm_coneSMul
/-- info: 'TopComb.SemifreeCorollaries.norm_coneSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.norm_coneSMul

#check TopComb.SemifreeCorollaries.coneSMul_zero
/-- info: 'TopComb.SemifreeCorollaries.coneSMul_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.coneSMul_zero

#check TopComb.SemifreeCorollaries.coneSMul_ne_zero
/-- info: 'TopComb.SemifreeCorollaries.coneSMul_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.coneSMul_ne_zero

#check TopComb.SemifreeCorollaries.spherePoint_coneSMul
/-- info: 'TopComb.SemifreeCorollaries.spherePoint_coneSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.spherePoint_coneSMul

#check TopComb.SemifreeCorollaries.coneAction
/-- info: 'TopComb.SemifreeCorollaries.coneAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.coneAction

#check TopComb.SemifreeCorollaries.continuous_coneSMul
/-- info: 'TopComb.SemifreeCorollaries.continuous_coneSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.continuous_coneSMul

#check TopComb.SemifreeCorollaries.isEquivariant_euclideanCollar
/-- info: 'TopComb.SemifreeCorollaries.isEquivariant_euclideanCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.isEquivariant_euclideanCollar

#check TopComb.SemifreeCorollaries.continuousSMul_union
/-- info: 'TopComb.SemifreeCorollaries.continuousSMul_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.continuousSMul_union

#check TopComb.SemifreeCorollaries.exists_coneManifold
/-- info: 'TopComb.SemifreeCorollaries.exists_coneManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.exists_coneManifold

#check TopComb.SemifreeCorollaries.bijective_toAbs_of_contractible
/-- info: 'TopComb.SemifreeCorollaries.bijective_toAbs_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.bijective_toAbs_of_contractible

#check TopComb.SemifreeCorollaries.exists_cupIndex_eq
/-- info: 'TopComb.SemifreeCorollaries.exists_cupIndex_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.exists_cupIndex_eq

#check TopComb.SemifreeCorollaries.coneSMul_coe
/-- info: 'TopComb.SemifreeCorollaries.coneSMul_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.coneSMul_coe

#check TopComb.SemifreeCorollaries.exists_homeomorph_cone
/-- info: 'TopComb.SemifreeCorollaries.exists_homeomorph_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.exists_homeomorph_cone

#check TopComb.SemifreeCorollaries.exists_manifold_of_filling
/-- info: 'TopComb.SemifreeCorollaries.exists_manifold_of_filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.exists_manifold_of_filling

#check TopComb.SemifreeCorollaries.exists_orthogonal_family
/-- info: 'TopComb.SemifreeCorollaries.exists_orthogonal_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.exists_orthogonal_family

#check TopComb.SemifreeCorollaries.exists_manifold_without_smooth_actions
/-- info: 'TopComb.SemifreeCorollaries.exists_manifold_without_smooth_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeCorollaries.exists_manifold_without_smooth_actions
