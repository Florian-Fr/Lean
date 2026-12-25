module

import TopComb.TransformationGroups.InvolutionOrder.FillingCollar
import TopComb.TransformationGroups.InvolutionOrder.FillingDefining
import TopComb.TransformationGroups.InvolutionOrder.FillingFixedCohomology
import TopComb.TransformationGroups.InvolutionOrder.FillingFixedSet
import TopComb.TransformationGroups.InvolutionOrder.FillingLineField
import TopComb.TransformationGroups.InvolutionOrder.FillingPush
import TopComb.TransformationGroups.InvolutionOrder.FillingQuotient
import TopComb.TransformationGroups.InvolutionOrder.FillingRotation
import TopComb.TransformationGroups.InvolutionOrder.FillingTheorem

/-! # Axiom audit of the library: the ball as a filling of the fixed set at infinity

Prints the statements on the complex function with zero set the fixed set of a smooth involution of a
euclidean space, on the pushes of its pages, and on the pages of the fixed set at infinity, used for
Theorem VI.8.4 of Bredon's *Introduction to Compact Transformation Groups*, and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/InvolutionOrderFilling.lean`. -/

#check TopComb.planeLineProj
/-- info: 'TopComb.planeLineProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeLineProj

#check TopComb.planeLineProj_apply
/-- info: 'TopComb.planeLineProj_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeLineProj_apply

#check TopComb.planeLineProj_smul_self
/-- info: 'TopComb.planeLineProj_smul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeLineProj_smul_self

#check TopComb.planeLineProj_smul
/-- info: 'TopComb.planeLineProj_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeLineProj_smul

#check TopComb.continuousAt_planeLineProj
/-- info: 'TopComb.continuousAt_planeLineProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousAt_planeLineProj

#check TopComb.exists_lineSection
/-- info: 'TopComb.exists_lineSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lineSection

#check TopComb.exists_lineSection_eq_const
/-- info: 'TopComb.exists_lineSection_eq_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lineSection_eq_const

#check TopComb.exists_continuous_choice
/-- info: 'TopComb.exists_continuous_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuous_choice

#check TopComb.gramDet
/-- info: 'TopComb.gramDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramDet

#check TopComb.planeRot
/-- info: 'TopComb.planeRot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeRot

#check TopComb.planeRot_apply
/-- info: 'TopComb.planeRot_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeRot_apply

#check TopComb.gramDet_nonneg
/-- info: 'TopComb.gramDet_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramDet_nonneg

#check TopComb.planeRot_planeRot
/-- info: 'TopComb.planeRot_planeRot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeRot_planeRot

#check TopComb.planeRot_eq_or_eq_neg
/-- info: 'TopComb.planeRot_eq_or_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeRot_eq_or_eq_neg

#check TopComb.IsPlaneRot
/-- info: 'TopComb.IsPlaneRot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPlaneRot

#check TopComb.exists_eq_add_of_gramDet_ne_zero
/-- info: 'TopComb.exists_eq_add_of_gramDet_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_add_of_gramDet_ne_zero

#check TopComb.exists_gramDet_ne_zero
/-- info: 'TopComb.exists_gramDet_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_gramDet_ne_zero

#check TopComb.IsPlaneRot.apply_apply
/-- info: 'TopComb.IsPlaneRot.apply_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPlaneRot.apply_apply

#check TopComb.IsPlaneRot.eq_or_eq_neg
/-- info: 'TopComb.IsPlaneRot.eq_or_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPlaneRot.eq_or_eq_neg

#check TopComb.IsPlaneRot.ne_neg
/-- info: 'TopComb.IsPlaneRot.ne_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPlaneRot.ne_neg

#check TopComb.IsPlaneRot.exists_eq_add
/-- info: 'TopComb.IsPlaneRot.exists_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPlaneRot.exists_eq_add

#check TopComb.IsPlaneRot.neg
/-- info: 'TopComb.IsPlaneRot.neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPlaneRot.neg

#check TopComb.ContinuousAt.planeRot
/-- info: 'TopComb.ContinuousAt.planeRot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ContinuousAt.planeRot

#check TopComb.exists_complexification
/-- info: 'TopComb.exists_complexification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_complexification

#check TopComb.holPart
/-- info: 'TopComb.holPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.holPart

#check TopComb.holPart_apply
/-- info: 'TopComb.holPart_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.holPart_apply

#check TopComb.holPart_add
/-- info: 'TopComb.holPart_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.holPart_add

#check TopComb.continuous_holPart
/-- info: 'TopComb.continuous_holPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_holPart

#check TopComb.exists_quotient
/-- info: 'TopComb.exists_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_quotient

#check TopComb.exists_contDiff_of_quotient
/-- info: 'TopComb.exists_contDiff_of_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_contDiff_of_quotient

#check TopComb.fderiv_apply_eq_zero_of_norm_le
/-- info: 'TopComb.fderiv_apply_eq_zero_of_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fderiv_apply_eq_zero_of_norm_le

#check TopComb.fderiv_apply_eq_self_of_submersion
/-- info: 'TopComb.fderiv_apply_eq_self_of_submersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fderiv_apply_eq_self_of_submersion

#check TopComb.exists_linearizing_inverse
/-- info: 'TopComb.exists_linearizing_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_linearizing_inverse

#check TopComb.fderiv_apply_eq_zero_of_fixed
/-- info: 'TopComb.fderiv_apply_eq_zero_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fderiv_apply_eq_zero_of_fixed

#check TopComb.eventually_exists_fderiv_near
/-- info: 'TopComb.eventually_exists_fderiv_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_exists_fderiv_near

#check TopComb.fixedSpace
/-- info: 'TopComb.fixedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedSpace

#check TopComb.mem_fixedSpace
/-- info: 'TopComb.mem_fixedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedSpace

#check TopComb.finrank_fixedSpace_eq
/-- info: 'TopComb.finrank_fixedSpace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_fixedSpace_eq

#check TopComb.exists_rotation_field
/-- info: 'TopComb.exists_rotation_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rotation_field

#check TopComb.finrank_fixedSpace_add_two
/-- info: 'TopComb.finrank_fixedSpace_add_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_fixedSpace_add_two

#check TopComb.exists_vector_defining_function
/-- info: 'TopComb.exists_vector_defining_function' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_vector_defining_function

#check TopComb.exists_defining_function
/-- info: 'TopComb.exists_defining_function' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_defining_function

#check TopComb.HasFlatChart
/-- info: 'TopComb.HasFlatChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasFlatChart

#check TopComb.hasFlatChart_of_hasStrictFDerivAt
/-- info: 'TopComb.hasFlatChart_of_hasStrictFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasFlatChart_of_hasStrictFDerivAt

#check TopComb.HasFlatChart.of_comp
/-- info: 'TopComb.HasFlatChart.of_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasFlatChart.of_comp

#check TopComb.IsPush
/-- info: 'TopComb.IsPush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPush

#check TopComb.IsPush.fst
/-- info: 'TopComb.IsPush.fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPush.fst

#check TopComb.IsPush.comp
/-- info: 'TopComb.IsPush.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPush.comp

#check TopComb.HasFlatChart.exists_isPush
/-- info: 'TopComb.HasFlatChart.exists_isPush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasFlatChart.exists_isPush

#check TopComb.exists_isPush
/-- info: 'TopComb.exists_isPush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isPush

#check TopComb.PhasedSpace.IsGivenBy
/-- info: 'TopComb.PhasedSpace.IsGivenBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedSpace.IsGivenBy

#check TopComb.phasedSpaceOf
/-- info: 'TopComb.phasedSpaceOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.phasedSpaceOf

#check TopComb.isGivenBy_phasedSpaceOf
/-- info: 'TopComb.isGivenBy_phasedSpaceOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGivenBy_phasedSpaceOf

#check TopComb.PhasedSpace.IsGivenBy.phase_eq
/-- info: 'TopComb.PhasedSpace.IsGivenBy.phase_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedSpace.IsGivenBy.phase_eq

#check TopComb.PhasedSpace.IsGivenBy.mem_page_iff
/-- info: 'TopComb.PhasedSpace.IsGivenBy.mem_page_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedSpace.IsGivenBy.mem_page_iff

#check TopComb.PhasedSpace.IsGivenBy.isPhasedMap
/-- info: 'TopComb.PhasedSpace.IsGivenBy.isPhasedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedSpace.IsGivenBy.isPhasedMap

#check TopComb.PhasedCollar.exists_glue
/-- info: 'TopComb.PhasedCollar.exists_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedCollar.exists_glue

#check TopComb.CollarBall
/-- info: 'TopComb.CollarBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollarBall

#check TopComb.norm_smul_usph
/-- info: 'TopComb.norm_smul_usph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_smul_usph

#check TopComb.collar_radius_pos
/-- info: 'TopComb.collar_radius_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collar_radius_pos

#check TopComb.coneCollarMap
/-- info: 'TopComb.coneCollarMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneCollarMap

#check TopComb.coe_coneCollarMap
/-- info: 'TopComb.coe_coneCollarMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_coneCollarMap

#check TopComb.norm_coneCollarMap
/-- info: 'TopComb.norm_coneCollarMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_coneCollarMap

#check TopComb.injective_coneCollarMap
/-- info: 'TopComb.injective_coneCollarMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_coneCollarMap

#check TopComb.exists_coneCollarMap_eq
/-- info: 'TopComb.exists_coneCollarMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coneCollarMap_eq

#check TopComb.isOpen_coneCollarMap_image
/-- info: 'TopComb.isOpen_coneCollarMap_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_coneCollarMap_image

#check TopComb.coneCollar
/-- info: 'TopComb.coneCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneCollar

#check TopComb.mem_coneCollar_boundary_iff
/-- info: 'TopComb.mem_coneCollar_boundary_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_coneCollar_boundary_iff

#check TopComb.norm_le_of_mem_coneCollar_core
/-- info: 'TopComb.norm_le_of_mem_coneCollar_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_le_of_mem_coneCollar_core

#check TopComb.coneCollar_exists_push
/-- info: 'TopComb.coneCollar_exists_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneCollar_exists_push

#check TopComb.isENR_fixed_euclidean
/-- info: 'TopComb.isENR_fixed_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isENR_fixed_euclidean

#check TopComb.subsingleton_cohomology_retract_fixed
/-- info: 'TopComb.subsingleton_cohomology_retract_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_cohomology_retract_fixed

#check TopComb.hasFlatChart_of_mfderiv
/-- info: 'TopComb.hasFlatChart_of_mfderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasFlatChart_of_mfderiv

#check TopComb.exists_cone_function
/-- info: 'TopComb.exists_cone_function' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cone_function

#check TopComb.exists_orientation_interior_coneCollar
/-- info: 'TopComb.exists_orientation_interior_coneCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orientation_interior_coneCollar

#check TopComb.subsingleton_cohomology_binding
/-- info: 'TopComb.subsingleton_cohomology_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_cohomology_binding

#check TopComb.subsingleton_page_of_involution
/-- info: 'TopComb.subsingleton_page_of_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_page_of_involution
