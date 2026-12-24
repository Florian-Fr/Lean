module

import TopComb.TransformationGroups.SelfEquivalenceBasic
import TopComb.TransformationGroups.SelfEquivalencePaste
import TopComb.TransformationGroups.SelfEquivalenceCollar
import TopComb.TransformationGroups.SelfEquivalenceRel
import TopComb.TransformationGroups.SelfEquivalenceTube
import TopComb.TransformationGroups.SelfEquivalenceTransport
import TopComb.TransformationGroups.SelfEquivalenceTheorem
import TopComb.TransformationGroups.SelfEquivalenceTrivial
import TopComb.TransformationGroups.SelfEquivalenceContractible

/-! # Axiom audit of the library: self-equivalences of `G`-spaces over `X`

Prints the results of the modules `TopComb.TransformationGroups.SelfEquivalence*`
(`π₀Homeo_X^G(Y)`, the automorphisms of `P` carrying `f(Q)` into itself, Theorem V.7.1,
Proposition V.7.2 and Corollary V.7.3 of Bredon's *Introduction to Compact Transformation Groups*
with the lemmas used for them), and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/SelfEquivalence.lean`. -/

/-! ## `SelfEquivalenceBasic` -/

#check TopComb.SpaceOver.IsSelfEquivalence
/-- info: 'TopComb.SpaceOver.IsSelfEquivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.IsSelfEquivalence

#check TopComb.SpaceOver.SelfEquivalence
/-- info: 'TopComb.SpaceOver.SelfEquivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.SelfEquivalence

#check TopComb.SpaceOver.selfEquivalenceSetoid
/-- info: 'TopComb.SpaceOver.selfEquivalenceSetoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.selfEquivalenceSetoid

#check TopComb.SpaceOver.SelfEquivalenceClasses
/-- info: 'TopComb.SpaceOver.SelfEquivalenceClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.SelfEquivalenceClasses

#check TopComb.SpaceOver.isSelfEquivalence_iff
/-- info: 'TopComb.SpaceOver.isSelfEquivalence_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.isSelfEquivalence_iff

#check TopComb.IsReductionAut
/-- info: 'TopComb.IsReductionAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsReductionAut

#check TopComb.ReductionAut
/-- info: 'TopComb.ReductionAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReductionAut

#check TopComb.reductionAutSetoid
/-- info: 'TopComb.reductionAutSetoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionAutSetoid

#check TopComb.ReductionAutClasses
/-- info: 'TopComb.ReductionAutClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReductionAutClasses

#check TopComb.IsReductionAut.smul
/-- info: 'TopComb.IsReductionAut.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsReductionAut.smul

#check TopComb.IsReductionAut.proj
/-- info: 'TopComb.IsReductionAut.proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsReductionAut.proj

#check TopComb.injective_of_reduction
/-- info: 'TopComb.injective_of_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_of_reduction

#check TopComb.mem_translationDomain_reductionAut
/-- info: 'TopComb.mem_translationDomain_reductionAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_translationDomain_reductionAut

#check TopComb.reductionAutElt
/-- info: 'TopComb.reductionAutElt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionAutElt

#check TopComb.reductionAutElt_smul
/-- info: 'TopComb.reductionAutElt_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionAutElt_smul

#check TopComb.continuous_reductionAutElt
/-- info: 'TopComb.continuous_reductionAutElt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_reductionAutElt

#check TopComb.reductionAutElt_mem
/-- info: 'TopComb.reductionAutElt_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionAutElt_mem

#check TopComb.reductionAutFun
/-- info: 'TopComb.reductionAutFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionAutFun

#check TopComb.apply_reductionAutFun
/-- info: 'TopComb.apply_reductionAutFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apply_reductionAutFun

#check TopComb.proj_reductionAutFun
/-- info: 'TopComb.proj_reductionAutFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_reductionAutFun

#check TopComb.reductionAutFun_smul
/-- info: 'TopComb.reductionAutFun_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionAutFun_smul

#check TopComb.continuousSMul_balancedProductLeft
/-- info: 'TopComb.continuousSMul_balancedProductLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_balancedProductLeft

#check TopComb.SecondClassAut
/-- info: 'TopComb.SecondClassAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SecondClassAut

#check TopComb.pP_reduction
/-- info: 'TopComb.pP_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pP_reduction

#check TopComb.continuous_coe_reduction
/-- info: 'TopComb.continuous_coe_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_coe_reduction

#check TopComb.coe_reduction_smul
/-- info: 'TopComb.coe_reduction_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_reduction_smul

#check TopComb.secondClassAutQ
/-- info: 'TopComb.secondClassAutQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassAutQ

#check TopComb.apply_secondClassAutQ
/-- info: 'TopComb.apply_secondClassAutQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apply_secondClassAutQ

#check TopComb.secondClassAutQ_smul
/-- info: 'TopComb.secondClassAutQ_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassAutQ_smul

#check TopComb.proj_secondClassAutQ
/-- info: 'TopComb.proj_secondClassAutQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_secondClassAutQ

#check TopComb.regularPartAutMap
/-- info: 'TopComb.regularPartAutMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularPartAutMap

#check TopComb.regularPartAutMap_mk
/-- info: 'TopComb.regularPartAutMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularPartAutMap_mk

#check TopComb.regularSpaceOver_proj_regularPartAutMap
/-- info: 'TopComb.regularSpaceOver_proj_regularPartAutMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularSpaceOver_proj_regularPartAutMap

#check TopComb.singularAutMap
/-- info: 'TopComb.singularAutMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularAutMap

#check TopComb.singularAutMap_mk
/-- info: 'TopComb.singularAutMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularAutMap_mk

#check TopComb.secondClassPsi_regularPartAutMap
/-- info: 'TopComb.secondClassPsi_regularPartAutMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassPsi_regularPartAutMap

#check TopComb.secondClassAutMap
/-- info: 'TopComb.secondClassAutMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassAutMap

#check TopComb.secondClassAutMap_inlMap
/-- info: 'TopComb.secondClassAutMap_inlMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassAutMap_inlMap

#check TopComb.proj_secondClassAutMap
/-- info: 'TopComb.proj_secondClassAutMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_secondClassAutMap

#check TopComb.t2Space_secondClassSpace_of_t2Space
/-- info: 'TopComb.t2Space_secondClassSpace_of_t2Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_secondClassSpace_of_t2Space

#check TopComb.continuousSMul_secondClassSpace_of_t2Space
/-- info: 'TopComb.continuousSMul_secondClassSpace_of_t2Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_secondClassSpace_of_t2Space

#check TopComb.secondClassSelfEquiv
/-- info: 'TopComb.secondClassSelfEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassSelfEquiv

#check TopComb.coe_secondClassSelfEquiv
/-- info: 'TopComb.coe_secondClassSelfEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_secondClassSelfEquiv

/-! ## `SelfEquivalencePaste` -/

#check TopComb.balancedParamMap
/-- info: 'TopComb.balancedParamMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedParamMap

#check TopComb.balancedParamMap_mk
/-- info: 'TopComb.balancedParamMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedParamMap_mk

#check TopComb.continuous_balancedParamMap
/-- info: 'TopComb.continuous_balancedParamMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_balancedParamMap

#check TopComb.eq_of_normalizerQuotient_mk_eq
/-- info: 'TopComb.eq_of_normalizerQuotient_mk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_normalizerQuotient_mk_eq

#check TopComb.topPartMap_regularPartAutMap_secondClassTopHomeomorph
/-- info: 'TopComb.topPartMap_regularPartAutMap_secondClassTopHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topPartMap_regularPartAutMap_secondClassTopHomeomorph

#check TopComb.coe_secondClassTubeHomeomorph_mkCyl_zero
/-- info: 'TopComb.coe_secondClassTubeHomeomorph_mkCyl_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_secondClassTubeHomeomorph_mkCyl_zero

#check TopComb.secondClassAutMap_tube
/-- info: 'TopComb.secondClassAutMap_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassAutMap_tube

#check TopComb.mem_range_inlMap_or_mem_tube
/-- info: 'TopComb.mem_range_inlMap_or_mem_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_inlMap_or_mem_tube

#check TopComb.secondClassSpace_ext
/-- info: 'TopComb.secondClassSpace_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassSpace_ext

#check TopComb.continuous_secondClassSpace_of_parts
/-- info: 'TopComb.continuous_secondClassSpace_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_secondClassSpace_of_parts

#check TopComb.secondClassAutMap_injective
/-- info: 'TopComb.secondClassAutMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassAutMap_injective

#check TopComb.continuous_secondClassAutQ_param
/-- info: 'TopComb.continuous_secondClassAutQ_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_secondClassAutQ_param

#check TopComb.balancedProj_eq_regularSpaceOver_proj
/-- info: 'TopComb.balancedProj_eq_regularSpaceOver_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProj_eq_regularSpaceOver_proj

#check TopComb.secondClassSelfEquiv_rel_of_rel
/-- info: 'TopComb.secondClassSelfEquiv_rel_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassSelfEquiv_rel_of_rel

#check TopComb.exists_regularPart_homotopy
/-- info: 'TopComb.exists_regularPart_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_regularPart_homotopy

#check TopComb.exists_secondClassAut_of_homotopy
/-- info: 'TopComb.exists_secondClassAut_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_secondClassAut_of_homotopy

/-! ## `SelfEquivalenceCollar` -/

#check TopComb.collarExtend
/-- info: 'TopComb.collarExtend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarExtend

#check TopComb.collarExtend_apply
/-- info: 'TopComb.collarExtend_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarExtend_apply

#check TopComb.continuous_collarExtend
/-- info: 'TopComb.continuous_collarExtend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_collarExtend

#check TopComb.collarExtend_zero_right
/-- info: 'TopComb.collarExtend_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarExtend_zero_right

#check TopComb.collarExtend_zero_left
/-- info: 'TopComb.collarExtend_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarExtend_zero_left

#check TopComb.collarExtend_one_left
/-- info: 'TopComb.collarExtend_one_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarExtend_one_left

#check TopComb.one_add_mem_Icc
/-- info: 'TopComb.one_add_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_add_mem_Icc

#check TopComb.upperCollar
/-- info: 'TopComb.upperCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.upperCollar

#check TopComb.upperCollar_apply
/-- info: 'TopComb.upperCollar_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.upperCollar_apply

#check TopComb.isEmbedding_upperCollar
/-- info: 'TopComb.isEmbedding_upperCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmbedding_upperCollar

#check TopComb.range_upperCollar
/-- info: 'TopComb.range_upperCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_upperCollar

#check TopComb.isClosed_range_upperCollar
/-- info: 'TopComb.isClosed_range_upperCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_range_upperCollar

#check TopComb.eq_zero_of_upperCollar_mem_range_onI
/-- info: 'TopComb.eq_zero_of_upperCollar_mem_range_onI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_upperCollar_mem_range_onI

#check TopComb.eq_one_of_upperCollar_notMem
/-- info: 'TopComb.eq_one_of_upperCollar_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_one_of_upperCollar_notMem

#check TopComb.upperCollar_zero
/-- info: 'TopComb.upperCollar_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.upperCollar_zero

#check TopComb.upperCollar_ne_onI_zero
/-- info: 'TopComb.upperCollar_ne_onI_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.upperCollar_ne_onI_zero

#check TopComb.range_onI_subset_image_lt
/-- info: 'TopComb.range_onI_subset_image_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_onI_subset_image_lt

#check TopComb.mem_range_onI_or_upperCollar
/-- info: 'TopComb.mem_range_onI_or_upperCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_onI_or_upperCollar

#check TopComb.continuousOn_prod_univ_of_homeomorph
/-- info: 'TopComb.continuousOn_prod_univ_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_prod_univ_of_homeomorph

#check TopComb.exists_collarHomotopy
/-- info: 'TopComb.exists_collarHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_collarHomotopy

#check TopComb.coe_secondClassTubeHomeomorph_smul
/-- info: 'TopComb.coe_secondClassTubeHomeomorph_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_secondClassTubeHomeomorph_smul

#check TopComb.exists_secondClassCollarHomotopy
/-- info: 'TopComb.exists_secondClassCollarHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_secondClassCollarHomotopy

/-! ## `SelfEquivalenceRel` -/

#check TopComb.exists_equivariantHomotopy_mem_subgroup_rel
/-- info: 'TopComb.exists_equivariantHomotopy_mem_subgroup_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantHomotopy_mem_subgroup_rel

/-! ## `SelfEquivalenceTube` -/

#check TopComb.familyParamFun
/-- info: 'TopComb.familyParamFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyParamFun

#check TopComb.mk_familyParam_eq_of_smul
/-- info: 'TopComb.mk_familyParam_eq_of_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_familyParam_eq_of_smul

#check TopComb.familyParamFun_mk
/-- info: 'TopComb.familyParamFun_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyParamFun_mk

#check TopComb.continuous_familyParamFun
/-- info: 'TopComb.continuous_familyParamFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_familyParamFun

#check TopComb.familyParam
/-- info: 'TopComb.familyParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyParam

#check TopComb.familyParam_mk
/-- info: 'TopComb.familyParam_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyParam_mk

#check TopComb.exists_fibrewiseHomotopy
/-- info: 'TopComb.exists_fibrewiseHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fibrewiseHomotopy

#check TopComb.exists_fibrewiseHomotopy_rel
/-- info: 'TopComb.exists_fibrewiseHomotopy_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fibrewiseHomotopy_rel

#check TopComb.isGroupEquivalence_top_of_bijective
/-- info: 'TopComb.isGroupEquivalence_top_of_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGroupEquivalence_top_of_bijective

/-! ## `SelfEquivalenceTransport` -/

#check TopComb.exists_rangeDeformation
/-- info: 'TopComb.exists_rangeDeformation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rangeDeformation

#check TopComb.exists_rangeDeformation_rel
/-- info: 'TopComb.exists_rangeDeformation_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rangeDeformation_rel

#check TopComb.smul_and_height_of_fibrewise
/-- info: 'TopComb.smul_and_height_of_fibrewise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_and_height_of_fibrewise

#check TopComb.rangeAction
/-- info: 'TopComb.rangeAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rangeAction

#check TopComb.hasEquivariantCharts_rangeAction
/-- info: 'TopComb.hasEquivariantCharts_rangeAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEquivariantCharts_rangeAction

#check TopComb.transportTube
/-- info: 'TopComb.transportTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transportTube

#check TopComb.transportTube_mk
/-- info: 'TopComb.transportTube_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transportTube_mk

#check TopComb.transportTube_symm_mk
/-- info: 'TopComb.transportTube_symm_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transportTube_symm_mk

#check TopComb.transportTube_smul
/-- info: 'TopComb.transportTube_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transportTube_smul

#check TopComb.transportTube_symm_smul
/-- info: 'TopComb.transportTube_symm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transportTube_symm_smul

#check TopComb.balancedProj_transportTube
/-- info: 'TopComb.balancedProj_transportTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProj_transportTube

#check TopComb.transportFamily
/-- info: 'TopComb.transportFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transportFamily

#check TopComb.transportFamilySymm
/-- info: 'TopComb.transportFamilySymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transportFamilySymm

#check TopComb.transportFamilySymm_mk
/-- info: 'TopComb.transportFamilySymm_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transportFamilySymm_mk

#check TopComb.transportFamilySymm_transportFamily
/-- info: 'TopComb.transportFamilySymm_transportFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transportFamilySymm_transportFamily

#check TopComb.balancedProj_transportFamily
/-- info: 'TopComb.balancedProj_transportFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProj_transportFamily

#check TopComb.bijective_transportFamily
/-- info: 'TopComb.bijective_transportFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_transportFamily

#check TopComb.transportFamily_smul
/-- info: 'TopComb.transportFamily_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transportFamily_smul

#check TopComb.transportFamily_height
/-- info: 'TopComb.transportFamily_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transportFamily_height

#check TopComb.transportFamily_mk
/-- info: 'TopComb.transportFamily_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transportFamily_mk

#check TopComb.exists_tubeDeformation
/-- info: 'TopComb.exists_tubeDeformation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tubeDeformation

#check TopComb.exists_tubeDeformation_rel
/-- info: 'TopComb.exists_tubeDeformation_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tubeDeformation_rel

/-! ## `SelfEquivalenceTheorem` -/

#check TopComb.SpaceOver.IsSelfEquivalence.bijective
/-- info: 'TopComb.SpaceOver.IsSelfEquivalence.bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.IsSelfEquivalence.bijective

#check TopComb.proj_secondClassTubeHomeomorph_mk
/-- info: 'TopComb.proj_secondClassTubeHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_secondClassTubeHomeomorph_mk

#check TopComb.proj_secondClassTubeHomeomorph_mk_eq_iff
/-- info: 'TopComb.proj_secondClassTubeHomeomorph_mk_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_secondClassTubeHomeomorph_mk_eq_iff

#check TopComb.proj_secondClassTubeHomeomorph_of_fibrewise
/-- info: 'TopComb.proj_secondClassTubeHomeomorph_of_fibrewise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_secondClassTubeHomeomorph_of_fibrewise

#check TopComb.mem_tube_of_proj
/-- info: 'TopComb.mem_tube_of_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_tube_of_proj

#check TopComb.tubeRestrict
/-- info: 'TopComb.tubeRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tubeRestrict

#check TopComb.coe_tubeRestrict
/-- info: 'TopComb.coe_tubeRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_tubeRestrict

#check TopComb.injective_coe_secondClassTubeHomeomorph
/-- info: 'TopComb.injective_coe_secondClassTubeHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_coe_secondClassTubeHomeomorph

#check TopComb.tubeRestrict_mk_eq
/-- info: 'TopComb.tubeRestrict_mk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tubeRestrict_mk_eq

#check TopComb.balancedProj_tubeRestrict
/-- info: 'TopComb.balancedProj_tubeRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProj_tubeRestrict

#check TopComb.tubeRestrict_smul
/-- info: 'TopComb.tubeRestrict_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tubeRestrict_smul

#check TopComb.bijective_tubeRestrict
/-- info: 'TopComb.bijective_tubeRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_tubeRestrict

#check TopComb.exists_secondClassSelfEquiv_rel
/-- info: 'TopComb.exists_secondClassSelfEquiv_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_secondClassSelfEquiv_rel

#check TopComb.exists_secondClassAut_of_edge
/-- info: 'TopComb.exists_secondClassAut_of_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_secondClassAut_of_edge

#check TopComb.secondClassAut_rel_of_selfEquiv_rel
/-- info: 'TopComb.secondClassAut_rel_of_selfEquiv_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassAut_rel_of_selfEquiv_rel

#check TopComb.secondClassSelfEquivClasses
/-- info: 'TopComb.secondClassSelfEquivClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassSelfEquivClasses

#check TopComb.secondClassSelfEquivClasses_mk
/-- info: 'TopComb.secondClassSelfEquivClasses_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassSelfEquivClasses_mk

#check TopComb.bijective_secondClassSelfEquivClasses
/-- info: 'TopComb.bijective_secondClassSelfEquivClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_secondClassSelfEquivClasses

/-! ## `SelfEquivalenceTrivial` -/

#check TopComb.exists_reduction_eq
/-- info: 'TopComb.exists_reduction_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_reduction_eq

#check TopComb.preserves_reduction_iff
/-- info: 'TopComb.preserves_reduction_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.preserves_reduction_iff

#check TopComb.pairAut
/-- info: 'TopComb.pairAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairAut

#check TopComb.pairAut_apply_e
/-- info: 'TopComb.pairAut_apply_e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairAut_apply_e

#check TopComb.pairAut_smul
/-- info: 'TopComb.pairAut_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairAut_smul

#check TopComb.pP_pairAut
/-- info: 'TopComb.pP_pairAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pP_pairAut

#check TopComb.pairAut_pairAut_inv
/-- info: 'TopComb.pairAut_pairAut_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairAut_pairAut_inv

#check TopComb.pairAut_inv_pairAut
/-- info: 'TopComb.pairAut_inv_pairAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairAut_inv_pairAut

#check TopComb.isReductionAut_pairAut
/-- info: 'TopComb.isReductionAut_pairAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isReductionAut_pairAut

#check TopComb.pairSecondClassAut
/-- info: 'TopComb.pairSecondClassAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairSecondClassAut

#check TopComb.mapsTo_autPair
/-- info: 'TopComb.mapsTo_autPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapsTo_autPair

#check TopComb.autPair
/-- info: 'TopComb.autPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.autPair

#check TopComb.e_symm_snd
/-- info: 'TopComb.e_symm_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.e_symm_snd

#check TopComb.pairAut_autPair
/-- info: 'TopComb.pairAut_autPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairAut_autPair

#check TopComb.autPair_pairSecondClassAut
/-- info: 'TopComb.autPair_pairSecondClassAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.autPair_pairSecondClassAut

#check TopComb.pairSecondClassAut_autPair
/-- info: 'TopComb.pairSecondClassAut_autPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairSecondClassAut_autPair

#check TopComb.pairSecondClassAut_rel
/-- info: 'TopComb.pairSecondClassAut_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairSecondClassAut_rel

#check TopComb.autPair_rel
/-- info: 'TopComb.autPair_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.autPair_rel

#check TopComb.pairClassesEquiv
/-- info: 'TopComb.pairClassesEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairClassesEquiv

#check TopComb.exists_pairClasses_equiv_selfEquivalenceClasses
/-- info: 'TopComb.exists_pairClasses_equiv_selfEquivalenceClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pairClasses_equiv_selfEquivalenceClasses

/-! ## `SelfEquivalenceContractible` -/

#check TopComb.SpaceOver.equivConjMap
/-- info: 'TopComb.SpaceOver.equivConjMap' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.equivConjMap

#check TopComb.SpaceOver.equivConjMap_apply
/-- info: 'TopComb.SpaceOver.equivConjMap_apply' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.equivConjMap_apply

#check TopComb.SpaceOver.isSelfEquivalence_equivConjMap
/-- info: 'TopComb.SpaceOver.isSelfEquivalence_equivConjMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.isSelfEquivalence_equivConjMap

#check TopComb.SpaceOver.selfEquivalenceConj
/-- info: 'TopComb.SpaceOver.selfEquivalenceConj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.selfEquivalenceConj

#check TopComb.SpaceOver.selfEquivalenceConj_apply
/-- info: 'TopComb.SpaceOver.selfEquivalenceConj_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.selfEquivalenceConj_apply

#check TopComb.SpaceOver.selfEquivalenceConj_rel
/-- info: 'TopComb.SpaceOver.selfEquivalenceConj_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.selfEquivalenceConj_rel

#check TopComb.SpaceOver.selfEquivalenceClassesCongr
/-- info: 'TopComb.SpaceOver.selfEquivalenceClassesCongr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.selfEquivalenceClassesCongr

#check TopComb.constantCosetMap
/-- info: 'TopComb.constantCosetMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.constantCosetMap

#check TopComb.exists_isReduction_constant
/-- info: 'TopComb.exists_isReduction_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isReduction_constant

#check TopComb.exists_pairClasses_equiv_selfEquivalenceClasses_of_contractible
/-- info: 'TopComb.exists_pairClasses_equiv_selfEquivalenceClasses_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pairClasses_equiv_selfEquivalenceClasses_of_contractible
