module

import TopComb.TransformationGroups.BrieskornRoundSphere
import TopComb.TransformationGroups.BrieskornTransfer
import TopComb.TransformationGroups.BrieskornVariety
import TopComb.TransformationGroups.BrieskornOrthogonal
import TopComb.TransformationGroups.OrthogonalSpaceOver
import TopComb.TransformationGroups.OrthogonalSpaceFixed

/-! # Axiom audit of the library: Brieskorn varieties and `O(n)`-spaces

Prints the results on Brieskorn varieties, the orbits of `O(n)` on `ℂⁿ`, `G`-spaces over a space
with an orbit structure, and fixed point sets of `O(n)`-spaces with three orbit types (Sections
V.9–V.11 of Bredon's *Introduction to Compact Transformation Groups*) and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/Brieskorn.lean`. -/

#check TopComb.Cech.cohomologySingletonZeroEquiv
/-- info: 'TopComb.Cech.cohomologySingletonZeroEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologySingletonZeroEquiv

#check TopComb.Cech.isIntCohomologySphere_of_relPoint
/-- info: 'TopComb.Cech.isIntCohomologySphere_of_relPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIntCohomologySphere_of_relPoint

#check TopComb.Cech.isIntCohomologySphere_onePoint
/-- info: 'TopComb.Cech.isIntCohomologySphere_onePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIntCohomologySphere_onePoint

#check TopComb.Cech.isIntCohomologySphere_sphere
/-- info: 'TopComb.Cech.isIntCohomologySphere_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIntCohomologySphere_sphere

#check TopComb.Cech.linearEquivInt_of_injective
/-- info: 'TopComb.Cech.linearEquivInt_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.linearEquivInt_of_injective

#check TopComb.Cech.smul_emptySet_subset
/-- info: 'TopComb.Cech.smul_emptySet_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smul_emptySet_subset

#check TopComb.Cech.smulCohomologyMap_eq_id_of_homotopic
/-- info: 'TopComb.Cech.smulCohomologyMap_eq_id_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smulCohomologyMap_eq_id_of_homotopic

#check TopComb.Cech.mem_invariants_of_homotopic
/-- info: 'TopComb.Cech.mem_invariants_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_invariants_of_homotopic

#check TopComb.Cech.quotientProj_transfer_eq
/-- info: 'TopComb.Cech.quotientProj_transfer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotientProj_transfer_eq

#check TopComb.Cech.card_smul_eq_zero_of_subsingleton
/-- info: 'TopComb.Cech.card_smul_eq_zero_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.card_smul_eq_zero_of_subsingleton

#check TopComb.Cech.eq_zero_of_coprime_smul
/-- info: 'TopComb.Cech.eq_zero_of_coprime_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_coprime_smul

#check TopComb.Cech.eq_zero_of_smul_eq_zero_of_equiv
/-- info: 'TopComb.Cech.eq_zero_of_smul_eq_zero_of_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_smul_eq_zero_of_equiv

#check TopComb.Cech.isIntCohomologySphere_of_coprime
/-- info: 'TopComb.Cech.isIntCohomologySphere_of_coprime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIntCohomologySphere_of_coprime

#check TopComb.wscale_apply
/-- info: 'TopComb.wscale_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wscale_apply

#check TopComb.wscale_wscale
/-- info: 'TopComb.wscale_wscale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wscale_wscale

#check TopComb.wscale_one
/-- info: 'TopComb.wscale_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wscale_one

#check TopComb.wscale_zero
/-- info: 'TopComb.wscale_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wscale_zero

#check TopComb.wscale_zero_left
/-- info: 'TopComb.wscale_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wscale_zero_left

#check TopComb.norm_sq_wscale
/-- info: 'TopComb.norm_sq_wscale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sq_wscale

#check TopComb.continuous_wscale
/-- info: 'TopComb.continuous_wscale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_wscale

#check TopComb.continuous_wscale_right
/-- info: 'TopComb.continuous_wscale_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_wscale_right

#check TopComb.continuous_wscale_left
/-- info: 'TopComb.continuous_wscale_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_wscale_left

#check TopComb.exists_ne_zero_apply
/-- info: 'TopComb.exists_ne_zero_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_ne_zero_apply

#check TopComb.norm_wscale_lt
/-- info: 'TopComb.norm_wscale_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_wscale_lt

#check TopComb.norm_wscale_le
/-- info: 'TopComb.norm_wscale_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_wscale_le

#check TopComb.exists_norm_wscale_eq_one
/-- info: 'TopComb.exists_norm_wscale_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_norm_wscale_eq_one

#check TopComb.normTime_spec
/-- info: 'TopComb.normTime_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normTime_spec

#check TopComb.normTime_pos
/-- info: 'TopComb.normTime_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normTime_pos

#check TopComb.normTime_eq
/-- info: 'TopComb.normTime_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normTime_eq

#check TopComb.normTime_wscale
/-- info: 'TopComb.normTime_wscale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normTime_wscale

#check TopComb.normTime_of_norm_eq_one
/-- info: 'TopComb.normTime_of_norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normTime_of_norm_eq_one

#check TopComb.continuousAt_normTime
/-- info: 'TopComb.continuousAt_normTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousAt_normTime

#check TopComb.Brieskorn.mul_weight
/-- info: 'TopComb.Brieskorn.mul_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.mul_weight

#check TopComb.Brieskorn.weight_ne_zero
/-- info: 'TopComb.Brieskorn.weight_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.weight_ne_zero

#check TopComb.Brieskorn.dvd_weight
/-- info: 'TopComb.Brieskorn.dvd_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.dvd_weight

#check TopComb.Brieskorn.coprime_weight
/-- info: 'TopComb.Brieskorn.coprime_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.coprime_weight

#check TopComb.Brieskorn.norm_eq_one
/-- info: 'TopComb.Brieskorn.norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.norm_eq_one

#check TopComb.Brieskorn.sum_pow_eq_zero
/-- info: 'TopComb.Brieskorn.sum_pow_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.sum_pow_eq_zero

#check TopComb.Brieskorn.isClosed_brieskornSet
/-- info: 'TopComb.Brieskorn.isClosed_brieskornSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.isClosed_brieskornSet

#check TopComb.Brieskorn.CoordRoots.val_pow
/-- info: 'TopComb.Brieskorn.CoordRoots.val_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.CoordRoots.val_pow

#check TopComb.Brieskorn.CoordRoots.val_mul
/-- info: 'TopComb.Brieskorn.CoordRoots.val_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.CoordRoots.val_mul

#check TopComb.Brieskorn.CoordRoots.val_one
/-- info: 'TopComb.Brieskorn.CoordRoots.val_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.CoordRoots.val_one

#check TopComb.Brieskorn.CoordRoots.norm_val
/-- info: 'TopComb.Brieskorn.CoordRoots.norm_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.CoordRoots.norm_val

#check TopComb.Brieskorn.coordMul_apply
/-- info: 'TopComb.Brieskorn.coordMul_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.coordMul_apply

#check TopComb.Brieskorn.continuous_coordMul
/-- info: 'TopComb.Brieskorn.continuous_coordMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.continuous_coordMul

#check TopComb.Brieskorn.coordMul_mem
/-- info: 'TopComb.Brieskorn.coordMul_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.coordMul_mem

#check TopComb.Brieskorn.coordRoots_smul_coe_apply
/-- info: 'TopComb.Brieskorn.coordRoots_smul_coe_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.coordRoots_smul_coe_apply

#check TopComb.Brieskorn.CoordRoots.val_npow
/-- info: 'TopComb.Brieskorn.CoordRoots.val_npow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.CoordRoots.val_npow

#check TopComb.Brieskorn.circleMul_apply
/-- info: 'TopComb.Brieskorn.circleMul_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.circleMul_apply

#check TopComb.Brieskorn.circleMul_mem
/-- info: 'TopComb.Brieskorn.circleMul_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.circleMul_mem

#check TopComb.Brieskorn.circle_smul_coe_apply
/-- info: 'TopComb.Brieskorn.circle_smul_coe_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.circle_smul_coe_apply

#check TopComb.Brieskorn.circle_smul_eq
/-- info: 'TopComb.Brieskorn.circle_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.circle_smul_eq

#check TopComb.Brieskorn.homotopic_smul
/-- info: 'TopComb.Brieskorn.homotopic_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.homotopic_smul

#check TopComb.Brieskorn.proj_apply
/-- info: 'TopComb.Brieskorn.proj_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.proj_apply

#check TopComb.Brieskorn.continuous_proj
/-- info: 'TopComb.Brieskorn.continuous_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.continuous_proj

#check TopComb.Brieskorn.sum_split
/-- info: 'TopComb.Brieskorn.sum_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.sum_split

#check TopComb.Brieskorn.proj_ne_zero
/-- info: 'TopComb.Brieskorn.proj_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.proj_ne_zero

#check TopComb.Brieskorn.projWeight_ne_zero
/-- info: 'TopComb.Brieskorn.projWeight_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.projWeight_ne_zero

#check TopComb.Brieskorn.norm_orbitFun
/-- info: 'TopComb.Brieskorn.norm_orbitFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.norm_orbitFun

#check TopComb.Brieskorn.continuous_orbitFun
/-- info: 'TopComb.Brieskorn.continuous_orbitFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.continuous_orbitFun

#check TopComb.Brieskorn.orbitFun_smul
/-- info: 'TopComb.Brieskorn.orbitFun_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.orbitFun_smul

#check TopComb.Brieskorn.sum_pow_wscale
/-- info: 'TopComb.Brieskorn.sum_pow_wscale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.sum_pow_wscale

#check TopComb.Brieskorn.proj_wscale
/-- info: 'TopComb.Brieskorn.proj_wscale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.proj_wscale

#check TopComb.Brieskorn.exists_orbitFun_eq
/-- info: 'TopComb.Brieskorn.exists_orbitFun_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.exists_orbitFun_eq

#check TopComb.Brieskorn.exists_smul_eq_of_orbitFun_eq
/-- info: 'TopComb.Brieskorn.exists_smul_eq_of_orbitFun_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.exists_smul_eq_of_orbitFun_eq

#check TopComb.Brieskorn.orbitHomeomorph
/-- info: 'TopComb.Brieskorn.orbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.orbitHomeomorph

#check TopComb.Brieskorn.orbitHomeomorph_mk
/-- info: 'TopComb.Brieskorn.orbitHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.orbitHomeomorph_mk

#check TopComb.Brieskorn.finrank_euclideanSpace_complex
/-- info: 'TopComb.Brieskorn.finrank_euclideanSpace_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.finrank_euclideanSpace_complex

#check TopComb.Brieskorn.isIntCohomologySphere_quotient
/-- info: 'TopComb.Brieskorn.isIntCohomologySphere_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.isIntCohomologySphere_quotient

#check TopComb.Brieskorn.card_coordRoots
/-- info: 'TopComb.Brieskorn.card_coordRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.card_coordRoots

#check TopComb.Brieskorn.smul_eq_zero
/-- info: 'TopComb.Brieskorn.smul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.smul_eq_zero

#check TopComb.Brieskorn.isIntCohomologySphere
/-- info: 'TopComb.Brieskorn.isIntCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.isIntCohomologySphere

#check TopComb.norm_sq_smul_add_smul
/-- info: 'TopComb.norm_sq_smul_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sq_smul_add_smul

#check TopComb.exists_linearIsometryEquiv_of_norm_inner_eq
/-- info: 'TopComb.exists_linearIsometryEquiv_of_norm_inner_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_linearIsometryEquiv_of_norm_inner_eq

#check TopComb.exists_orthogonalGroup_smul_eq
/-- info: 'TopComb.exists_orthogonalGroup_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthogonalGroup_smul_eq

#check TopComb.reVec_ofReIm
/-- info: 'TopComb.reVec_ofReIm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reVec_ofReIm

#check TopComb.imVec_ofReIm
/-- info: 'TopComb.imVec_ofReIm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.imVec_ofReIm

#check TopComb.ofReIm_reVec_imVec
/-- info: 'TopComb.ofReIm_reVec_imVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofReIm_reVec_imVec

#check TopComb.continuous_reVec
/-- info: 'TopComb.continuous_reVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_reVec

#check TopComb.continuous_imVec
/-- info: 'TopComb.continuous_imVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_imVec

#check TopComb.continuous_ofReIm
/-- info: 'TopComb.continuous_ofReIm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_ofReIm

#check TopComb.reVec_smul
/-- info: 'TopComb.reVec_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reVec_smul

#check TopComb.imVec_smul
/-- info: 'TopComb.imVec_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.imVec_smul

#check TopComb.orthogonalGroup_smul_apply
/-- info: 'TopComb.orthogonalGroup_smul_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalGroup_smul_apply

#check TopComb.inner_orthogonalGroup_smul
/-- info: 'TopComb.inner_orthogonalGroup_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_orthogonalGroup_smul

#check TopComb.orthInvariant_eq
/-- info: 'TopComb.orthInvariant_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthInvariant_eq

#check TopComb.orthInvariant_mem
/-- info: 'TopComb.orthInvariant_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthInvariant_mem

#check TopComb.orthInvariant_smul
/-- info: 'TopComb.orthInvariant_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthInvariant_smul

#check TopComb.continuous_orthInvariant
/-- info: 'TopComb.continuous_orthInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orthInvariant

#check TopComb.exists_smul_eq_of_orthInvariant_eq
/-- info: 'TopComb.exists_smul_eq_of_orthInvariant_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_eq_of_orthInvariant_eq

#check TopComb.exists_orthInvariant_eq
/-- info: 'TopComb.exists_orthInvariant_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthInvariant_eq

#check TopComb.continuous_orthInvariantMap
/-- info: 'TopComb.continuous_orthInvariantMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orthInvariantMap

#check TopComb.isProperMap_orthInvariantMap
/-- info: 'TopComb.isProperMap_orthInvariantMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isProperMap_orthInvariantMap

#check TopComb.orthogonalOrbitHomeomorph
/-- info: 'TopComb.orthogonalOrbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalOrbitHomeomorph

#check TopComb.orthogonalOrbitHomeomorph_mk
/-- info: 'TopComb.orthogonalOrbitHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalOrbitHomeomorph_mk

#check TopComb.orbitType_mk_eq_top_iff
/-- info: 'TopComb.orbitType_mk_eq_top_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitType_mk_eq_top_iff

#check TopComb.mem_fixedPoints_iff_orbitTypeOf
/-- info: 'TopComb.mem_fixedPoints_iff_orbitTypeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedPoints_iff_orbitTypeOf

#check TopComb.mem_nonFixed
/-- info: 'TopComb.mem_nonFixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_nonFixed

#check TopComb.coe_nonFixed
/-- info: 'TopComb.coe_nonFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_nonFixed

#check TopComb.orbitTypeOf_nonFixed
/-- info: 'TopComb.orbitTypeOf_nonFixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeOf_nonFixed

#check TopComb.SpaceOver.continuous_proj
/-- info: 'TopComb.SpaceOver.continuous_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.continuous_proj

#check TopComb.SpaceOver.proj_smul
/-- info: 'TopComb.SpaceOver.proj_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.proj_smul

#check TopComb.SpaceOver.orbitTypeOf_eq
/-- info: 'TopComb.SpaceOver.orbitTypeOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.orbitTypeOf_eq

#check TopComb.SpaceOver.Equivalent.symm
/-- info: 'TopComb.SpaceOver.Equivalent.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.Equivalent.symm

#check TopComb.SpaceOver.eq_of_proj_eq
/-- info: 'TopComb.SpaceOver.eq_of_proj_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.eq_of_proj_eq

#check TopComb.SpaceOver.range_orbitSpaceMap_nonFixed
/-- info: 'TopComb.SpaceOver.range_orbitSpaceMap_nonFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.range_orbitSpaceMap_nonFixed

#check TopComb.SpaceOver.extendFixed
/-- info: 'TopComb.SpaceOver.extendFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.extendFixed

#check TopComb.SpaceOver.extendFixed_of_fixed
/-- info: 'TopComb.SpaceOver.extendFixed_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.extendFixed_of_fixed

#check TopComb.SpaceOver.extendFixed_of_nonFixed
/-- info: 'TopComb.SpaceOver.extendFixed_of_nonFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.extendFixed_of_nonFixed

#check TopComb.SpaceOver.proj_extendFixed
/-- info: 'TopComb.SpaceOver.proj_extendFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.proj_extendFixed

#check TopComb.SpaceOver.orbitTypeOf_extendFixed
/-- info: 'TopComb.SpaceOver.orbitTypeOf_extendFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.orbitTypeOf_extendFixed

#check TopComb.SpaceOver.extendFixed_smul
/-- info: 'TopComb.SpaceOver.extendFixed_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.extendFixed_smul

#check TopComb.SpaceOver.continuous_extendFixed
/-- info: 'TopComb.SpaceOver.continuous_extendFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.continuous_extendFixed

#check TopComb.SpaceOver.extendFixed_extendFixed
/-- info: 'TopComb.SpaceOver.extendFixed_extendFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.extendFixed_extendFixed

#check TopComb.SpaceOver.delete
/-- info: 'TopComb.SpaceOver.delete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.delete

#check TopComb.SpaceOver.coe_delete_proj
/-- info: 'TopComb.SpaceOver.coe_delete_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.coe_delete_proj

#check TopComb.SpaceOver.Equivalent.delete
/-- info: 'TopComb.SpaceOver.Equivalent.delete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.Equivalent.delete

#check TopComb.SpaceOver.equivalent_iff_delete
/-- info: 'TopComb.SpaceOver.equivalent_iff_delete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.equivalent_iff_delete

#check TopComb.SpaceOver.collapseMap
/-- info: 'TopComb.SpaceOver.collapseMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.collapseMap

#check TopComb.SpaceOver.collapseMap_of_mem
/-- info: 'TopComb.SpaceOver.collapseMap_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.collapseMap_of_mem

#check TopComb.SpaceOver.collapseMap_of_not_mem
/-- info: 'TopComb.SpaceOver.collapseMap_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.collapseMap_of_not_mem

#check TopComb.SpaceOver.collapseMap_proj
/-- info: 'TopComb.SpaceOver.collapseMap_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.collapseMap_proj

#check TopComb.SpaceOver.continuous_collapseMap
/-- info: 'TopComb.SpaceOver.continuous_collapseMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.continuous_collapseMap

#check TopComb.SpaceOver.orbitStructure_collapseMap
/-- info: 'TopComb.SpaceOver.orbitStructure_collapseMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.orbitStructure_collapseMap

#check TopComb.SpaceOver.exists_delete_equivalent
/-- info: 'TopComb.SpaceOver.exists_delete_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.exists_delete_equivalent

#check TopComb.orthogonalStabilizer
/-- info: 'TopComb.orthogonalStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalStabilizer

#check TopComb.orthogonalGroup_eq_one_of_smul
/-- info: 'TopComb.orthogonalGroup_eq_one_of_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalGroup_eq_one_of_smul

#check TopComb.not_mem_map_conj_orthogonalStabilizer
/-- info: 'TopComb.not_mem_map_conj_orthogonalStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_mem_map_conj_orthogonalStabilizer

#check TopComb.fixedPoints_zpowers_eq
/-- info: 'TopComb.fixedPoints_zpowers_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_zpowers_eq

#check TopComb.isPGroup_zpowers
/-- info: 'TopComb.isPGroup_zpowers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPGroup_zpowers

#check TopComb.finite_zpowers_of_pow
/-- info: 'TopComb.finite_zpowers_of_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_zpowers_of_pow

#check TopComb.fixed_isModCohomologySphere_of_orthogonal
/-- info: 'TopComb.fixed_isModCohomologySphere_of_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixed_isModCohomologySphere_of_orthogonal

#check TopComb.exists_orthogonal_neg
/-- info: 'TopComb.exists_orthogonal_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthogonal_neg

#check TopComb.complexRotation
/-- info: 'TopComb.complexRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexRotation

#check TopComb.exists_orthogonal_rotation
/-- info: 'TopComb.exists_orthogonal_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthogonal_rotation

#check TopComb.fixed_isModCohomologySphere_two
/-- info: 'TopComb.fixed_isModCohomologySphere_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixed_isModCohomologySphere_two

#check TopComb.fixed_isIntCohomologySphere
/-- info: 'TopComb.fixed_isIntCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixed_isIntCohomologySphere
