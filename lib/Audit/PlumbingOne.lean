module

import TopComb.TransformationGroups.PlumbingOneTangent
import TopComb.TransformationGroups.UnitaryOverDiskTrivial
import TopComb.TransformationGroups.UnitaryOverDiskGroup
import TopComb.TransformationGroups.UnitaryOverDiskBase
import TopComb.TransformationGroups.UnitaryOverDiskSingular
import TopComb.TransformationGroups.UnitaryOverDiskCircle
import TopComb.TransformationGroups.UnitaryOverDiskClutching

/-! # Axiom audit: the unit tangent sphere bundle of `Sⁿ` and `U(n)`-spaces over `D³`

Prints the results used for Theorem V.8.1 for `k = 1` (the unit tangent sphere bundle of `Sⁿ` as
an `O(n)`-space over `D²`, equivalent to `Σ_2^{2n-1}`) and for the classification in Example V.5.2
(`U(n)`-spaces over `D³` with orbit types `U(n)/U(n - 1)` over `S²` and `U(n)/U(n - 2)` over the
interior, classified by the clutching degree of the singular bundle) of Bredon's *Introduction to
Compact Transformation Groups* and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/PlumbingOne.lean`. -/

#check TopComb.equivariantOrbitHomeomorph
/-- info: 'TopComb.equivariantOrbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantOrbitHomeomorph

#check TopComb.stabilizer_equivariantHomeomorph
/-- info: 'TopComb.stabilizer_equivariantHomeomorph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_equivariantHomeomorph

#check TopComb.SpaceOver.comap
/-- info: 'TopComb.SpaceOver.comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.comap

#check TopComb.SpaceOver.comap_proj
/-- info: 'TopComb.SpaceOver.comap_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.comap_proj

#check TopComb.SpaceOver.comap_equivalent
/-- info: 'TopComb.SpaceOver.comap_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.comap_equivalent

#check TopComb.unitTangentSphereSet
/-- info: 'TopComb.unitTangentSphereSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitTangentSphereSet

#check TopComb.UnitTangentSphere
/-- info: 'TopComb.UnitTangentSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitTangentSphere

#check TopComb.UnitTangentSphere.fst_sq_add
/-- info: 'TopComb.UnitTangentSphere.fst_sq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitTangentSphere.fst_sq_add

#check TopComb.UnitTangentSphere.snd_sq_add
/-- info: 'TopComb.UnitTangentSphere.snd_sq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitTangentSphere.snd_sq_add

#check TopComb.UnitTangentSphere.mul_add_inner
/-- info: 'TopComb.UnitTangentSphere.mul_add_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitTangentSphere.mul_add_inner

#check TopComb.UnitTangentSphere.coe_smul
/-- info: 'TopComb.UnitTangentSphere.coe_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitTangentSphere.coe_smul

#check TopComb.UnitTangentSphere.isCompact_unitTangentSphereSet
/-- info: 'TopComb.UnitTangentSphere.isCompact_unitTangentSphereSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitTangentSphere.isCompact_unitTangentSphereSet

#check TopComb.UnitTangentSphere.sum_sq_ofReIm
/-- info: 'TopComb.UnitTangentSphere.sum_sq_ofReIm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitTangentSphere.sum_sq_ofReIm

#check TopComb.UnitTangentSphere.norm_sq_ofReIm
/-- info: 'TopComb.UnitTangentSphere.norm_sq_ofReIm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitTangentSphere.norm_sq_ofReIm

#check TopComb.UnitTangentSphere.sqrt_two_inv_sq
/-- info: 'TopComb.UnitTangentSphere.sqrt_two_inv_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitTangentSphere.sqrt_two_inv_sq

#check TopComb.UnitTangentSphere.toBrieskorn
/-- info: 'TopComb.UnitTangentSphere.toBrieskorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitTangentSphere.toBrieskorn

#check TopComb.UnitTangentSphere.ofBrieskorn
/-- info: 'TopComb.UnitTangentSphere.ofBrieskorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitTangentSphere.ofBrieskorn

#check TopComb.UnitTangentSphere.toBrieskorn_ofBrieskorn
/-- info: 'TopComb.UnitTangentSphere.toBrieskorn_ofBrieskorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitTangentSphere.toBrieskorn_ofBrieskorn

#check TopComb.UnitTangentSphere.ofBrieskorn_toBrieskorn
/-- info: 'TopComb.UnitTangentSphere.ofBrieskorn_toBrieskorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitTangentSphere.ofBrieskorn_toBrieskorn

#check TopComb.UnitTangentSphere.continuous_toBrieskorn
/-- info: 'TopComb.UnitTangentSphere.continuous_toBrieskorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitTangentSphere.continuous_toBrieskorn

#check TopComb.UnitTangentSphere.continuous_ofBrieskorn
/-- info: 'TopComb.UnitTangentSphere.continuous_ofBrieskorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitTangentSphere.continuous_ofBrieskorn

#check TopComb.UnitTangentSphere.toBrieskorn_smul
/-- info: 'TopComb.UnitTangentSphere.toBrieskorn_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitTangentSphere.toBrieskorn_smul

#check TopComb.UnitTangentSphere.brieskornEquiv
/-- info: 'TopComb.UnitTangentSphere.brieskornEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitTangentSphere.brieskornEquiv

#check TopComb.UnitTangentSphere.brieskornEquiv_apply
/-- info: 'TopComb.UnitTangentSphere.brieskornEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitTangentSphere.brieskornEquiv_apply

#check TopComb.unitTangentSphereSpaceOver
/-- info: 'TopComb.unitTangentSphereSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitTangentSphereSpaceOver

#check TopComb.unitTangentSphereSpaceOver_proj
/-- info: 'TopComb.unitTangentSphereSpaceOver_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitTangentSphereSpaceOver_proj

#check TopComb.sigmaSpaceOver_equivalent_unitTangentSphereSpaceOver
/-- info: 'TopComb.sigmaSpaceOver_equivalent_unitTangentSphereSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaSpaceOver_equivalent_unitTangentSphereSpaceOver

#check TopComb.nonempty_equivariantHomeomorph_unitTangentSphere_sigmaSpace
/-- info: 'TopComb.nonempty_equivariantHomeomorph_unitTangentSphere_sigmaSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equivariantHomeomorph_unitTangentSphere_sigmaSpace

#check TopComb.nonempty_addEquiv_singularH₁_unitTangentSphere
/-- info: 'TopComb.nonempty_addEquiv_singularH₁_unitTangentSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_addEquiv_singularH₁_unitTangentSphere

#check TopComb.nonempty_homeomorph_unitTangentSphere_lensSpace
/-- info: 'TopComb.nonempty_homeomorph_unitTangentSphere_lensSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_unitTangentSphere_lensSpace

#check TopComb.unitaryCosetPoint
/-- info: 'TopComb.unitaryCosetPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryCosetPoint

#check TopComb.ProductOver
/-- info: 'TopComb.ProductOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductOver

#check TopComb.unitaryCosetPoint_eq
/-- info: 'TopComb.unitaryCosetPoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryCosetPoint_eq

#check TopComb.ProductOver.mk
/-- info: 'TopComb.ProductOver.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductOver.mk

#check TopComb.ProductOver.fst_mk
/-- info: 'TopComb.ProductOver.fst_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductOver.fst_mk

#check TopComb.ProductOver.snd_mk
/-- info: 'TopComb.ProductOver.snd_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductOver.snd_mk

#check TopComb.ProductOver.mk_fst_snd
/-- info: 'TopComb.ProductOver.mk_fst_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductOver.mk_fst_snd

#check TopComb.ProductOver.smul_mk
/-- info: 'TopComb.ProductOver.smul_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductOver.smul_mk

#check TopComb.ProductOver.continuous_mk
/-- info: 'TopComb.ProductOver.continuous_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductOver.continuous_mk

#check TopComb.productSpaceOver
/-- info: 'TopComb.productSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productSpaceOver

#check TopComb.productSpaceOver_proj
/-- info: 'TopComb.productSpaceOver_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productSpaceOver_proj

#check TopComb.productSpaceOverOf
/-- info: 'TopComb.productSpaceOverOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productSpaceOverOf

#check TopComb.productSpaceOverOf_proj
/-- info: 'TopComb.productSpaceOverOf_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productSpaceOverOf_proj

#check TopComb.stabilizer_productOver_mk
/-- info: 'TopComb.stabilizer_productOver_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_productOver_mk

#check TopComb.exists_smul_stabilizer_eq
/-- info: 'TopComb.exists_smul_stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_stabilizer_eq

#check TopComb.SpaceOver.orbitTypeOf_eq_of_forall
/-- info: 'TopComb.SpaceOver.orbitTypeOf_eq_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.orbitTypeOf_eq_of_forall

#check TopComb.SpaceOver.exists_section_of_contractibleSpace
/-- info: 'TopComb.SpaceOver.exists_section_of_contractibleSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.exists_section_of_contractibleSpace

#check TopComb.SpaceOver.equivalent_productSpaceOver
/-- info: 'TopComb.SpaceOver.equivalent_productSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.equivalent_productSpaceOver

#check TopComb.unitaryToUnits
/-- info: 'TopComb.unitaryToUnits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryToUnits

#check TopComb.isFiniteDimRealLieGroup_unitaryGroup
/-- info: 'TopComb.isFiniteDimRealLieGroup_unitaryGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteDimRealLieGroup_unitaryGroup

#check TopComb.unitVec
/-- info: 'TopComb.unitVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitVec

#check TopComb.unitaryVecStab
/-- info: 'TopComb.unitaryVecStab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryVecStab

#check TopComb.mem_unitaryVecStab
/-- info: 'TopComb.mem_unitaryVecStab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_unitaryVecStab

#check TopComb.isClosed_unitaryVecStab
/-- info: 'TopComb.isClosed_unitaryVecStab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_unitaryVecStab

#check TopComb.unitaryVecStab_map_conj
/-- info: 'TopComb.unitaryVecStab_map_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryVecStab_map_conj

#check TopComb.unitaryStabOne
/-- info: 'TopComb.unitaryStabOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryStabOne

#check TopComb.unitaryStabTwo
/-- info: 'TopComb.unitaryStabTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryStabTwo

#check TopComb.unitaryStabTwo_le_one
/-- info: 'TopComb.unitaryStabTwo_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryStabTwo_le_one

#check TopComb.isClosed_unitaryStabOne
/-- info: 'TopComb.isClosed_unitaryStabOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_unitaryStabOne

#check TopComb.isClosed_unitaryStabTwo
/-- info: 'TopComb.isClosed_unitaryStabTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_unitaryStabTwo

#check TopComb.apply_eq_of_mem_unitaryVecStab
/-- info: 'TopComb.apply_eq_of_mem_unitaryVecStab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apply_eq_of_mem_unitaryVecStab

#check TopComb.unitaryFlip
/-- info: 'TopComb.unitaryFlip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryFlip

#check TopComb.unitaryFlip_mem
/-- info: 'TopComb.unitaryFlip_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryFlip_mem

#check TopComb.apply_inr_eq_zero_of_le
/-- info: 'TopComb.apply_inr_eq_zero_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apply_inr_eq_zero_of_le

#check TopComb.sum_normSq_col
/-- info: 'TopComb.sum_normSq_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_normSq_col

#check TopComb.suTwoMat
/-- info: 'TopComb.suTwoMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suTwoMat

#check TopComb.blockMat
/-- info: 'TopComb.blockMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockMat

#check TopComb.SphereThree
/-- info: 'TopComb.SphereThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereThree

#check TopComb.SphereThree.normSq_add
/-- info: 'TopComb.SphereThree.normSq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereThree.normSq_add

#check TopComb.suTwoMat_mul_star_aux
/-- info: 'TopComb.suTwoMat_mul_star_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suTwoMat_mul_star_aux

#check TopComb.suTwoMat_mul_star
/-- info: 'TopComb.suTwoMat_mul_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suTwoMat_mul_star

#check TopComb.blockMat_mem
/-- info: 'TopComb.blockMat_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockMat_mem

#check TopComb.blockU
/-- info: 'TopComb.blockU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockU

#check TopComb.continuous_blockU
/-- info: 'TopComb.continuous_blockU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_blockU

#check TopComb.SphereThree.north
/-- info: 'TopComb.SphereThree.north' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereThree.north

#check TopComb.blockU_north
/-- info: 'TopComb.blockU_north' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockU_north

#check TopComb.commute_blockU
/-- info: 'TopComb.commute_blockU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.commute_blockU

#check TopComb.blockMat_mulVec_inl_zero
/-- info: 'TopComb.blockMat_mulVec_inl_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockMat_mulVec_inl_zero

#check TopComb.blockMat_mulVec_inl_one
/-- info: 'TopComb.blockMat_mulVec_inl_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockMat_mulVec_inl_one

#check TopComb.blockMat_mulVec_inr
/-- info: 'TopComb.blockMat_mulVec_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockMat_mulVec_inr

#check TopComb.suTwoRecover
/-- info: 'TopComb.suTwoRecover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suTwoRecover

#check TopComb.IsUnitTwo
/-- info: 'TopComb.IsUnitTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsUnitTwo

#check TopComb.suTwoRecover_blockMat
/-- info: 'TopComb.suTwoRecover_blockMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suTwoRecover_blockMat

#check TopComb.blockMat_suTwoRecover
/-- info: 'TopComb.blockMat_suTwoRecover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockMat_suTwoRecover

#check TopComb.suTwoRecover_normSq
/-- info: 'TopComb.suTwoRecover_normSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suTwoRecover_normSq

#check TopComb.SphereThree.mk
/-- info: 'TopComb.SphereThree.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereThree.mk

#check TopComb.existsUnique_blockU_mulVec
/-- info: 'TopComb.existsUnique_blockU_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_blockU_mulVec

#check TopComb.isUnitTwo_col
/-- info: 'TopComb.isUnitTwo_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isUnitTwo_col

#check TopComb.inv_mulVec_eq_iff
/-- info: 'TopComb.inv_mulVec_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inv_mulVec_eq_iff

#check TopComb.existsUnique_blockU_smul
/-- info: 'TopComb.existsUnique_blockU_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_blockU_smul

#check TopComb.DiskThree
/-- info: 'TopComb.DiskThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskThree

#check TopComb.SphereTwo
/-- info: 'TopComb.SphereTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTwo

#check TopComb.SphereTwo.norm_eq
/-- info: 'TopComb.SphereTwo.norm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTwo.norm_eq

#check TopComb.one_lt_rank_euclideanSpace_three
/-- info: 'TopComb.one_lt_rank_euclideanSpace_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_lt_rank_euclideanSpace_three

#check TopComb.diskThreeCollarFun
/-- info: 'TopComb.diskThreeCollarFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskThreeCollarFun

#check TopComb.norm_diskThreeCollarFun
/-- info: 'TopComb.norm_diskThreeCollarFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_diskThreeCollarFun

#check TopComb.injective_diskThreeCollarFun
/-- info: 'TopComb.injective_diskThreeCollarFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_diskThreeCollarFun

#check TopComb.image_diskThreeCollarFun_lt
/-- info: 'TopComb.image_diskThreeCollarFun_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.image_diskThreeCollarFun_lt

#check TopComb.diskThreeCollar
/-- info: 'TopComb.diskThreeCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskThreeCollar

#check TopComb.norm_diskThreeCollar_onI
/-- info: 'TopComb.norm_diskThreeCollar_onI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_diskThreeCollar_onI

#check TopComb.diskThreeCollar_bottom
/-- info: 'TopComb.diskThreeCollar_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskThreeCollar_bottom

#check TopComb.mem_range_bottom_iff
/-- info: 'TopComb.mem_range_bottom_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_bottom_iff

#check TopComb.norm_lt_one_of_mem_regular
/-- info: 'TopComb.norm_lt_one_of_mem_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_lt_one_of_mem_regular

#check TopComb.hereditarilyParacompact_diskThree
/-- info: 'TopComb.hereditarilyParacompact_diskThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hereditarilyParacompact_diskThree

#check TopComb.hereditarilyParacompact_diskThree_regular
/-- info: 'TopComb.hereditarilyParacompact_diskThree_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hereditarilyParacompact_diskThree_regular

#check TopComb.diskOrbitType
/-- info: 'TopComb.diskOrbitType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskOrbitType

#check TopComb.diskOrbitType_bottom
/-- info: 'TopComb.diskOrbitType_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskOrbitType_bottom

#check TopComb.diskOrbitType_onI_zero
/-- info: 'TopComb.diskOrbitType_onI_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskOrbitType_onI_zero

#check TopComb.diskOrbitType_of_notMem
/-- info: 'TopComb.diskOrbitType_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskOrbitType_of_notMem

#check TopComb.diskOrbitType_regular
/-- info: 'TopComb.diskOrbitType_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskOrbitType_regular

#check TopComb.finrank_sphereThree
/-- info: 'TopComb.finrank_sphereThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_sphereThree

#check TopComb.ContinuousMap.homotopic_const_of_pathConnectedSpace
/-- info: 'TopComb.ContinuousMap.homotopic_const_of_pathConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ContinuousMap.homotopic_const_of_pathConnectedSpace

#check TopComb.homotopic_const_sphereThree
/-- info: 'TopComb.homotopic_const_sphereThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_const_sphereThree

#check TopComb.regularModel
/-- info: 'TopComb.regularModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularModel

#check TopComb.topSectionModel
/-- info: 'TopComb.topSectionModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topSectionModel

#check TopComb.continuous_topSectionModel
/-- info: 'TopComb.continuous_topSectionModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_topSectionModel

#check TopComb.topBase_topSectionModel
/-- info: 'TopComb.topBase_topSectionModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topBase_topSectionModel

#check TopComb.stabilizer_topSectionModel
/-- info: 'TopComb.stabilizer_topSectionModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_topSectionModel

#check TopComb.eq_smul_topSectionModel
/-- info: 'TopComb.eq_smul_topSectionModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_smul_topSectionModel

#check TopComb.attachingOrbitRel_regularModel
/-- info: 'TopComb.attachingOrbitRel_regularModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.attachingOrbitRel_regularModel

#check TopComb.restrict_regular_equivalent
/-- info: 'TopComb.restrict_regular_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restrict_regular_equivalent

#check TopComb.unitaryOverDisk_equivalent_iff
/-- info: 'TopComb.unitaryOverDisk_equivalent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryOverDisk_equivalent_iff

#check TopComb.circleMat
/-- info: 'TopComb.circleMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleMat

#check TopComb.circleMat_mem
/-- info: 'TopComb.circleMat_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleMat_mem

#check TopComb.circleU
/-- info: 'TopComb.circleU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleU

#check TopComb.circleU_val
/-- info: 'TopComb.circleU_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleU_val

#check TopComb.continuous_circleU
/-- info: 'TopComb.continuous_circleU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_circleU

#check TopComb.circleMat_mulVec
/-- info: 'TopComb.circleMat_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleMat_mulVec

#check TopComb.commute_circleU
/-- info: 'TopComb.commute_circleU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.commute_circleU

#check TopComb.circleU_mem_iff
/-- info: 'TopComb.circleU_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleU_mem_iff

#check TopComb.unitaryFlipAt
/-- info: 'TopComb.unitaryFlipAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryFlipAt

#check TopComb.apply_eq_zero_of_le_stabOne
/-- info: 'TopComb.apply_eq_zero_of_le_stabOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apply_eq_zero_of_le_stabOne

#check TopComb.existsUnique_circleU_smul
/-- info: 'TopComb.existsUnique_circleU_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_circleU_smul

#check TopComb.stabilizer_circleU_smul
/-- info: 'TopComb.stabilizer_circleU_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_circleU_smul

#check TopComb.IsCircleRelated
/-- info: 'TopComb.IsCircleRelated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCircleRelated

#check TopComb.circleCoord
/-- info: 'TopComb.circleCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleCoord

#check TopComb.circleCoord_smul
/-- info: 'TopComb.circleCoord_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleCoord_smul

#check TopComb.circleCoord_eq_iff
/-- info: 'TopComb.circleCoord_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleCoord_eq_iff

#check TopComb.DiskTwo
/-- info: 'TopComb.DiskTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskTwo

#check TopComb.hereditarilyParacompact_diskTwo
/-- info: 'TopComb.hereditarilyParacompact_diskTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hereditarilyParacompact_diskTwo

#check TopComb.circleToDisk
/-- info: 'TopComb.circleToDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleToDisk

#check TopComb.norm_le_one_diskTwo
/-- info: 'TopComb.norm_le_one_diskTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_le_one_diskTwo

#check TopComb.diskHeight
/-- info: 'TopComb.diskHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskHeight

#check TopComb.diskHeight_sq
/-- info: 'TopComb.diskHeight_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskHeight_sq

#check TopComb.hemispherePoint
/-- info: 'TopComb.hemispherePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hemispherePoint

#check TopComb.hemispherePoint_apply_zero
/-- info: 'TopComb.hemispherePoint_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hemispherePoint_apply_zero

#check TopComb.hemispherePoint_apply_one
/-- info: 'TopComb.hemispherePoint_apply_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hemispherePoint_apply_one

#check TopComb.hemispherePoint_apply_two
/-- info: 'TopComb.hemispherePoint_apply_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hemispherePoint_apply_two

#check TopComb.norm_hemispherePoint
/-- info: 'TopComb.norm_hemispherePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_hemispherePoint

#check TopComb.diskHemisphere
/-- info: 'TopComb.diskHemisphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskHemisphere

#check TopComb.diskHemisphere_apply
/-- info: 'TopComb.diskHemisphere_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskHemisphere_apply

#check TopComb.hemisphereSign_one
/-- info: 'TopComb.hemisphereSign_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hemisphereSign_one

#check TopComb.hemisphereSign_neg_one
/-- info: 'TopComb.hemisphereSign_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hemisphereSign_neg_one

#check TopComb.diskHemisphere_injective
/-- info: 'TopComb.diskHemisphere_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskHemisphere_injective

#check TopComb.isClosedEmbedding_hemisphere
/-- info: 'TopComb.isClosedEmbedding_hemisphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedEmbedding_hemisphere

#check TopComb.diskHemisphere_circleToDisk
/-- info: 'TopComb.diskHemisphere_circleToDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskHemisphere_circleToDisk

#check TopComb.exists_circle_of_hemisphere_eq
/-- info: 'TopComb.exists_circle_of_hemisphere_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_circle_of_hemisphere_eq

#check TopComb.range_hemisphere_union
/-- info: 'TopComb.range_hemisphere_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_hemisphere_union

#check TopComb.exists_equivariantMap_of_sections
/-- info: 'TopComb.exists_equivariantMap_of_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantMap_of_sections

#check TopComb.circleDegree_mul_eq_add
/-- info: 'TopComb.circleDegree_mul_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleDegree_mul_eq_add

#check TopComb.circleDegree_inv_eq_neg
/-- info: 'TopComb.circleDegree_inv_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleDegree_inv_eq_neg

#check TopComb.circleDegree_eq_zero_of_nullhomotopic
/-- info: 'TopComb.circleDegree_eq_zero_of_nullhomotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleDegree_eq_zero_of_nullhomotopic

#check TopComb.circleDegree_comp_circleToDisk
/-- info: 'TopComb.circleDegree_comp_circleToDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleDegree_comp_circleToDisk

#check TopComb.exists_extension_of_circleDegree_eq_zero
/-- info: 'TopComb.exists_extension_of_circleDegree_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_of_circleDegree_eq_zero

#check TopComb.SpaceOver.mem_orbit_of_proj_eq
/-- info: 'TopComb.SpaceOver.mem_orbit_of_proj_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.mem_orbit_of_proj_eq

#check TopComb.smul_eq_smul_of_stabilizer_le
/-- info: 'TopComb.smul_eq_smul_of_stabilizer_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_eq_smul_of_stabilizer_le

#check TopComb.HemisphereSections
/-- info: 'TopComb.HemisphereSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HemisphereSections

#check TopComb.exists_section_hemisphere
/-- info: 'TopComb.exists_section_hemisphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_section_hemisphere

#check TopComb.nonempty_hemisphereSections
/-- info: 'TopComb.nonempty_hemisphereSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_hemisphereSections

#check TopComb.HemisphereSections.isCircleRelated
/-- info: 'TopComb.HemisphereSections.isCircleRelated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HemisphereSections.isCircleRelated

#check TopComb.HemisphereSections.clutching
/-- info: 'TopComb.HemisphereSections.clutching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HemisphereSections.clutching

#check TopComb.HemisphereSections.clutching_smul
/-- info: 'TopComb.HemisphereSections.clutching_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HemisphereSections.clutching_smul

#check TopComb.HemisphereSections.clutching_eq_iff
/-- info: 'TopComb.HemisphereSections.clutching_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HemisphereSections.clutching_eq_iff

#check TopComb.HemisphereSections.circleDegree_clutching_eq
/-- info: 'TopComb.HemisphereSections.circleDegree_clutching_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HemisphereSections.circleDegree_clutching_eq

#check TopComb.HemisphereSections.map
/-- info: 'TopComb.HemisphereSections.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HemisphereSections.map

#check TopComb.HemisphereSections.clutching_map
/-- info: 'TopComb.HemisphereSections.clutching_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HemisphereSections.clutching_map

#check TopComb.clutchingDegree
/-- info: 'TopComb.clutchingDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.clutchingDegree

#check TopComb.clutchingDegree_eq
/-- info: 'TopComb.clutchingDegree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.clutchingDegree_eq

#check TopComb.clutchingDegree_eq_of_equivalent
/-- info: 'TopComb.clutchingDegree_eq_of_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.clutchingDegree_eq_of_equivalent

#check TopComb.exists_equivariantMap_hemisphere
/-- info: 'TopComb.exists_equivariantMap_hemisphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantMap_hemisphere

#check TopComb.equivalent_of_clutchingDegree_eq
/-- info: 'TopComb.equivalent_of_clutchingDegree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivalent_of_clutchingDegree_eq

#check TopComb.equivalent_iff_clutchingDegree_eq
/-- info: 'TopComb.equivalent_iff_clutchingDegree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivalent_iff_clutchingDegree_eq

#check TopComb.unitaryOverDisk_equivalent_iff_clutchingDegree_eq
/-- info: 'TopComb.unitaryOverDisk_equivalent_iff_clutchingDegree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryOverDisk_equivalent_iff_clutchingDegree_eq
