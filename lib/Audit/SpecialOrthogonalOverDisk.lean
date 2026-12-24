module

import TopComb.TransformationGroups.SpecialOrthogonalOverDiskRotation
import TopComb.TransformationGroups.SpecialOrthogonalOverDiskTwisted
import TopComb.TransformationGroups.SpecialOrthogonalOverDiskProduct
import TopComb.TransformationGroups.SpecialOrthogonalOverDiskCross
import TopComb.TransformationGroups.SpecialOrthogonalOverDiskSigma
import TopComb.TransformationGroups.SpecialOrthogonalOverDiskBrieskorn

/-! # Axiom audit of the library: `SO(3)`-spaces `Σ_k^5` and `O(n + 1) ×_{O(n)} Σ_k^{2n-1}`

Prints the results used for Exercises V.2 and V.7 and for Corollary V.9.3 with `n = 3` of
Bredon's *Introduction to Compact Transformation Groups* (the rotations `R(x, y)`, `SO(3)` on the
`O(3)`-orbits of `Σ_k^5`, `Σ_k^5 ≅ Σ_{k+2}^5` as `SO(3)`-spaces, `W_k^5 ≈ S⁵` for odd `k`,
`O(n + 1) ×_{O(n)} Σ_k^{2n-1} ≅ O(n + 1) ×_{O(n)} Σ_{k+2}^{2n-1}` and its trivialization
`≈ Sⁿ × S^{2n-1}` for odd `k`) and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/SpecialOrthogonalOverDisk.lean`. -/

/-! ## `SpecialOrthogonalOverDiskRotation` -/

#check TopComb.isometryOrth
/-- info: 'TopComb.isometryOrth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isometryOrth

#check TopComb.isometryOrth_smul
/-- info: 'TopComb.isometryOrth_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isometryOrth_smul

#check TopComb.isometryOrth_apply
/-- info: 'TopComb.isometryOrth_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isometryOrth_apply

#check TopComb.continuous_isometryOrth
/-- info: 'TopComb.continuous_isometryOrth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_isometryOrth

#check TopComb.crossTwistMap
/-- info: 'TopComb.crossTwistMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.crossTwistMap

#check TopComb.crossTwistMap_add
/-- info: 'TopComb.crossTwistMap_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.crossTwistMap_add

#check TopComb.crossTwistMap_smul
/-- info: 'TopComb.crossTwistMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.crossTwistMap_smul

#check TopComb.inner_crossTwistMap_self
/-- info: 'TopComb.inner_crossTwistMap_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_crossTwistMap_self

#check TopComb.norm_crossTwistMap
/-- info: 'TopComb.norm_crossTwistMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_crossTwistMap

#check TopComb.crossTwistMap_E
/-- info: 'TopComb.crossTwistMap_E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.crossTwistMap_E

#check TopComb.crossTwistMap_X
/-- info: 'TopComb.crossTwistMap_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.crossTwistMap_X

#check TopComb.crossTwistMap_Y
/-- info: 'TopComb.crossTwistMap_Y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.crossTwistMap_Y

#check TopComb.crossTwistMap_thetaX
/-- info: 'TopComb.crossTwistMap_thetaX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.crossTwistMap_thetaX

#check TopComb.crossTwistMap_thetaThetaX
/-- info: 'TopComb.crossTwistMap_thetaThetaX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.crossTwistMap_thetaThetaX

#check TopComb.orthogonalGroup_smul_crossTwistMap
/-- info: 'TopComb.orthogonalGroup_smul_crossTwistMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalGroup_smul_crossTwistMap

#check TopComb.orthogonalGroup_eq_of_smul
/-- info: 'TopComb.orthogonalGroup_eq_of_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalGroup_eq_of_smul

#check TopComb.zeroCons
/-- info: 'TopComb.zeroCons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroCons

#check TopComb.zeroCons_zero_apply
/-- info: 'TopComb.zeroCons_zero_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroCons_zero_apply

#check TopComb.zeroCons_succ_apply
/-- info: 'TopComb.zeroCons_succ_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroCons_succ_apply

#check TopComb.zeroCons_injective
/-- info: 'TopComb.zeroCons_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroCons_injective

#check TopComb.zeroCons_add
/-- info: 'TopComb.zeroCons_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroCons_add

#check TopComb.zeroCons_smul
/-- info: 'TopComb.zeroCons_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroCons_smul

#check TopComb.zeroCons_sub
/-- info: 'TopComb.zeroCons_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroCons_sub

#check TopComb.continuous_zeroCons
/-- info: 'TopComb.continuous_zeroCons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_zeroCons

#check TopComb.inner_zeroCons
/-- info: 'TopComb.inner_zeroCons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_zeroCons

#check TopComb.inner_sphereBasePoint_zeroCons
/-- info: 'TopComb.inner_sphereBasePoint_zeroCons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_sphereBasePoint_zeroCons

#check TopComb.inner_sphereBasePoint_self
/-- info: 'TopComb.inner_sphereBasePoint_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_sphereBasePoint_self

#check TopComb.stabilizer_smul_zeroCons
/-- info: 'TopComb.stabilizer_smul_zeroCons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_smul_zeroCons

#check TopComb.stabilizer_smul_sphereBasePoint
/-- info: 'TopComb.stabilizer_smul_sphereBasePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_smul_sphereBasePoint

#check TopComb.SigmaPiece.depth
/-- info: 'TopComb.SigmaPiece.depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaPiece.depth

#check TopComb.SigmaPiece.depth_sq
/-- info: 'TopComb.SigmaPiece.depth_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaPiece.depth_sq

#check TopComb.SigmaPiece.continuous_depth
/-- info: 'TopComb.SigmaPiece.continuous_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaPiece.continuous_depth

#check TopComb.SigmaPiece.depth_smul
/-- info: 'TopComb.SigmaPiece.depth_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaPiece.depth_smul

#check TopComb.SigmaPiece.depth_eq_zero
/-- info: 'TopComb.SigmaPiece.depth_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaPiece.depth_eq_zero

#check TopComb.twistIsometry
/-- info: 'TopComb.twistIsometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistIsometry

#check TopComb.twistRotation
/-- info: 'TopComb.twistRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistRotation

#check TopComb.twistRotation_smul_apply
/-- info: 'TopComb.twistRotation_smul_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistRotation_smul_apply

#check TopComb.continuous_twistRotation
/-- info: 'TopComb.continuous_twistRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_twistRotation

#check TopComb.twistRotation_smul
/-- info: 'TopComb.twistRotation_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistRotation_smul

#check TopComb.twistRotation_mem_stabilizer
/-- info: 'TopComb.twistRotation_mem_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistRotation_mem_stabilizer

#check TopComb.twistRotationStab
/-- info: 'TopComb.twistRotationStab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistRotationStab

#check TopComb.inner_fst_fst_one
/-- info: 'TopComb.inner_fst_fst_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_fst_fst_one

#check TopComb.inner_snd_snd_one
/-- info: 'TopComb.inner_snd_snd_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_snd_snd_one

#check TopComb.stabilizerSphereMulEquiv_twistRotation_smul
/-- info: 'TopComb.stabilizerSphereMulEquiv_twistRotation_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizerSphereMulEquiv_twistRotation_smul

#check TopComb.stabilizerSphereMulEquiv_twistRotation_inv_smul
/-- info: 'TopComb.stabilizerSphereMulEquiv_twistRotation_inv_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizerSphereMulEquiv_twistRotation_inv_smul

/-! ## `SpecialOrthogonalOverDiskTwisted` -/

#check TopComb.stabilizerMulActionSigmaSpace
/-- info: 'TopComb.stabilizerMulActionSigmaSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizerMulActionSigmaSpace

#check TopComb.stabilizer_smul_sigmaSpace
/-- info: 'TopComb.stabilizer_smul_sigmaSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_smul_sigmaSpace

#check TopComb.TwistedSigma
/-- info: 'TopComb.TwistedSigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedSigma

#check TopComb.sigmaPhi_zpow_add_two_mul
/-- info: 'TopComb.sigmaPhi_zpow_add_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaPhi_zpow_add_two_mul

#check TopComb.sigmaPhi_zpow_mul_two
/-- info: 'TopComb.sigmaPhi_zpow_mul_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaPhi_zpow_mul_two

#check TopComb.shiftInl
/-- info: 'TopComb.shiftInl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shiftInl

#check TopComb.shiftInr
/-- info: 'TopComb.shiftInr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shiftInr

#check TopComb.unshiftInl
/-- info: 'TopComb.unshiftInl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unshiftInl

#check TopComb.mk_twistRotation_inl
/-- info: 'TopComb.mk_twistRotation_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_twistRotation_inl

#check TopComb.mk_twistRotation_inv_inl
/-- info: 'TopComb.mk_twistRotation_inv_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_twistRotation_inv_inl

#check TopComb.shiftInl_torus
/-- info: 'TopComb.shiftInl_torus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shiftInl_torus

#check TopComb.unshiftInl_torus
/-- info: 'TopComb.unshiftInl_torus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unshiftInl_torus

#check TopComb.shiftMap
/-- info: 'TopComb.shiftMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shiftMap

#check TopComb.unshiftMap
/-- info: 'TopComb.unshiftMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unshiftMap

#check TopComb.stabilizer_smul_inl
/-- info: 'TopComb.stabilizer_smul_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_smul_inl

#check TopComb.stabilizer_smul_inr
/-- info: 'TopComb.stabilizer_smul_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_smul_inr

#check TopComb.shiftMap_smul
/-- info: 'TopComb.shiftMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shiftMap_smul

#check TopComb.unshiftMap_smul
/-- info: 'TopComb.unshiftMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unshiftMap_smul

#check TopComb.shiftFun
/-- info: 'TopComb.shiftFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shiftFun

#check TopComb.unshiftFun
/-- info: 'TopComb.unshiftFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unshiftFun

#check TopComb.shiftFun_mk
/-- info: 'TopComb.shiftFun_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shiftFun_mk

#check TopComb.unshiftFun_mk
/-- info: 'TopComb.unshiftFun_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unshiftFun_mk

#check TopComb.unshiftFun_smul
/-- info: 'TopComb.unshiftFun_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unshiftFun_smul

#check TopComb.shiftFun_smul
/-- info: 'TopComb.shiftFun_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shiftFun_smul

#check TopComb.twistedSigmaShift
/-- info: 'TopComb.twistedSigmaShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedSigmaShift

#check TopComb.nonempty_equivariantHomeomorph_twistedSigma
/-- info: 'TopComb.nonempty_equivariantHomeomorph_twistedSigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equivariantHomeomorph_twistedSigma

/-! ## `SpecialOrthogonalOverDiskProduct` -/

#check TopComb.appendVec
/-- info: 'TopComb.appendVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.appendVec

#check TopComb.appendFst
/-- info: 'TopComb.appendFst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.appendFst

#check TopComb.appendSnd
/-- info: 'TopComb.appendSnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.appendSnd

#check TopComb.norm_sq_appendVec
/-- info: 'TopComb.norm_sq_appendVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sq_appendVec

#check TopComb.appendFst_appendVec
/-- info: 'TopComb.appendFst_appendVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.appendFst_appendVec

#check TopComb.appendSnd_appendVec
/-- info: 'TopComb.appendSnd_appendVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.appendSnd_appendVec

#check TopComb.appendVec_appendFst
/-- info: 'TopComb.appendVec_appendFst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.appendVec_appendFst

#check TopComb.norm_sq_appendFst_add
/-- info: 'TopComb.norm_sq_appendFst_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sq_appendFst_add

#check TopComb.continuous_appendVec
/-- info: 'TopComb.continuous_appendVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_appendVec

#check TopComb.continuous_appendFst
/-- info: 'TopComb.continuous_appendFst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_appendFst

#check TopComb.continuous_appendSnd
/-- info: 'TopComb.continuous_appendSnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_appendSnd

#check TopComb.norm_appendVec_roundSphere
/-- info: 'TopComb.norm_appendVec_roundSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_appendVec_roundSphere

#check TopComb.norm_sq_appendFst_sphere
/-- info: 'TopComb.norm_sq_appendFst_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sq_appendFst_sphere

#check TopComb.roundSphereHomeomorph
/-- info: 'TopComb.roundSphereHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.roundSphereHomeomorph

#check TopComb.trivT
/-- info: 'TopComb.trivT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivT

#check TopComb.trivDen
/-- info: 'TopComb.trivDen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivDen

#check TopComb.trivDen_pos
/-- info: 'TopComb.trivDen_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivDen_pos

#check TopComb.trivK₁
/-- info: 'TopComb.trivK₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivK₁

#check TopComb.trivK₂
/-- info: 'TopComb.trivK₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivK₂

#check TopComb.trivS
/-- info: 'TopComb.trivS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivS

#check TopComb.inner_e₀_trivT_fst
/-- info: 'TopComb.inner_e₀_trivT_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_e₀_trivT_fst

#check TopComb.inner_e₀_trivT_snd
/-- info: 'TopComb.inner_e₀_trivT_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_e₀_trivT_snd

#check TopComb.inner_trivS_fst
/-- info: 'TopComb.inner_trivS_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_trivS_fst

#check TopComb.inner_trivS_snd
/-- info: 'TopComb.inner_trivS_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_trivS_snd

#check TopComb.trivT_trivS
/-- info: 'TopComb.trivT_trivS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivT_trivS

#check TopComb.trivS_trivT
/-- info: 'TopComb.trivS_trivT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivS_trivT

#check TopComb.trivT_smul
/-- info: 'TopComb.trivT_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivT_smul

#check TopComb.trivS_smul
/-- info: 'TopComb.trivS_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivS_smul

#check TopComb.trivT_zero
/-- info: 'TopComb.trivT_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivT_zero

#check TopComb.trivS_zero
/-- info: 'TopComb.trivS_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivS_zero

#check TopComb.continuous_trivT
/-- info: 'TopComb.continuous_trivT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_trivT

#check TopComb.continuous_trivS
/-- info: 'TopComb.continuous_trivS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_trivS

#check TopComb.pairScale
/-- info: 'TopComb.pairScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairScale

#check TopComb.pairScale_pos
/-- info: 'TopComb.pairScale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairScale_pos

#check TopComb.norm_sq_pairScale
/-- info: 'TopComb.norm_sq_pairScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sq_pairScale

#check TopComb.pairScale_smul
/-- info: 'TopComb.pairScale_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairScale_smul

#check TopComb.pairScale_eq_one
/-- info: 'TopComb.pairScale_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairScale_eq_one

#check TopComb.continuous_pairScale
/-- info: 'TopComb.continuous_pairScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_pairScale

#check TopComb.norm_sq_add_pos
/-- info: 'TopComb.norm_sq_add_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sq_add_pos

#check TopComb.consTail
/-- info: 'TopComb.consTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.consTail

#check TopComb.consTail_zeroCons
/-- info: 'TopComb.consTail_zeroCons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.consTail_zeroCons

#check TopComb.zeroCons_consTail
/-- info: 'TopComb.zeroCons_consTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroCons_consTail

#check TopComb.continuous_consTail
/-- info: 'TopComb.continuous_consTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_consTail

#check TopComb.norm_zeroCons
/-- info: 'TopComb.norm_zeroCons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_zeroCons

#check TopComb.norm_consTail
/-- info: 'TopComb.norm_consTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_consTail

#check TopComb.norm_sphereBasePoint
/-- info: 'TopComb.norm_sphereBasePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sphereBasePoint

#check TopComb.tangentPairsSet
/-- info: 'TopComb.tangentPairsSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tangentPairsSet

#check TopComb.TangentPairs
/-- info: 'TopComb.TangentPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentPairs

#check TopComb.trivT_pos
/-- info: 'TopComb.trivT_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivT_pos

#check TopComb.trivS_pos
/-- info: 'TopComb.trivS_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivS_pos

#check TopComb.norm_sq_tangentPairsTo
/-- info: 'TopComb.norm_sq_tangentPairsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sq_tangentPairsTo

#check TopComb.tangentPairsTo
/-- info: 'TopComb.tangentPairsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tangentPairsTo

#check TopComb.mem_tangentPairsSet_of
/-- info: 'TopComb.mem_tangentPairsSet_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_tangentPairsSet_of

#check TopComb.tangentPairsOf
/-- info: 'TopComb.tangentPairsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tangentPairsOf

#check TopComb.tangentPairsOf_tangentPairsTo
/-- info: 'TopComb.tangentPairsOf_tangentPairsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tangentPairsOf_tangentPairsTo

#check TopComb.tangentPairsTo_tangentPairsOf
/-- info: 'TopComb.tangentPairsTo_tangentPairsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tangentPairsTo_tangentPairsOf

#check TopComb.continuous_tangentPairsTo
/-- info: 'TopComb.continuous_tangentPairsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_tangentPairsTo

#check TopComb.continuous_tangentPairsOf
/-- info: 'TopComb.continuous_tangentPairsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_tangentPairsOf

#check TopComb.tangentPairsHomeomorph
/-- info: 'TopComb.tangentPairsHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tangentPairsHomeomorph

#check TopComb.stabilizerMulActionRoundSphere
/-- info: 'TopComb.stabilizerMulActionRoundSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizerMulActionRoundSphere

#check TopComb.mem_tangentPairsSet_smul
/-- info: 'TopComb.mem_tangentPairsSet_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_tangentPairsSet_smul

#check TopComb.twistedRoundTo
/-- info: 'TopComb.twistedRoundTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedRoundTo

#check TopComb.twistedRoundTo_mk
/-- info: 'TopComb.twistedRoundTo_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedRoundTo_mk

#check TopComb.twistedRoundTo_injective
/-- info: 'TopComb.twistedRoundTo_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedRoundTo_injective

#check TopComb.twistedRoundTo_surjective
/-- info: 'TopComb.twistedRoundTo_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedRoundTo_surjective

#check TopComb.continuous_twistedRoundTo
/-- info: 'TopComb.continuous_twistedRoundTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_twistedRoundTo

#check TopComb.twistedRoundHomeomorph
/-- info: 'TopComb.twistedRoundHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedRoundHomeomorph

#check TopComb.twistedSigmaOneHomeomorph
/-- info: 'TopComb.twistedSigmaOneHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedSigmaOneHomeomorph

#check TopComb.nonempty_homeomorph_twistedSigma_sphere_prod
/-- info: 'TopComb.nonempty_homeomorph_twistedSigma_sphere_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_twistedSigma_sphere_prod

/-! ## `SpecialOrthogonalOverDiskCross` -/

#check TopComb.specialToOrthogonal
/-- info: 'TopComb.specialToOrthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialToOrthogonal

#check TopComb.coe_specialToOrthogonal
/-- info: 'TopComb.coe_specialToOrthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_specialToOrthogonal

#check TopComb.specialToOrthogonal_injective
/-- info: 'TopComb.specialToOrthogonal_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialToOrthogonal_injective

#check TopComb.continuous_specialToOrthogonal
/-- info: 'TopComb.continuous_specialToOrthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_specialToOrthogonal

#check TopComb.det_orthogonalGroup
/-- info: 'TopComb.det_orthogonalGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_orthogonalGroup

#check TopComb.toSpecialOrthogonal
/-- info: 'TopComb.toSpecialOrthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toSpecialOrthogonal

#check TopComb.specialToOrthogonal_toSpecialOrthogonal
/-- info: 'TopComb.specialToOrthogonal_toSpecialOrthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialToOrthogonal_toSpecialOrthogonal

#check TopComb.cross3
/-- info: 'TopComb.cross3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cross3

#check TopComb.ofLp_cross3
/-- info: 'TopComb.ofLp_cross3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofLp_cross3

#check TopComb.inner_eq_dotProduct
/-- info: 'TopComb.inner_eq_dotProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_eq_dotProduct

#check TopComb.inner_cross3_self_left
/-- info: 'TopComb.inner_cross3_self_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_cross3_self_left

#check TopComb.inner_cross3_self_right
/-- info: 'TopComb.inner_cross3_self_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_cross3_self_right

#check TopComb.inner_cross3_cross3
/-- info: 'TopComb.inner_cross3_cross3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_cross3_cross3

#check TopComb.cross3_cross3
/-- info: 'TopComb.cross3_cross3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cross3_cross3

#check TopComb.cross3_add_left
/-- info: 'TopComb.cross3_add_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cross3_add_left

#check TopComb.cross3_smul_left
/-- info: 'TopComb.cross3_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cross3_smul_left

#check TopComb.cross3_self
/-- info: 'TopComb.cross3_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cross3_self

#check TopComb.continuous_cross3
/-- info: 'TopComb.continuous_cross3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_cross3

#check TopComb.mulVec_cross
/-- info: 'TopComb.mulVec_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulVec_cross

#check TopComb.adjugate_specialOrthogonal
/-- info: 'TopComb.adjugate_specialOrthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.adjugate_specialOrthogonal

#check TopComb.specialOrthogonal_smul_cross3
/-- info: 'TopComb.specialOrthogonal_smul_cross3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialOrthogonal_smul_cross3

#check TopComb.quatMat
/-- info: 'TopComb.quatMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatMat

#check TopComb.quatMat_mulVec
/-- info: 'TopComb.quatMat_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatMat_mulVec

#check TopComb.quatMat_mul_transpose
/-- info: 'TopComb.quatMat_mul_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatMat_mul_transpose

#check TopComb.det_quatMat
/-- info: 'TopComb.det_quatMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_quatMat

#check TopComb.quatMat_mem
/-- info: 'TopComb.quatMat_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatMat_mem

#check TopComb.quatRotation
/-- info: 'TopComb.quatRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatRotation

#check TopComb.quatRotation_smul
/-- info: 'TopComb.quatRotation_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatRotation_smul

#check TopComb.quatRotation_conj
/-- info: 'TopComb.quatRotation_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatRotation_conj

#check TopComb.continuous_quatMat
/-- info: 'TopComb.continuous_quatMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_quatMat

/-! ## `SpecialOrthogonalOverDiskSigma` -/

#check TopComb.specialMulActionSigmaSpace
/-- info: 'TopComb.specialMulActionSigmaSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialMulActionSigmaSpace

#check TopComb.special_smul_sigmaSpace
/-- info: 'TopComb.special_smul_sigmaSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.special_smul_sigmaSpace

#check TopComb.specialMulActionRoundSphere
/-- info: 'TopComb.specialMulActionRoundSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialMulActionRoundSphere

#check TopComb.reflectTwo
/-- info: 'TopComb.reflectTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reflectTwo

#check TopComb.det_reflectTwo
/-- info: 'TopComb.det_reflectTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_reflectTwo

#check TopComb.reflectTwo_smul_single
/-- info: 'TopComb.reflectTwo_smul_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reflectTwo_smul_single

#check TopComb.two_le_sigmaThree
/-- info: 'TopComb.two_le_sigmaThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_le_sigmaThree

#check TopComb.exists_det_neg_smul_eq
/-- info: 'TopComb.exists_det_neg_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_det_neg_smul_eq

#check TopComb.exists_det_neg_smul_eq_sigmaSpace
/-- info: 'TopComb.exists_det_neg_smul_eq_sigmaSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_det_neg_smul_eq_sigmaSpace

#check TopComb.exists_specialOrthogonal_smul_eq
/-- info: 'TopComb.exists_specialOrthogonal_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_specialOrthogonal_smul_eq

#check TopComb.orbit_specialOrthogonal_sigmaSpace
/-- info: 'TopComb.orbit_specialOrthogonal_sigmaSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbit_specialOrthogonal_sigmaSpace

#check TopComb.specialOrbitHomeomorph
/-- info: 'TopComb.specialOrbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialOrbitHomeomorph

#check TopComb.specialOrbitHomeomorph_mk
/-- info: 'TopComb.specialOrbitHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialOrbitHomeomorph_mk

#check TopComb.spinAxis
/-- info: 'TopComb.spinAxis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinAxis

#check TopComb.spinAxis_norm
/-- info: 'TopComb.spinAxis_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinAxis_norm

#check TopComb.spinRotation
/-- info: 'TopComb.spinRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinRotation

#check TopComb.spinRotation_smul_apply
/-- info: 'TopComb.spinRotation_smul_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinRotation_smul_apply

#check TopComb.continuous_spinRotation
/-- info: 'TopComb.continuous_spinRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_spinRotation

#check TopComb.quatRotation_congr
/-- info: 'TopComb.quatRotation_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatRotation_congr

#check TopComb.spinAxis_smul
/-- info: 'TopComb.spinAxis_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinAxis_smul

#check TopComb.spinRotation_conj
/-- info: 'TopComb.spinRotation_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinRotation_conj

#check TopComb.spinMap
/-- info: 'TopComb.spinMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinMap

#check TopComb.spinInvMap
/-- info: 'TopComb.spinInvMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinInvMap

#check TopComb.spinRotation_spinMap
/-- info: 'TopComb.spinRotation_spinMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinRotation_spinMap

#check TopComb.spinRotation_spinInvMap
/-- info: 'TopComb.spinRotation_spinInvMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinRotation_spinInvMap

#check TopComb.spinInvMap_spinMap
/-- info: 'TopComb.spinInvMap_spinMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinInvMap_spinMap

#check TopComb.spinMap_spinInvMap
/-- info: 'TopComb.spinMap_spinInvMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinMap_spinInvMap

#check TopComb.spinMap_smul
/-- info: 'TopComb.spinMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinMap_smul

#check TopComb.continuous_spinMap
/-- info: 'TopComb.continuous_spinMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_spinMap

#check TopComb.continuous_spinInvMap
/-- info: 'TopComb.continuous_spinInvMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_spinInvMap

#check TopComb.spinMap_torus
/-- info: 'TopComb.spinMap_torus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinMap_torus

#check TopComb.spinInvMap_torus
/-- info: 'TopComb.spinInvMap_torus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinInvMap_torus

#check TopComb.spinInl
/-- info: 'TopComb.spinInl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinInl

#check TopComb.spinInvInl
/-- info: 'TopComb.spinInvInl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinInvInl

#check TopComb.sigmaInr
/-- info: 'TopComb.sigmaInr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaInr

#check TopComb.spinInl_torus
/-- info: 'TopComb.spinInl_torus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinInl_torus

#check TopComb.spinInvInl_torus
/-- info: 'TopComb.spinInvInl_torus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinInvInl_torus

#check TopComb.spinShift
/-- info: 'TopComb.spinShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinShift

#check TopComb.spinUnshift
/-- info: 'TopComb.spinUnshift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinUnshift

#check TopComb.spinShift_inl
/-- info: 'TopComb.spinShift_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinShift_inl

#check TopComb.spinShift_inr
/-- info: 'TopComb.spinShift_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinShift_inr

#check TopComb.spinUnshift_inl
/-- info: 'TopComb.spinUnshift_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinUnshift_inl

#check TopComb.spinUnshift_inr
/-- info: 'TopComb.spinUnshift_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinUnshift_inr

#check TopComb.specialSigmaShift
/-- info: 'TopComb.specialSigmaShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialSigmaShift

#check TopComb.nonempty_equivariantHomeomorph_sigmaSpace_special
/-- info: 'TopComb.nonempty_equivariantHomeomorph_sigmaSpace_special' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equivariantHomeomorph_sigmaSpace_special

#check TopComb.specialOneEquiv
/-- info: 'TopComb.specialOneEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialOneEquiv

#check TopComb.nonempty_equivariantHomeomorph_sigmaSpace_roundSphere
/-- info: 'TopComb.nonempty_equivariantHomeomorph_sigmaSpace_roundSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equivariantHomeomorph_sigmaSpace_roundSphere

/-! ## `SpecialOrthogonalOverDiskBrieskorn` -/

#check TopComb.nonempty_homeomorph_sigmaSpace_sphere
/-- info: 'TopComb.nonempty_homeomorph_sigmaSpace_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_sigmaSpace_sphere

#check TopComb.nonempty_homeomorph_brieskorn_sphere
/-- info: 'TopComb.nonempty_homeomorph_brieskorn_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_brieskorn_sphere
