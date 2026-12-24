module

import TopComb.LieGroups.AbelianSplitting.Basic
import TopComb.LieGroups.AbelianSplitting.IrreducibleRepresentations
import TopComb.LieGroups.AbelianSplitting.LowDimensional
import TopComb.TransformationGroups.HomogeneousExamples.Basic
import TopComb.TransformationGroups.HomogeneousExamples.Flags
import TopComb.TransformationGroups.HomogeneousExamples.Grassmann
import TopComb.TransformationGroups.HomogeneousExamples.HyperbolicQuadric
import TopComb.TransformationGroups.HomogeneousExamples.LorentzGroup
import TopComb.TransformationGroups.HomogeneousExamples.ProjectiveFixedPoints
import TopComb.TransformationGroups.HomogeneousExamples.ProjectiveOrbitSpaces
import TopComb.TransformationGroups.HomogeneousExamples.SigmaCompact
import TopComb.TransformationGroups.InvariantPolynomials.Basic

/-!
# Audit: homogeneous spaces, invariant polynomials, abelian groups and projective spaces

The axioms used by the results behind the examples in Chapter I, Section 2, of T. tom Dieck,
*Transformation Groups*: spheres, Stiefel, Grassmann and flag manifolds and hyperbolic space as
homogeneous spaces, finite generation of invariant polynomials, compact abelian Lie groups and
their representations, and group actions on projective spaces.
-/

/-! ### `TopComb.LieGroups.AbelianSplitting.Basic` -/

#check @TopComb.exists_circle_zpow_eq
/-- info: 'TopComb.exists_circle_zpow_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_circle_zpow_eq

#check @TopComb.exists_extend_monoidHom_pi_circle
/-- info: 'TopComb.exists_extend_monoidHom_pi_circle'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extend_monoidHom_pi_circle

#check @TopComb.exists_continuousMulEquiv_pi_circle_prod_of_isOpen
/-- info: 'TopComb.exists_continuousMulEquiv_pi_circle_prod_of_isOpen'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuousMulEquiv_pi_circle_prod_of_isOpen

#check @TopComb.exists_continuousMulEquiv_pi_circle_prod_finite
/-- info: 'TopComb.exists_continuousMulEquiv_pi_circle_prod_finite'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuousMulEquiv_pi_circle_prod_finite

/-! ### `TopComb.LieGroups.AbelianSplitting.IrreducibleRepresentations` -/

#check @TopComb.exists_isInternal_isIrreducible
/-- info: 'TopComb.exists_isInternal_isIrreducible'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isInternal_isIrreducible

#check @TopComb.apply_mul_eq_of_finrank_le_one
/-- info: 'TopComb.apply_mul_eq_of_finrank_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apply_mul_eq_of_finrank_le_one

#check @TopComb.exists_isIrreducible_one_lt_finrank
/-- info: 'TopComb.exists_isIrreducible_one_lt_finrank'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isIrreducible_one_lt_finrank

#check @TopComb.exists_field_linearEquiv
/-- info: 'TopComb.exists_field_linearEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_field_linearEquiv

#check @TopComb.norm_eq_one_of_continuous_of_compactSpace
/-- info: 'TopComb.norm_eq_one_of_continuous_of_compactSpace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_eq_one_of_continuous_of_compactSpace

#check @TopComb.exists_real_sign_or_circle_character
/-- info: 'TopComb.exists_real_sign_or_circle_character'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_real_sign_or_circle_character

/-! ### `TopComb.LieGroups.AbelianSplitting.LowDimensional` -/

#check @TopComb.compactSymplecticGroup
/-- info: 'TopComb.compactSymplecticGroup'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSymplecticGroup

#check @TopComb.mem_compactSymplecticGroup_iff
/-- info: 'TopComb.mem_compactSymplecticGroup_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_compactSymplecticGroup_iff

#check @TopComb.transpose_mul_J_mul_eq_det_smul
/-- info: 'TopComb.transpose_mul_J_mul_eq_det_smul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transpose_mul_J_mul_eq_det_smul

#check @TopComb.mem_compactSymplecticGroup_one_iff
/-- info: 'TopComb.mem_compactSymplecticGroup_one_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_compactSymplecticGroup_one_iff

#check @TopComb.compactSymplecticOneEquiv
/-- info: 'TopComb.compactSymplecticOneEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSymplecticOneEquiv

#check @TopComb.circleRotationMatrix
/-- info: 'TopComb.circleRotationMatrix'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleRotationMatrix

#check @TopComb.circleRotationMatrix_mem
/-- info: 'TopComb.circleRotationMatrix_mem'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleRotationMatrix_mem

#check @TopComb.circleSpecialOrthogonalEquiv
/-- info: 'TopComb.circleSpecialOrthogonalEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleSpecialOrthogonalEquiv

#check @TopComb.coe_circleSpecialOrthogonalEquiv
/-- info: 'TopComb.coe_circleSpecialOrthogonalEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_circleSpecialOrthogonalEquiv

/-! ### `TopComb.TransformationGroups.HomogeneousExamples.Basic` -/

#check @TopComb.homogeneousSpaceEquivariantHomeomorph
/-- info: 'TopComb.homogeneousSpaceEquivariantHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homogeneousSpaceEquivariantHomeomorph

#check @TopComb.homogeneousSpaceEquivariantHomeomorph_mk
/-- info: 'TopComb.homogeneousSpaceEquivariantHomeomorph_mk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homogeneousSpaceEquivariantHomeomorph_mk

#check @TopComb.fromBlocksOneEquivRange
/-- info: 'TopComb.fromBlocksOneEquivRange'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fromBlocksOneEquivRange

#check @TopComb.stabilizer_standardFrame
/-- info: 'TopComb.stabilizer_standardFrame'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_standardFrame

#check @TopComb.stiefelEquivariantHomeomorph
/-- info: 'TopComb.stiefelEquivariantHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stiefelEquivariantHomeomorph

#check @TopComb.stiefelEquivariantHomeomorph_mk
/-- info: 'TopComb.stiefelEquivariantHomeomorph_mk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stiefelEquivariantHomeomorph_mk

#check @TopComb.ofLp_unitaryGroup_smul
/-- info: 'TopComb.ofLp_unitaryGroup_smul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofLp_unitaryGroup_smul

#check @TopComb.norm_unitaryGroup_smul
/-- info: 'TopComb.norm_unitaryGroup_smul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_unitaryGroup_smul

#check @TopComb.continuousSMul_unitaryGroup_euclideanSpace
/-- info: 'TopComb.continuousSMul_unitaryGroup_euclideanSpace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_unitaryGroup_euclideanSpace

#check @TopComb.coe_unitarySphere_smul
/-- info: 'TopComb.coe_unitarySphere_smul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_unitarySphere_smul

#check @TopComb.continuousSMul_unitarySphere
/-- info: 'TopComb.continuousSMul_unitarySphere'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_unitarySphere

#check @TopComb.unitarySphereBasePoint
/-- info: 'TopComb.unitarySphereBasePoint'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitarySphereBasePoint

#check @TopComb.unitVectorFrame
/-- info: 'TopComb.unitVectorFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitVectorFrame

#check @TopComb.unitVectorFrame_injective
/-- info: 'TopComb.unitVectorFrame_injective'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitVectorFrame_injective

#check @TopComb.unitVectorFrame_smul
/-- info: 'TopComb.unitVectorFrame_smul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitVectorFrame_smul

#check @TopComb.unitVectorFrame_basePoint
/-- info: 'TopComb.unitVectorFrame_basePoint'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitVectorFrame_basePoint

#check @TopComb.isPretransitive_unitarySphere
/-- info: 'TopComb.isPretransitive_unitarySphere'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPretransitive_unitarySphere

#check @TopComb.stabilizer_unitarySphereBasePoint
/-- info: 'TopComb.stabilizer_unitarySphereBasePoint'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_unitarySphereBasePoint

#check @TopComb.unitarySphereEquivariantHomeomorph
/-- info: 'TopComb.unitarySphereEquivariantHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitarySphereEquivariantHomeomorph

#check @TopComb.unitarySphereEquivariantHomeomorph_mk
/-- info: 'TopComb.unitarySphereEquivariantHomeomorph_mk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitarySphereEquivariantHomeomorph_mk

/-! ### `TopComb.TransformationGroups.HomogeneousExamples.Flags` -/

#check @TopComb.flags_gl_smul_apply
/-- info: 'TopComb.flags_gl_smul_apply'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flags_gl_smul_apply

#check @TopComb.flags_unitary_smul_apply
/-- info: 'TopComb.flags_unitary_smul_apply'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flags_unitary_smul_apply

#check @TopComb.standardFlag
/-- info: 'TopComb.standardFlag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.standardFlag

#check @TopComb.smul_standardFlag_eq_iff
/-- info: 'TopComb.smul_standardFlag_eq_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_standardFlag_eq_iff

#check @TopComb.stabilizer_standardFlag
/-- info: 'TopComb.stabilizer_standardFlag'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_standardFlag

#check @TopComb.stabilizer_unitary_standardFlag
/-- info: 'TopComb.stabilizer_unitary_standardFlag'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_unitary_standardFlag

#check @TopComb.flagSubspace
/-- info: 'TopComb.flagSubspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flagSubspace

#check @TopComb.mem_flagSubspace_iff
/-- info: 'TopComb.mem_flagSubspace_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_flagSubspace_iff

#check @TopComb.flagSubspace_mono
/-- info: 'TopComb.flagSubspace_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flagSubspace_mono

#check @TopComb.finrank_flagSubspace
/-- info: 'TopComb.finrank_flagSubspace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_flagSubspace

#check @TopComb.exists_unit_mem_flagSubspace
/-- info: 'TopComb.exists_unit_mem_flagSubspace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_unit_mem_flagSubspace

#check @TopComb.exists_unitary_flag_eq
/-- info: 'TopComb.exists_unitary_flag_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_unitary_flag_eq

#check @TopComb.flagsUnitaryEquivariantHomeomorph
/-- info: 'TopComb.flagsUnitaryEquivariantHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flagsUnitaryEquivariantHomeomorph

#check @TopComb.flagsUnitaryEquivariantHomeomorph_mk
/-- info: 'TopComb.flagsUnitaryEquivariantHomeomorph_mk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flagsUnitaryEquivariantHomeomorph_mk

#check @TopComb.flagsGLEquivariantHomeomorph
/-- info: 'TopComb.flagsGLEquivariantHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flagsGLEquivariantHomeomorph

#check @TopComb.flagsGLEquivariantHomeomorph_mk
/-- info: 'TopComb.flagsGLEquivariantHomeomorph_mk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flagsGLEquivariantHomeomorph_mk

/-! ### `TopComb.TransformationGroups.HomogeneousExamples.Grassmann` -/

#check @TopComb.grassmannianImage
/-- info: 'TopComb.grassmannianImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.grassmannianImage

#check @TopComb.coe_grassmannianImage
/-- info: 'TopComb.coe_grassmannianImage'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_grassmannianImage

#check @TopComb.coe_grassmannian_gl_smul
/-- info: 'TopComb.coe_grassmannian_gl_smul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_grassmannian_gl_smul

#check @TopComb.coe_grassmannian_unitary_smul
/-- info: 'TopComb.coe_grassmannian_unitary_smul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_grassmannian_unitary_smul

#check @TopComb.continuous_grassmannian_gl_smul
/-- info: 'TopComb.continuous_grassmannian_gl_smul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_grassmannian_gl_smul

#check @TopComb.continuous_unitary_toUnits
/-- info: 'TopComb.continuous_unitary_toUnits'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_unitary_toUnits

#check @TopComb.standardPlane
/-- info: 'TopComb.standardPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.standardPlane

#check @TopComb.mem_standardPlane_iff
/-- info: 'TopComb.mem_standardPlane_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_standardPlane_iff

#check @TopComb.grassmannian_smul_eq_iff
/-- info: 'TopComb.grassmannian_smul_eq_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.grassmannian_smul_eq_iff

#check @TopComb.smul_standardPlane_eq_iff
/-- info: 'TopComb.smul_standardPlane_eq_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_standardPlane_eq_iff

#check @TopComb.unitaryBlockSum
/-- info: 'TopComb.unitaryBlockSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryBlockSum

#check @TopComb.coe_unitaryBlockSum
/-- info: 'TopComb.coe_unitaryBlockSum'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_unitaryBlockSum

#check @TopComb.unitaryBlockSum_injective
/-- info: 'TopComb.unitaryBlockSum_injective'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryBlockSum_injective

#check @TopComb.continuous_unitaryBlockSum
/-- info: 'TopComb.continuous_unitaryBlockSum'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_unitaryBlockSum

#check @TopComb.unitaryBlockSumEquivRange
/-- info: 'TopComb.unitaryBlockSumEquivRange'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryBlockSumEquivRange

#check @TopComb.mem_range_unitaryBlockSum_iff
/-- info: 'TopComb.mem_range_unitaryBlockSum_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_unitaryBlockSum_iff

#check @TopComb.stabilizer_standardPlane
/-- info: 'TopComb.stabilizer_standardPlane'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_standardPlane

#check @TopComb.exists_unitary_smul_standardPlane
/-- info: 'TopComb.exists_unitary_smul_standardPlane'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_unitary_smul_standardPlane

#check @TopComb.grassmannianEquivariantHomeomorph
/-- info: 'TopComb.grassmannianEquivariantHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.grassmannianEquivariantHomeomorph

#check @TopComb.grassmannianEquivariantHomeomorph_mk
/-- info: 'TopComb.grassmannianEquivariantHomeomorph_mk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.grassmannianEquivariantHomeomorph_mk

/-! ### `TopComb.TransformationGroups.HomogeneousExamples.HyperbolicQuadric` -/

#check @TopComb.connectedComponent_eq_preimage_singleton
/-- info: 'TopComb.connectedComponent_eq_preimage_singleton'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connectedComponent_eq_preimage_singleton

#check @TopComb.card_connectedComponents_eq_card
/-- info: 'TopComb.card_connectedComponents_eq_card'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_connectedComponents_eq_card

#check @TopComb.continuous_lorentzSq
/-- info: 'TopComb.continuous_lorentzSq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_lorentzSq

#check @TopComb.isClosed_lorentzSheet
/-- info: 'TopComb.isClosed_lorentzSheet'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_lorentzSheet

#check @TopComb.continuous_generalLinearGroup_apply
/-- info: 'TopComb.continuous_generalLinearGroup_apply'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_generalLinearGroup_apply

#check @TopComb.isClosed_lorentzGroup
/-- info: 'TopComb.isClosed_lorentzGroup'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_lorentzGroup

#check @TopComb.lorentzGroup_time_ne_zero
/-- info: 'TopComb.lorentzGroup_time_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzGroup_time_ne_zero

#check @TopComb.isClosed_properLorentzGroup
/-- info: 'TopComb.isClosed_properLorentzGroup'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_properLorentzGroup

#check @TopComb.lorentzQuadricMulAction
/-- info: 'TopComb.lorentzQuadricMulAction'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzQuadricMulAction

#check @TopComb.coe_lorentzQuadric_smul
/-- info: 'TopComb.coe_lorentzQuadric_smul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_lorentzQuadric_smul

#check @TopComb.lorentzSheetMulAction
/-- info: 'TopComb.lorentzSheetMulAction'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzSheetMulAction

#check @TopComb.coe_lorentzSheet_smul
/-- info: 'TopComb.coe_lorentzSheet_smul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_lorentzSheet_smul

#check @TopComb.isPretransitive_lorentzSheet
/-- info: 'TopComb.isPretransitive_lorentzSheet'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPretransitive_lorentzSheet

#check @TopComb.neg_one_mem_lorentzGroup
/-- info: 'TopComb.neg_one_mem_lorentzGroup'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neg_one_mem_lorentzGroup

#check @TopComb.isPretransitive_lorentzQuadric
/-- info: 'TopComb.isPretransitive_lorentzQuadric'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPretransitive_lorentzQuadric

#check @TopComb.rotationToGL
/-- info: 'TopComb.rotationToGL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotationToGL

#check @TopComb.coe_rotationToGL
/-- info: 'TopComb.coe_rotationToGL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_rotationToGL

#check @TopComb.rotationToGL_mem
/-- info: 'TopComb.rotationToGL_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotationToGL_mem

#check @TopComb.rotationToLorentz
/-- info: 'TopComb.rotationToLorentz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotationToLorentz

#check @TopComb.continuous_rotationToLorentz
/-- info: 'TopComb.continuous_rotationToLorentz'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_rotationToLorentz

#check @TopComb.rotationToLorentz_injective
/-- info: 'TopComb.rotationToLorentz_injective'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotationToLorentz_injective

#check @TopComb.rotationEquivRange
/-- info: 'TopComb.rotationEquivRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotationEquivRange

#check @TopComb.stabilizer_lorentzBasePoint
/-- info: 'TopComb.stabilizer_lorentzBasePoint'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_lorentzBasePoint

#check @TopComb.lorentzSheetEquivariantHomeomorph
/-- info: 'TopComb.lorentzSheetEquivariantHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzSheetEquivariantHomeomorph

#check @TopComb.lorentzSheetEquivariantHomeomorph_mk
/-- info: 'TopComb.lorentzSheetEquivariantHomeomorph_mk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzSheetEquivariantHomeomorph_mk

#check @TopComb.connectedSpace_lorentzSheet
/-- info: 'TopComb.connectedSpace_lorentzSheet'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connectedSpace_lorentzSheet

#check @TopComb.lorentzQuadricSign
/-- info: 'TopComb.lorentzQuadricSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzQuadricSign

#check @TopComb.continuous_lorentzQuadricSign
/-- info: 'TopComb.continuous_lorentzQuadricSign'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_lorentzQuadricSign

#check @TopComb.isPreconnected_lorentzQuadricSign
/-- info: 'TopComb.isPreconnected_lorentzQuadricSign'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_lorentzQuadricSign

#check @TopComb.connectedComponent_lorentzQuadric
/-- info: 'TopComb.connectedComponent_lorentzQuadric'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connectedComponent_lorentzQuadric

#check @TopComb.card_connectedComponents_lorentzQuadric
/-- info: 'TopComb.card_connectedComponents_lorentzQuadric'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_connectedComponents_lorentzQuadric

#check @TopComb.connectedSpace_properLorentzGroup
/-- info: 'TopComb.connectedSpace_properLorentzGroup'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connectedSpace_properLorentzGroup

#check @TopComb.lorentzGroup_det_eq
/-- info: 'TopComb.lorentzGroup_det_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzGroup_det_eq

#check @TopComb.lorentzGroupSign
/-- info: 'TopComb.lorentzGroupSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzGroupSign

#check @TopComb.continuous_lorentzGroupSign
/-- info: 'TopComb.continuous_lorentzGroupSign'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_lorentzGroupSign

#check @TopComb.inv_mul_mem_properLorentzGroup
/-- info: 'TopComb.inv_mul_mem_properLorentzGroup'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inv_mul_mem_properLorentzGroup

#check @TopComb.isPreconnected_lorentzGroupSign
/-- info: 'TopComb.isPreconnected_lorentzGroupSign'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_lorentzGroupSign

#check @TopComb.connectedComponent_one_lorentzGroup
/-- info: 'TopComb.connectedComponent_one_lorentzGroup'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connectedComponent_one_lorentzGroup

#check @TopComb.lorentzSq_single
/-- info: 'TopComb.lorentzSq_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzSq_single

#check @TopComb.lorentzReflection_single_time
/-- info: 'TopComb.lorentzReflection_single_time'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzReflection_single_time

#check @TopComb.lorentzReflection_basePoint_time
/-- info: 'TopComb.lorentzReflection_basePoint_time'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzReflection_basePoint_time

#check @TopComb.card_connectedComponents_lorentzGroup
/-- info: 'TopComb.card_connectedComponents_lorentzGroup'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_connectedComponents_lorentzGroup

#check @TopComb.card_connectedComponents_specialLorentzGroup
/-- info: 'TopComb.card_connectedComponents_specialLorentzGroup'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_connectedComponents_specialLorentzGroup

/-! ### `TopComb.TransformationGroups.HomogeneousExamples.LorentzGroup` -/

#check @TopComb.lorentzForm
/-- info: 'TopComb.lorentzForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzForm

#check @TopComb.lorentzSq
/-- info: 'TopComb.lorentzSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzSq

#check @TopComb.lorentzForm_self
/-- info: 'TopComb.lorentzForm_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzForm_self

#check @TopComb.lorentzForm_comm
/-- info: 'TopComb.lorentzForm_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzForm_comm

#check @TopComb.lorentzSq_add_smul
/-- info: 'TopComb.lorentzSq_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzSq_add_smul

#check @TopComb.hasDerivAt_lorentzSq
/-- info: 'TopComb.hasDerivAt_lorentzSq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasDerivAt_lorentzSq

#check @TopComb.lorentzQuadric
/-- info: 'TopComb.lorentzQuadric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzQuadric

#check @TopComb.lorentzSheet
/-- info: 'TopComb.lorentzSheet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzSheet

#check @TopComb.time_sq_of_mem_lorentzQuadric
/-- info: 'TopComb.time_sq_of_mem_lorentzQuadric'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.time_sq_of_mem_lorentzQuadric

#check @TopComb.one_le_time_sq
/-- info: 'TopComb.one_le_time_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_le_time_sq

#check @TopComb.time_ne_zero
/-- info: 'TopComb.time_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.time_ne_zero

#check @TopComb.mem_lorentzSheet_iff
/-- info: 'TopComb.mem_lorentzSheet_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_lorentzSheet_iff

#check @TopComb.lorentzForm_neg_iff
/-- info: 'TopComb.lorentzForm_neg_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzForm_neg_iff

#check @TopComb.lorentzSq_pos_of_tangent
/-- info: 'TopComb.lorentzSq_pos_of_tangent'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzSq_pos_of_tangent

#check @TopComb.lorentzGroup
/-- info: 'TopComb.lorentzGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzGroup

#check @TopComb.lorentzForm_mulVec
/-- info: 'TopComb.lorentzForm_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzForm_mulVec

#check @TopComb.lorentzBasePoint
/-- info: 'TopComb.lorentzBasePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzBasePoint

#check @TopComb.lorentzBasePoint_mem_quadric
/-- info: 'TopComb.lorentzBasePoint_mem_quadric'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzBasePoint_mem_quadric

#check @TopComb.lorentzSq_basePoint_ne_zero
/-- info: 'TopComb.lorentzSq_basePoint_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzSq_basePoint_ne_zero

#check @TopComb.lorentzBasePoint_mem_sheet
/-- info: 'TopComb.lorentzBasePoint_mem_sheet'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzBasePoint_mem_sheet

#check @TopComb.lorentzForm_basePoint
/-- info: 'TopComb.lorentzForm_basePoint'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzForm_basePoint

#check @TopComb.mulVec_lorentzBasePoint
/-- info: 'TopComb.mulVec_lorentzBasePoint'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulVec_lorentzBasePoint

#check @TopComb.mulVec_mem_lorentzQuadric
/-- info: 'TopComb.mulVec_mem_lorentzQuadric'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulVec_mem_lorentzQuadric

#check @TopComb.inv_mul_time_pos_iff
/-- info: 'TopComb.inv_mul_time_pos_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inv_mul_time_pos_iff

#check @TopComb.orthochronousGroup
/-- info: 'TopComb.orthochronousGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthochronousGroup

#check @TopComb.specialLorentzGroup
/-- info: 'TopComb.specialLorentzGroup'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialLorentzGroup

#check @TopComb.properLorentzGroup
/-- info: 'TopComb.properLorentzGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.properLorentzGroup

#check @TopComb.mem_specialLorentzGroup_iff
/-- info: 'TopComb.mem_specialLorentzGroup_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_specialLorentzGroup_iff

#check @TopComb.mem_properLorentzGroup_iff
/-- info: 'TopComb.mem_properLorentzGroup_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_properLorentzGroup_iff

#check @TopComb.mem_orthochronousGroup_iff
/-- info: 'TopComb.mem_orthochronousGroup_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_orthochronousGroup_iff

#check @TopComb.lorentzReflectionMatrix
/-- info: 'TopComb.lorentzReflectionMatrix'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzReflectionMatrix

#check @TopComb.lorentzReflectionMatrix_mulVec
/-- info: 'TopComb.lorentzReflectionMatrix_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzReflectionMatrix_mulVec

#check @TopComb.det_lorentzReflectionMatrix
/-- info: 'TopComb.det_lorentzReflectionMatrix'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_lorentzReflectionMatrix

#check @TopComb.lorentzReflection
/-- info: 'TopComb.lorentzReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzReflection

#check @TopComb.coe_lorentzReflection
/-- info: 'TopComb.coe_lorentzReflection'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_lorentzReflection

#check @TopComb.lorentzReflection_mem
/-- info: 'TopComb.lorentzReflection_mem'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzReflection_mem

#check @TopComb.lorentzSq_add_basePoint_ne_zero
/-- info: 'TopComb.lorentzSq_add_basePoint_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzSq_add_basePoint_ne_zero

#check @TopComb.lorentzBoost
/-- info: 'TopComb.lorentzBoost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzBoost

#check @TopComb.lorentzBoost_mulVec
/-- info: 'TopComb.lorentzBoost_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzBoost_mulVec

#check @TopComb.lorentzBoost_mem
/-- info: 'TopComb.lorentzBoost_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzBoost_mem

/-! ### `TopComb.TransformationGroups.HomogeneousExamples.ProjectiveFixedPoints` -/

#check @TopComb.representation_injective
/-- info: 'TopComb.representation_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.representation_injective

#check @TopComb.projectiveMulAction
/-- info: 'TopComb.projectiveMulAction'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projectiveMulAction

#check @TopComb.projectiveMulAction_smul_mk
/-- info: 'TopComb.projectiveMulAction_smul_mk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projectiveMulAction_smul_mk

#check @TopComb.submodule_projectiveMulAction_smul
/-- info: 'TopComb.submodule_projectiveMulAction_smul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.submodule_projectiveMulAction_smul

#check @TopComb.mem_fixedPoints_projective_iff
/-- info: 'TopComb.mem_fixedPoints_projective_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedPoints_projective_iff

#check @TopComb.fixedPointsEquivOneDimensional
/-- info: 'TopComb.fixedPointsEquivOneDimensional'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPointsEquivOneDimensional

#check @TopComb.coe_fixedPointsEquivOneDimensional
/-- info: 'TopComb.coe_fixedPointsEquivOneDimensional'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_fixedPointsEquivOneDimensional

#check @TopComb.fixedPoints_projective_eq_empty
/-- info: 'TopComb.fixedPoints_projective_eq_empty'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_projective_eq_empty

#check @TopComb.fixedPoints_projective_prod
/-- info: 'TopComb.fixedPoints_projective_prod'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_projective_prod

#check @TopComb.weightSubspace
/-- info: 'TopComb.weightSubspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weightSubspace

#check @TopComb.mem_weightSubspace_iff
/-- info: 'TopComb.mem_weightSubspace_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_weightSubspace_iff

#check @TopComb.iSupIndep_weightSubspace
/-- info: 'TopComb.iSupIndep_weightSubspace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iSupIndep_weightSubspace

#check @TopComb.rep_mem_submodule
/-- info: 'TopComb.rep_mem_submodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rep_mem_submodule

#check @TopComb.projectiveWeight
/-- info: 'TopComb.projectiveWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projectiveWeight

#check @TopComb.range_projectivization_map_subtype
/-- info: 'TopComb.range_projectivization_map_subtype'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_projectivization_map_subtype

#check @TopComb.exists_character_of_mem_fixedPoints
/-- info: 'TopComb.exists_character_of_mem_fixedPoints'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_character_of_mem_fixedPoints

#check @TopComb.fixedPoints_projective_eq_iUnion
/-- info: 'TopComb.fixedPoints_projective_eq_iUnion'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_projective_eq_iUnion

#check @TopComb.pairwise_disjoint_projectiveWeight
/-- info: 'TopComb.pairwise_disjoint_projectiveWeight'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairwise_disjoint_projectiveWeight

#check @TopComb.finite_setOf_projectiveWeight_nonempty
/-- info: 'TopComb.finite_setOf_projectiveWeight_nonempty'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_setOf_projectiveWeight_nonempty

#check @TopComb.forall_line_mem_fixedPoints_iff
/-- info: 'TopComb.forall_line_mem_fixedPoints_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_line_mem_fixedPoints_iff

#check @TopComb.isClosed_projectiveWeight
/-- info: 'TopComb.isClosed_projectiveWeight'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_projectiveWeight

#check @TopComb.isOpen_projectiveWeight
/-- info: 'TopComb.isOpen_projectiveWeight'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_projectiveWeight

#check @TopComb.continuousSMul_projectiveMulAction
/-- info: 'TopComb.continuousSMul_projectiveMulAction'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_projectiveMulAction

/-! ### `TopComb.TransformationGroups.HomogeneousExamples.ProjectiveOrbitSpaces` -/

#check @TopComb.eq_one_of_sphere_smul_eq
/-- info: 'TopComb.eq_one_of_sphere_smul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_one_of_sphere_smul_eq

#check @TopComb.lineOfSphere
/-- info: 'TopComb.lineOfSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineOfSphere

#check @TopComb.lineOfSphere_surjective
/-- info: 'TopComb.lineOfSphere_surjective'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineOfSphere_surjective

#check @TopComb.lineOfSphere_eq_iff
/-- info: 'TopComb.lineOfSphere_eq_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineOfSphere_eq_iff

#check @TopComb.orbitSpaceHomeomorphOfLines
/-- info: 'TopComb.orbitSpaceHomeomorphOfLines'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitSpaceHomeomorphOfLines

#check @TopComb.sphereOrbitSpaceHomeomorph
/-- info: 'TopComb.sphereOrbitSpaceHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereOrbitSpaceHomeomorph

#check @TopComb.sphereOrbitSpaceHomeomorph_mk
/-- info: 'TopComb.sphereOrbitSpaceHomeomorph_mk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereOrbitSpaceHomeomorph_mk

#check @TopComb.antipodalOrbitSpaceHomeomorph
/-- info: 'TopComb.antipodalOrbitSpaceHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.antipodalOrbitSpaceHomeomorph

#check @TopComb.antipodalOrbitSpaceHomeomorph_mk
/-- info: 'TopComb.antipodalOrbitSpaceHomeomorph_mk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.antipodalOrbitSpaceHomeomorph_mk

#check @TopComb.eq_one_of_units_smul_eq
/-- info: 'TopComb.eq_one_of_units_smul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_one_of_units_smul_eq

#check @TopComb.nonzeroOrbitSpaceHomeomorph
/-- info: 'TopComb.nonzeroOrbitSpaceHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonzeroOrbitSpaceHomeomorph

#check @TopComb.nonzeroOrbitSpaceHomeomorph_mk
/-- info: 'TopComb.nonzeroOrbitSpaceHomeomorph_mk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonzeroOrbitSpaceHomeomorph_mk

/-! ### `TopComb.TransformationGroups.HomogeneousExamples.SigmaCompact` -/

#check @TopComb.homogeneousSpaceEquivariantHomeomorphOfSigmaCompact
/-- info: 'TopComb.homogeneousSpaceEquivariantHomeomorphOfSigmaCompact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homogeneousSpaceEquivariantHomeomorphOfSigmaCompact

#check @TopComb.homogeneousSpaceEquivariantHomeomorphOfSigmaCompact_mk
/-- info: 'TopComb.homogeneousSpaceEquivariantHomeomorphOfSigmaCompact_mk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homogeneousSpaceEquivariantHomeomorphOfSigmaCompact_mk

#check @TopComb.specialOrthogonalSubgroupTwo
/-- info: 'TopComb.specialOrthogonalSubgroupTwo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialOrthogonalSubgroupTwo

#check @TopComb.mem_specialOrthogonalSubgroupTwo_iff
/-- info: 'TopComb.mem_specialOrthogonalSubgroupTwo_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_specialOrthogonalSubgroupTwo_iff

#check @TopComb.stabilizer_upperHalfPlane_I
/-- info: 'TopComb.stabilizer_upperHalfPlane_I'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_upperHalfPlane_I

#check @TopComb.upperHalfPlaneEquivariantHomeomorph
/-- info: 'TopComb.upperHalfPlaneEquivariantHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.upperHalfPlaneEquivariantHomeomorph

#check @TopComb.upperHalfPlaneEquivariantHomeomorph_mk
/-- info: 'TopComb.upperHalfPlaneEquivariantHomeomorph_mk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.upperHalfPlaneEquivariantHomeomorph_mk

/-! ### `TopComb.TransformationGroups.InvariantPolynomials.Basic` -/

#check @TopComb.polynomialFunctions
/-- info: 'TopComb.polynomialFunctions'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.polynomialFunctions

#check @TopComb.dual_mem_polynomialFunctions
/-- info: 'TopComb.dual_mem_polynomialFunctions'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dual_mem_polynomialFunctions

#check @TopComb.coordinatePolynomial
/-- info: 'TopComb.coordinatePolynomial'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coordinatePolynomial

#check @TopComb.coordinatePolynomial_apply
/-- info: 'TopComb.coordinatePolynomial_apply'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coordinatePolynomial_apply

#check @TopComb.range_coordinatePolynomial
/-- info: 'TopComb.range_coordinatePolynomial'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_coordinatePolynomial

#check @TopComb.coordinatePolynomial_injective
/-- info: 'TopComb.coordinatePolynomial_injective'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coordinatePolynomial_injective

#check @TopComb.coordinatePolynomial_homogeneousComponent_smul
/-- info: 'TopComb.coordinatePolynomial_homogeneousComponent_smul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coordinatePolynomial_homogeneousComponent_smul

#check @TopComb.coordinatePolynomial_smul_eq_eval
/-- info: 'TopComb.coordinatePolynomial_smul_eq_eval'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coordinatePolynomial_smul_eq_eval

#check @TopComb.homogeneousComponent_eq_of_forall_smul_eq
/-- info: 'TopComb.homogeneousComponent_eq_of_forall_smul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homogeneousComponent_eq_of_forall_smul_eq

#check @TopComb.invariantFunctions
/-- info: 'TopComb.invariantFunctions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.invariantFunctions

#check @TopComb.mem_invariantFunctions_iff
/-- info: 'TopComb.mem_invariantFunctions_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_invariantFunctions_iff

#check @TopComb.invariantPolynomials
/-- info: 'TopComb.invariantPolynomials'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.invariantPolynomials

#check @TopComb.mem_invariantPolynomials_iff
/-- info: 'TopComb.mem_invariantPolynomials_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_invariantPolynomials_iff

#check @TopComb.exists_translate_eq_sum
/-- info: 'TopComb.exists_translate_eq_sum'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_translate_eq_sum

#check @TopComb.exists_average_mem_invariantPolynomials
/-- info: 'TopComb.exists_average_mem_invariantPolynomials'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_average_mem_invariantPolynomials

#check @TopComb.invariantPolynomials_fg
/-- info: 'TopComb.invariantPolynomials_fg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.invariantPolynomials_fg
