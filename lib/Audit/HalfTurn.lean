module

import TopComb.TransformationGroups.HalfTurnSpaceEquiv
import TopComb.TransformationGroups.HalfTurnRotation
import TopComb.TransformationGroups.HalfTurnPathClass
import TopComb.TransformationGroups.HalfTurnExhaust

/-! # Axiom audit of the library: the `O(n)`-spaces `W(φ)` over `D²` and half turns

Prints the main statements on the `O(n)`-spaces `W(φ)` over the disk `D²` glued from two copies
of `S^{n-1} × D^n` along a self-equivalence `φ` of `S^{n-1} × S^{n-1}` over `I`, on the rotations
`φ^k ↦ f^k`, on `π₁(O(2), O(1) × O(1), e)/ℤ₂ ≅ ℤ₊`, on the number of half turns of `φ` and
on the classification of the spaces `W(φ)` and `Σ_k` over `D²` for Example V.7.4 of Bredon's
*Introduction to Compact Transformation Groups*, and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/HalfTurn.lean`. -/

#check TopComb.halfTurnSpaceOver
/-- info: 'TopComb.halfTurnSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfTurnSpaceOver

#check TopComb.halfTurnSpaceOver_proj
/-- info: 'TopComb.halfTurnSpaceOver_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfTurnSpaceOver_proj

#check TopComb.sigmaSpaceOver_equivalent_halfTurnSpaceOver
/-- info: 'TopComb.sigmaSpaceOver_equivalent_halfTurnSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaSpaceOver_equivalent_halfTurnSpaceOver

#check TopComb.HalfTurnSpace.orbitTypeOf_eq
/-- info: 'TopComb.HalfTurnSpace.orbitTypeOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfTurnSpace.orbitTypeOf_eq

#check TopComb.HalfTurnSpace.exists_smul_eq_of_diskCoord_eq
/-- info: 'TopComb.HalfTurnSpace.exists_smul_eq_of_diskCoord_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfTurnSpace.exists_smul_eq_of_diskCoord_eq

#check TopComb.HalfTurnSpace.exists_diskCoord_eq
/-- info: 'TopComb.HalfTurnSpace.exists_diskCoord_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfTurnSpace.exists_diskCoord_eq

#check TopComb.HalfTurnSpace.instCompactSpace
/-- info: 'TopComb.HalfTurnSpace.instCompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfTurnSpace.instCompactSpace

#check TopComb.HalfTurnSpace.instT2Space
/-- info: 'TopComb.HalfTurnSpace.instT2Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfTurnSpace.instT2Space

#check TopComb.HalfTurnSpace.instContinuousSMul
/-- info: 'TopComb.HalfTurnSpace.instContinuousSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfTurnSpace.instContinuousSMul

#check TopComb.HalfTurnSpace.isEquivariantGluing
/-- info: 'TopComb.HalfTurnSpace.isEquivariantGluing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfTurnSpace.isEquivariantGluing

#check TopComb.mem_halfTurnGroup
/-- info: 'TopComb.mem_halfTurnGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_halfTurnGroup

#check TopComb.sigmaPhi_zpow_mem_halfTurnGroup
/-- info: 'TopComb.sigmaPhi_zpow_mem_halfTurnGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaPhi_zpow_mem_halfTurnGroup

#check TopComb.halfTurnSpaceHomeomorph
/-- info: 'TopComb.halfTurnSpaceHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfTurnSpaceHomeomorph

#check TopComb.halfTurnSpaceOver_equivalent_of_pieces
/-- info: 'TopComb.halfTurnSpaceOver_equivalent_of_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfTurnSpaceOver_equivalent_of_pieces

#check TopComb.pieceGroup.restrict
/-- info: 'TopComb.pieceGroup.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pieceGroup.restrict

#check TopComb.halfTurnSpaceOver_equivalent_mul
/-- info: 'TopComb.halfTurnSpaceOver_equivalent_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfTurnSpaceOver_equivalent_mul

#check TopComb.isotopyExtension
/-- info: 'TopComb.isotopyExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isotopyExtension

#check TopComb.continuous_halfTurnGroup_inv
/-- info: 'TopComb.continuous_halfTurnGroup_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_halfTurnGroup_inv

#check TopComb.continuous_halfTurnGroup_mul_right
/-- info: 'TopComb.continuous_halfTurnGroup_mul_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_halfTurnGroup_mul_right

#check TopComb.exists_restrict_eq_of_joined
/-- info: 'TopComb.exists_restrict_eq_of_joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_restrict_eq_of_joined

#check TopComb.halfTurnSpaceOver_equivalent_of_joined
/-- info: 'TopComb.halfTurnSpaceOver_equivalent_of_joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfTurnSpaceOver_equivalent_of_joined

#check TopComb.SigmaTorus.exists_smul_eq_of_inner_eq
/-- info: 'TopComb.SigmaTorus.exists_smul_eq_of_inner_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.exists_smul_eq_of_inner_eq

#check TopComb.intervalMap_torusSection
/-- info: 'TopComb.intervalMap_torusSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intervalMap_torusSection

#check TopComb.SigmaTorus.orbitTypeOf_eq
/-- info: 'TopComb.SigmaTorus.orbitTypeOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.orbitTypeOf_eq

#check TopComb.sigmaTorusSpaceOver
/-- info: 'TopComb.sigmaTorusSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaTorusSpaceOver

#check TopComb.sigmaTorusSpaceOver_proj
/-- info: 'TopComb.sigmaTorusSpaceOver_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaTorusSpaceOver_proj

#check TopComb.mem_halfTurnGroup_iff_proj
/-- info: 'TopComb.mem_halfTurnGroup_iff_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_halfTurnGroup_iff_proj

#check TopComb.intervalCollar
/-- info: 'TopComb.intervalCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intervalCollar

#check TopComb.intervalCollar_bottom
/-- info: 'TopComb.intervalCollar_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intervalCollar_bottom

#check TopComb.range_intervalCollar_bottom
/-- info: 'TopComb.range_intervalCollar_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_intervalCollar_bottom

#check TopComb.intervalOrbitStructure_bottom
/-- info: 'TopComb.intervalOrbitStructure_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intervalOrbitStructure_bottom

#check TopComb.intervalOrbitStructure_of_notMem
/-- info: 'TopComb.intervalOrbitStructure_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intervalOrbitStructure_of_notMem

#check TopComb.planeRotation_smul
/-- info: 'TopComb.planeRotation_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeRotation_smul

#check TopComb.planeRotation_add
/-- info: 'TopComb.planeRotation_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeRotation_add

#check TopComb.planeRotation_commute
/-- info: 'TopComb.planeRotation_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeRotation_commute

#check TopComb.planeRotation_mem_normalizer
/-- info: 'TopComb.planeRotation_mem_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeRotation_mem_normalizer

#check TopComb.planeRotation_pi_smul_sigmaE0
/-- info: 'TopComb.planeRotation_pi_smul_sigmaE0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeRotation_pi_smul_sigmaE0

#check TopComb.sigmaPhi_torusSection
/-- info: 'TopComb.sigmaPhi_torusSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaPhi_torusSection

#check TopComb.sigmaPhi_zpow_torusSection
/-- info: 'TopComb.sigmaPhi_zpow_torusSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaPhi_zpow_torusSection

#check TopComb.sigmaPhi_zpow_smul_torusSection
/-- info: 'TopComb.sigmaPhi_zpow_smul_torusSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaPhi_zpow_smul_torusSection

#check TopComb.RelPathClass.instMulAction
/-- info: 'TopComb.RelPathClass.instMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelPathClass.instMulAction

#check TopComb.RelPathClass.smul_eq_of_joined
/-- info: 'TopComb.RelPathClass.smul_eq_of_joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelPathClass.smul_eq_of_joined

#check TopComb.O2.eq_rot
/-- info: 'TopComb.O2.eq_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.O2.eq_rot

#check TopComb.HalfTurnPath.halfTurns_eq_of_joined
/-- info: 'TopComb.HalfTurnPath.halfTurns_eq_of_joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfTurnPath.halfTurns_eq_of_joined

#check TopComb.HalfTurnPath.halfTurns_conj
/-- info: 'TopComb.HalfTurnPath.halfTurns_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfTurnPath.halfTurns_conj

#check TopComb.HalfTurnPath.joined_halfTurnPath
/-- info: 'TopComb.HalfTurnPath.joined_halfTurnPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfTurnPath.joined_halfTurnPath

#check TopComb.halfTurns_halfTurnPath
/-- info: 'TopComb.halfTurns_halfTurnPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfTurns_halfTurnPath

#check TopComb.RelPathClass.halfTurns_bijective
/-- info: 'TopComb.RelPathClass.halfTurns_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelPathClass.halfTurns_bijective

#check TopComb.RelPathClass.natAbs_halfTurns_smul
/-- info: 'TopComb.RelPathClass.natAbs_halfTurns_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelPathClass.natAbs_halfTurns_smul

#check TopComb.halfTurnClassEquiv
/-- info: 'TopComb.halfTurnClassEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfTurnClassEquiv

#check TopComb.halfTurnClassEquiv_symm_apply
/-- info: 'TopComb.halfTurnClassEquiv_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfTurnClassEquiv_symm_apply

#check TopComb.planeFlip
/-- info: 'TopComb.planeFlip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeFlip

#check TopComb.frameElt
/-- info: 'TopComb.frameElt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameElt

#check TopComb.eq_of_forall_orthogonalStabilizer_two
/-- info: 'TopComb.eq_of_forall_orthogonalStabilizer_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_forall_orthogonalStabilizer_two

#check TopComb.eq_of_forall_orthogonalStabilizer_one
/-- info: 'TopComb.eq_of_forall_orthogonalStabilizer_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_forall_orthogonalStabilizer_one

#check TopComb.IsHalfTurnFrame
/-- info: 'TopComb.IsHalfTurnFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHalfTurnFrame

#check TopComb.halfTurnGroup_ext_torusSection
/-- info: 'TopComb.halfTurnGroup_ext_torusSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfTurnGroup_ext_torusSection

#check TopComb.IsHalfTurnFrame.sin_eq_zero
/-- info: 'TopComb.IsHalfTurnFrame.sin_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHalfTurnFrame.sin_eq_zero

#check TopComb.exists_isHalfTurnFrame
/-- info: 'TopComb.exists_isHalfTurnFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isHalfTurnFrame

#check TopComb.exists_halfTurnCount
/-- info: 'TopComb.exists_halfTurnCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_halfTurnCount

#check TopComb.halfTurnCount
/-- info: 'TopComb.halfTurnCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfTurnCount

#check TopComb.IsHalfTurnFrame.sub_eq
/-- info: 'TopComb.IsHalfTurnFrame.sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHalfTurnFrame.sub_eq

#check TopComb.IsHalfTurnFrame.mul
/-- info: 'TopComb.IsHalfTurnFrame.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHalfTurnFrame.mul

#check TopComb.halfTurnCount_mul
/-- info: 'TopComb.halfTurnCount_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfTurnCount_mul

#check TopComb.isHalfTurnFrame_sigmaPhiPow
/-- info: 'TopComb.isHalfTurnFrame_sigmaPhiPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHalfTurnFrame_sigmaPhiPow

#check TopComb.halfTurnCount_sigmaPhiPow
/-- info: 'TopComb.halfTurnCount_sigmaPhiPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfTurnCount_sigmaPhiPow

#check TopComb.sigmaPiece_ext_crossSection
/-- info: 'TopComb.sigmaPiece_ext_crossSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaPiece_ext_crossSection

#check TopComb.halfTurnCount_restrict
/-- info: 'TopComb.halfTurnCount_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfTurnCount_restrict

#check TopComb.rotPieceFun
/-- info: 'TopComb.rotPieceFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotPieceFun

#check TopComb.rotPieceFun_sigmaCrossSection
/-- info: 'TopComb.rotPieceFun_sigmaCrossSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotPieceFun_sigmaCrossSection

#check TopComb.rotPiece
/-- info: 'TopComb.rotPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotPiece

#check TopComb.isHalfTurnFrame_restrict_rotPiece
/-- info: 'TopComb.isHalfTurnFrame_restrict_rotPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHalfTurnFrame_restrict_rotPiece

#check TopComb.flipPiece
/-- info: 'TopComb.flipPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flipPiece

#check TopComb.isHalfTurnFrame_restrict_flipPiece
/-- info: 'TopComb.isHalfTurnFrame_restrict_flipPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHalfTurnFrame_restrict_flipPiece

#check TopComb.arcExtend
/-- info: 'TopComb.arcExtend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.arcExtend

#check TopComb.continuous_arcExtend
/-- info: 'TopComb.continuous_arcExtend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_arcExtend

#check TopComb.arcExtend_arc
/-- info: 'TopComb.arcExtend_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.arcExtend_arc

#check TopComb.arcExtend_diameter
/-- info: 'TopComb.arcExtend_diameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.arcExtend_diameter

#check TopComb.HalfTurnSpace.inl_injective
/-- info: 'TopComb.HalfTurnSpace.inl_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfTurnSpace.inl_injective

#check TopComb.HalfTurnSpace.upperPiece
/-- info: 'TopComb.HalfTurnSpace.upperPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfTurnSpace.upperPiece

#check TopComb.HalfTurnSpace.lowerPiece
/-- info: 'TopComb.HalfTurnSpace.lowerPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfTurnSpace.lowerPiece

#check TopComb.HalfTurnSpace.restrict_upperPiece_mul
/-- info: 'TopComb.HalfTurnSpace.restrict_upperPiece_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfTurnSpace.restrict_upperPiece_mul

#check TopComb.abs_halfTurnCount_eq_of_equivalent
/-- info: 'TopComb.abs_halfTurnCount_eq_of_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.abs_halfTurnCount_eq_of_equivalent

#check TopComb.exists_piece_mul_eq_sigmaPhiPow
/-- info: 'TopComb.exists_piece_mul_eq_sigmaPhiPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_piece_mul_eq_sigmaPhiPow

#check TopComb.halfTurnSpaceOver_equivalent_sigmaPhiPow
/-- info: 'TopComb.halfTurnSpaceOver_equivalent_sigmaPhiPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfTurnSpaceOver_equivalent_sigmaPhiPow

#check TopComb.sigmaSpaceOver_equivalent_of_abs_eq
/-- info: 'TopComb.sigmaSpaceOver_equivalent_of_abs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaSpaceOver_equivalent_of_abs_eq

#check TopComb.halfTurnSpaceOver_equivalent_sigmaSpaceOver
/-- info: 'TopComb.halfTurnSpaceOver_equivalent_sigmaSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfTurnSpaceOver_equivalent_sigmaSpaceOver

#check TopComb.halfTurnSpaceOver_equivalent_iff
/-- info: 'TopComb.halfTurnSpaceOver_equivalent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfTurnSpaceOver_equivalent_iff

#check TopComb.sigmaSpaceOver_equivalent_iff
/-- info: 'TopComb.sigmaSpaceOver_equivalent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaSpaceOver_equivalent_iff

#check TopComb.HalfTurnGlue.gluing
/-- info: 'TopComb.HalfTurnGlue.gluing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfTurnGlue.gluing

#check TopComb.exists_halfTurnSpaceOver_equivalent
/-- info: 'TopComb.exists_halfTurnSpaceOver_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_halfTurnSpaceOver_equivalent

#check TopComb.exists_sigmaSpaceOver_equivalent
/-- info: 'TopComb.exists_sigmaSpaceOver_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sigmaSpaceOver_equivalent

#check TopComb.isClosed_orthogonalStabilizer_one
/-- info: 'TopComb.isClosed_orthogonalStabilizer_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_orthogonalStabilizer_one

#check TopComb.isClosed_orthogonalStabilizer_two
/-- info: 'TopComb.isClosed_orthogonalStabilizer_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_orthogonalStabilizer_two

#check TopComb.orthogonalGroup_coe_apply
/-- info: 'TopComb.orthogonalGroup_coe_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalGroup_coe_apply

#check TopComb.continuous_planeRotation
/-- info: 'TopComb.continuous_planeRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_planeRotation

#check TopComb.isPreconnected_fixedPointsNormalizer_orthogonal
/-- info: 'TopComb.isPreconnected_fixedPointsNormalizer_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_fixedPointsNormalizer_orthogonal

#check TopComb.squareChartFun
/-- info: 'TopComb.squareChartFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.squareChartFun

#check TopComb.halfDiskSide
/-- info: 'TopComb.halfDiskSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfDiskSide

#check TopComb.continuous_squareChartFun
/-- info: 'TopComb.continuous_squareChartFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_squareChartFun

#check TopComb.sq_norm_squareChartFun
/-- info: 'TopComb.sq_norm_squareChartFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sq_norm_squareChartFun

#check TopComb.sq_norm_squareChartFun_le
/-- info: 'TopComb.sq_norm_squareChartFun_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sq_norm_squareChartFun_le

#check TopComb.norm_squareChartFun_le
/-- info: 'TopComb.norm_squareChartFun_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_squareChartFun_le

#check TopComb.norm_squareChartFun_eq_one_iff
/-- info: 'TopComb.norm_squareChartFun_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_squareChartFun_eq_one_iff

#check TopComb.squareChart
/-- info: 'TopComb.squareChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.squareChart

#check TopComb.squareChart_injective_aux
/-- info: 'TopComb.squareChart_injective_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.squareChart_injective_aux

#check TopComb.squareChartFun_injective
/-- info: 'TopComb.squareChartFun_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.squareChartFun_injective

#check TopComb.exists_squareChartFun_eq
/-- info: 'TopComb.exists_squareChartFun_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_squareChartFun_eq

#check TopComb.range_squareChart
/-- info: 'TopComb.range_squareChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_squareChart

#check TopComb.isClosedEmbedding_squareChart
/-- info: 'TopComb.isClosedEmbedding_squareChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedEmbedding_squareChart

#check TopComb.squareHomeomorph
/-- info: 'TopComb.squareHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.squareHomeomorph

#check TopComb.coe_squareHomeomorph
/-- info: 'TopComb.coe_squareHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_squareHomeomorph

#check TopComb.spaceOverSquare_equivalent
/-- info: 'TopComb.spaceOverSquare_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spaceOverSquare_equivalent

#check TopComb.halfDiskSide_one
/-- info: 'TopComb.halfDiskSide_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfDiskSide_one

#check TopComb.halfDiskSide_neg_one
/-- info: 'TopComb.halfDiskSide_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfDiskSide_neg_one

#check TopComb.halfDiskOfDisk_halfDiskUpper
/-- info: 'TopComb.halfDiskOfDisk_halfDiskUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfDiskOfDisk_halfDiskUpper

#check TopComb.halfDiskOfDisk_halfDiskLower
/-- info: 'TopComb.halfDiskOfDisk_halfDiskLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfDiskOfDisk_halfDiskLower

#check TopComb.continuous_halfDiskOfDisk
/-- info: 'TopComb.continuous_halfDiskOfDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_halfDiskOfDisk

#check TopComb.upperHalfDiskHomeomorph
/-- info: 'TopComb.upperHalfDiskHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.upperHalfDiskHomeomorph

#check TopComb.lowerHalfDiskHomeomorph
/-- info: 'TopComb.lowerHalfDiskHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lowerHalfDiskHomeomorph

#check TopComb.diskOrbitStructure_upperHalfDiskHomeomorph
/-- info: 'TopComb.diskOrbitStructure_upperHalfDiskHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskOrbitStructure_upperHalfDiskHomeomorph

#check TopComb.diskOrbitStructure_lowerHalfDiskHomeomorph
/-- info: 'TopComb.diskOrbitStructure_lowerHalfDiskHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskOrbitStructure_lowerHalfDiskHomeomorph

#check TopComb.exists_equivariantHomeomorph_part
/-- info: 'TopComb.exists_equivariantHomeomorph_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantHomeomorph_part

#check TopComb.exists_sigmaSpaceOver_equivalent_of_spaceOver
/-- info: 'TopComb.exists_sigmaSpaceOver_equivalent_of_spaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sigmaSpaceOver_equivalent_of_spaceOver

#check TopComb.SigmaPiece.normalize_snd
/-- info: 'TopComb.SigmaPiece.normalize_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaPiece.normalize_snd

#check TopComb.SigmaPiece.rescale_fst
/-- info: 'TopComb.SigmaPiece.rescale_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaPiece.rescale_fst

#check TopComb.SigmaPiece.rescale_snd
/-- info: 'TopComb.SigmaPiece.rescale_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaPiece.rescale_snd

#check TopComb.flipPieceFun_fst
/-- info: 'TopComb.flipPieceFun_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flipPieceFun_fst

#check TopComb.flipPieceFun_snd
/-- info: 'TopComb.flipPieceFun_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flipPieceFun_snd

#check TopComb.flipPiece_apply
/-- info: 'TopComb.flipPiece_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flipPiece_apply
