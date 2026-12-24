module

import TopComb.TransformationGroups.SmoothSpecial.CollarIsotopies
import TopComb.TransformationGroups.SmoothSpecial.CollarIsotopiesFlow
import TopComb.TransformationGroups.SmoothSpecial.CollarIsotopiesInverse
import TopComb.TransformationGroups.SmoothSpecial.CollarIsotopiesLocal

/-! # Axiom audit of the library: isotopies of collars and invariant tubes

Checks that the definitions and theorems of the modules `CollarIsotopies*` of
`TopComb/TransformationGroups/SmoothSpecial` (G. E. Bredon, *Introduction to Compact Transformation
Groups*, Theorem VI.6.1) depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
Run with `lake env lean -DwarningAsError=true Audit/SmoothSpecialCollars.lean`. -/

/-! ## `CollarIsotopies` -/

#check TopComb.collarDomain
/-- info: 'TopComb.collarDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarDomain

#check TopComb.collarDomainAction
/-- info: 'TopComb.collarDomainAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarDomainAction

#check TopComb.contMDiffSMul_collarDomain
/-- info: 'TopComb.contMDiffSMul_collarDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffSMul_collarDomain

#check TopComb.exists_contDiff_eqOn_Icc
/-- info: 'TopComb.exists_contDiff_eqOn_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_contDiff_eqOn_Icc

#check TopComb.exists_contDiff_eqOn_middle
/-- info: 'TopComb.exists_contDiff_eqOn_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_contDiff_eqOn_middle

#check TopComb.IsCollarMotion.hasLocalMotions
/-- info: 'TopComb.IsCollarMotion.hasLocalMotions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCollarMotion.hasLocalMotions

#check TopComb.IsCollarMotion.exists_flow
/-- info: 'TopComb.IsCollarMotion.exists_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCollarMotion.exists_flow

#check TopComb.IsCollarMotion.exists_isInvariantTube_lift
/-- info: 'TopComb.IsCollarMotion.exists_isInvariantTube_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCollarMotion.exists_isInvariantTube_lift

#check TopComb.IsCollarIsotopy.exists_isInvariantTube_lift
/-- info: 'TopComb.IsCollarIsotopy.exists_isInvariantTube_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCollarIsotopy.exists_isInvariantTube_lift

#check TopComb.IsCollarIsotopy.exists_isInvariantTube_lift_Icc
/-- info: 'TopComb.IsCollarIsotopy.exists_isInvariantTube_lift_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCollarIsotopy.exists_isInvariantTube_lift_Icc

/-! ## `CollarIsotopiesFlow` -/

#check TopComb.motionVelocities
/-- info: 'TopComb.motionVelocities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.motionVelocities

#check TopComb.convex_motionVelocities
/-- info: 'TopComb.convex_motionVelocities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.convex_motionVelocities

#check TopComb.isClosed_motionVelocities
/-- info: 'TopComb.isClosed_motionVelocities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_motionVelocities

#check TopComb.mem_motionVelocities_congr
/-- info: 'TopComb.mem_motionVelocities_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_motionVelocities_congr

#check TopComb.mfderiv_mem_motionVelocities
/-- info: 'TopComb.mfderiv_mem_motionVelocities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_mem_motionVelocities

#check TopComb.HasLocalMotions
/-- info: 'TopComb.HasLocalMotions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasLocalMotions

#check TopComb.HasLocalMotions.exists_velocityField
/-- info: 'TopComb.HasLocalMotions.exists_velocityField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasLocalMotions.exists_velocityField

#check TopComb.mfderiv_smul_mem_motionVelocities
/-- info: 'TopComb.mfderiv_smul_mem_motionVelocities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_smul_mem_motionVelocities

#check TopComb.HasLocalMotions.exists_equivariant_velocityField
/-- info: 'TopComb.HasLocalMotions.exists_equivariant_velocityField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasLocalMotions.exists_equivariant_velocityField

#check TopComb.HasLocalMotions.exists_equivariant_flow
/-- info: 'TopComb.HasLocalMotions.exists_equivariant_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasLocalMotions.exists_equivariant_flow

/-! ## `CollarIsotopiesInverse` -/

#check TopComb.Whitney.uniqueDiffOn_halfSpace
/-- info: 'TopComb.Whitney.uniqueDiffOn_halfSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.uniqueDiffOn_halfSpace

#check TopComb.Whitney.exists_rightInverse_half
/-- info: 'TopComb.Whitney.exists_rightInverse_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.exists_rightInverse_half

#check TopComb.IsCollarIsotopy
/-- info: 'TopComb.IsCollarIsotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCollarIsotopy

#check TopComb.SmoothParam.fst_eq_zero
/-- info: 'TopComb.SmoothParam.fst_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothParam.fst_eq_zero

#check TopComb.IsCollarIsotopy.exists_local_inverse
/-- info: 'TopComb.IsCollarIsotopy.exists_local_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCollarIsotopy.exists_local_inverse

#check TopComb.IsCollarIsotopy.comp_time
/-- info: 'TopComb.IsCollarIsotopy.comp_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCollarIsotopy.comp_time

#check TopComb.IsCollarIsotopy.exists_isCollarMotion
/-- info: 'TopComb.IsCollarIsotopy.exists_isCollarMotion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCollarIsotopy.exists_isCollarMotion

/-! ## `CollarIsotopiesLocal` -/

#check TopComb.collarTrace
/-- info: 'TopComb.collarTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarTrace

#check TopComb.IsCollarMotion
/-- info: 'TopComb.IsCollarMotion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCollarMotion

#check TopComb.motionCoord
/-- info: 'TopComb.motionCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.motionCoord

#check TopComb.isOpen_and_smoothOnHalf_motionCoord
/-- info: 'TopComb.isOpen_and_smoothOnHalf_motionCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_and_smoothOnHalf_motionCoord

#check TopComb.IsCollarMotion.inv_nonneg
/-- info: 'TopComb.IsCollarMotion.inv_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCollarMotion.inv_nonneg

#check TopComb.IsCollarMotion.right_inv
/-- info: 'TopComb.IsCollarMotion.right_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCollarMotion.right_inv

#check TopComb.IsCollarMotion.contMDiffOn_move
/-- info: 'TopComb.IsCollarMotion.contMDiffOn_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCollarMotion.contMDiffOn_move

#check TopComb.IsCollarMotion.exists_isHalfInverse
/-- info: 'TopComb.IsCollarMotion.exists_isHalfInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCollarMotion.exists_isHalfInverse

#check TopComb.IsCollarMotion.HasLocalLift
/-- info: 'TopComb.IsCollarMotion.HasLocalLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCollarMotion.HasLocalLift

#check TopComb.IsCollarMotion.hasLocalLift_interior
/-- info: 'TopComb.IsCollarMotion.hasLocalLift_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCollarMotion.hasLocalLift_interior

#check TopComb.IsCollarMotion.hasLocalLift_boundary
/-- info: 'TopComb.IsCollarMotion.hasLocalLift_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCollarMotion.hasLocalLift_boundary

#check TopComb.IsCollarMotion.hasLocalLift
/-- info: 'TopComb.IsCollarMotion.hasLocalLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCollarMotion.hasLocalLift
