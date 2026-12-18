module

import TopComb.TransformationGroups.CoveringAction

/-! # Axiom audit of the library: lifting group actions to covering spaces

Prints the results on lifting actions to covering spaces (Section I.9 of Bredon's *Introduction
to Compact Transformation Groups*) and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CoveringAction.lean`. -/

#check TopComb.existsUnique_lift_prod
/-- info: 'TopComb.existsUnique_lift_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_lift_prod

#check TopComb.coveringLiftBase
/-- info: 'TopComb.coveringLiftBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringLiftBase

#check TopComb.coveringLiftBase_apply
/-- info: 'TopComb.coveringLiftBase_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringLiftBase_apply

#check TopComb.exists_coveringLift
/-- info: 'TopComb.exists_coveringLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coveringLift

#check TopComb.coveringLift
/-- info: 'TopComb.coveringLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringLift

#check TopComb.coveringLift_proj
/-- info: 'TopComb.coveringLift_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringLift_proj

#check TopComb.coveringLift_one
/-- info: 'TopComb.coveringLift_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringLift_one

#check TopComb.coveringLift_eq_of_lifts
/-- info: 'TopComb.coveringLift_eq_of_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringLift_eq_of_lifts

#check TopComb.coveringLift_mul
/-- info: 'TopComb.coveringLift_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringLift_mul

#check TopComb.coveringLift_deck
/-- info: 'TopComb.coveringLift_deck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringLift_deck

#check TopComb.coveringLiftPerm
/-- info: 'TopComb.coveringLiftPerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringLiftPerm

#check TopComb.coveringLiftPerm_apply
/-- info: 'TopComb.coveringLiftPerm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringLiftPerm_apply

#check TopComb.kerToDeck
/-- info: 'TopComb.kerToDeck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kerToDeck

#check TopComb.kerToDeck_apply
/-- info: 'TopComb.kerToDeck_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kerToDeck_apply

#check TopComb.injective_kerToDeck
/-- info: 'TopComb.injective_kerToDeck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_kerToDeck

#check TopComb.finite_deck_of_finite_fiber
/-- info: 'TopComb.finite_deck_of_finite_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_deck_of_finite_fiber

#check TopComb.finite_ker_of_finite_fiber
/-- info: 'TopComb.finite_ker_of_finite_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_ker_of_finite_fiber

#check TopComb.finite_preimage_singleton_of_finite_ker
/-- info: 'TopComb.finite_preimage_singleton_of_finite_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_preimage_singleton_of_finite_ker

#check TopComb.finite_preimage_singleton_of_finite_fiber
/-- info: 'TopComb.finite_preimage_singleton_of_finite_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_preimage_singleton_of_finite_fiber

#check TopComb.smul_eq_self_of_mem_fixedPoints
/-- info: 'TopComb.smul_eq_self_of_mem_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_eq_self_of_mem_fixedPoints

#check TopComb.injective_of_mem_fixedPoints
/-- info: 'TopComb.injective_of_mem_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_of_mem_fixedPoints

#check TopComb.fixedPoints_eq_preimage
/-- info: 'TopComb.fixedPoints_eq_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_eq_preimage

#check TopComb.exists_continuousMulEquiv_of_mem_fixedPoints
/-- info: 'TopComb.exists_continuousMulEquiv_of_mem_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuousMulEquiv_of_mem_fixedPoints

#check TopComb.CoveringGroup
/-- info: 'TopComb.CoveringGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringGroup

#check TopComb.CoveringGroup.instMulAction
/-- info: 'TopComb.CoveringGroup.instMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringGroup.instMulAction

#check TopComb.coveringGroup_mk_smul
/-- info: 'TopComb.coveringGroup_mk_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringGroup_mk_smul

#check TopComb.CoveringGroup.instContinuousSMul
/-- info: 'TopComb.CoveringGroup.instContinuousSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringGroup.instContinuousSMul

#check TopComb.CoveringGroup.instFaithfulSMul
/-- info: 'TopComb.CoveringGroup.instFaithfulSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringGroup.instFaithfulSMul

#check TopComb.CoveringGroup.instConnectedSpace
/-- info: 'TopComb.CoveringGroup.instConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringGroup.instConnectedSpace

#check TopComb.ker_coveringLiftPerm_le
/-- info: 'TopComb.ker_coveringLiftPerm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ker_coveringLiftPerm_le

#check TopComb.coveringGroupProj
/-- info: 'TopComb.coveringGroupProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringGroupProj

#check TopComb.coveringGroupProj_mk
/-- info: 'TopComb.coveringGroupProj_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringGroupProj_mk

#check TopComb.coveringGroupProj_smul
/-- info: 'TopComb.coveringGroupProj_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringGroupProj_smul

#check TopComb.continuous_coveringGroupProj
/-- info: 'TopComb.continuous_coveringGroupProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_coveringGroupProj

#check TopComb.surjective_universalCover_proj
/-- info: 'TopComb.surjective_universalCover_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_universalCover_proj

#check TopComb.surjective_coveringGroupProj
/-- info: 'TopComb.surjective_coveringGroupProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_coveringGroupProj

#check TopComb.isCoveringMap_coveringGroupProj
/-- info: 'TopComb.isCoveringMap_coveringGroupProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCoveringMap_coveringGroupProj

#check TopComb.exists_monoidHom_lift_universalCover
/-- info: 'TopComb.exists_monoidHom_lift_universalCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_monoidHom_lift_universalCover

#check TopComb.exists_continuousMulEquiv_coveringGroup
/-- info: 'TopComb.exists_continuousMulEquiv_coveringGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuousMulEquiv_coveringGroup

#check TopComb.exists_lift_fixing_iff
/-- info: 'TopComb.exists_lift_fixing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lift_fixing_iff

#check TopComb.eq_of_lift_fixing
/-- info: 'TopComb.eq_of_lift_fixing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_lift_fixing

#check TopComb.eq_of_lifts_fixing
/-- info: 'TopComb.eq_of_lifts_fixing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_lifts_fixing

#check TopComb.IsLiftInvariant
/-- info: 'TopComb.IsLiftInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLiftInvariant

#check TopComb.stationaryLift
/-- info: 'TopComb.stationaryLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stationaryLift

#check TopComb.stationaryLift_base
/-- info: 'TopComb.stationaryLift_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stationaryLift_base

#check TopComb.stationaryLift_proj
/-- info: 'TopComb.stationaryLift_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stationaryLift_proj

#check TopComb.stationaryLift_one
/-- info: 'TopComb.stationaryLift_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stationaryLift_one

#check TopComb.stationaryLift_mul
/-- info: 'TopComb.stationaryLift_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stationaryLift_mul

#check TopComb.stationaryMulAction
/-- info: 'TopComb.stationaryMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stationaryMulAction

#check TopComb.stationaryLift_proj_eq_coveringLift
/-- info: 'TopComb.stationaryLift_proj_eq_coveringLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stationaryLift_proj_eq_coveringLift

#check TopComb.continuous_stationaryLift
/-- info: 'TopComb.continuous_stationaryLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_stationaryLift

#check TopComb.continuousSMul_stationaryMulAction
/-- info: 'TopComb.continuousSMul_stationaryMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_stationaryMulAction

#check TopComb.exists_mulAction_lift_fixing_iff
/-- info: 'TopComb.exists_mulAction_lift_fixing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mulAction_lift_fixing_iff
