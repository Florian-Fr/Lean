module

import TopComb.TransformationGroups.TorusCircleActions

/-! # Axiom audit of the library: actions on tori

Prints the statements of Theorem IV.9.2, the freeness part of Theorem IV.9.3 and Lemma IV.9.4 of
Bredon's *Introduction to Compact Transformation Groups*, with the lemmas of their proofs, and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/TorusActions.lean`. -/

#check TopComb.Torus.cover
/-- info: 'TopComb.Torus.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.cover

#check TopComb.Torus.cover_apply
/-- info: 'TopComb.Torus.cover_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.cover_apply

#check TopComb.Torus.cover_eq_zero_iff
/-- info: 'TopComb.Torus.cover_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.cover_eq_zero_iff

#check TopComb.Torus.isOpenQuotientMap_cover
/-- info: 'TopComb.Torus.isOpenQuotientMap_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.isOpenQuotientMap_cover

#check TopComb.Torus.continuous_cover
/-- info: 'TopComb.Torus.continuous_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.continuous_cover

#check TopComb.Torus.surjective_cover
/-- info: 'TopComb.Torus.surjective_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.surjective_cover

#check TopComb.Torus.isDiscrete_ker_cover
/-- info: 'TopComb.Torus.isDiscrete_ker_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.isDiscrete_ker_cover

#check TopComb.Torus.isCoveringMap_cover
/-- info: 'TopComb.Torus.isCoveringMap_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.isCoveringMap_cover

#check TopComb.Torus.instLocallyPathConnectedSpace
/-- info: 'TopComb.Torus.instLocallyPathConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.instLocallyPathConnectedSpace

#check TopComb.Torus.cube
/-- info: 'TopComb.Torus.cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.cube

#check TopComb.Torus.isCompact_cube
/-- info: 'TopComb.Torus.isCompact_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.isCompact_cube

#check TopComb.Torus.exists_mem_cube_add
/-- info: 'TopComb.Torus.exists_mem_cube_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.exists_mem_cube_add

#check TopComb.Torus.exists_forall_dist_le
/-- info: 'TopComb.Torus.exists_forall_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.exists_forall_dist_le

#check TopComb.Torus.lift_add_sub
/-- info: 'TopComb.Torus.lift_add_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.lift_add_sub

#check TopComb.Torus.semilocallySimplyConnectedSpace_of_isFiniteDimRealLieGroup
/-- info: 'TopComb.Torus.semilocallySimplyConnectedSpace_of_isFiniteDimRealLieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.semilocallySimplyConnectedSpace_of_isFiniteDimRealLieGroup

#check TopComb.Torus.segment
/-- info: 'TopComb.Torus.segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.segment

#check TopComb.Torus.segmentLoop
/-- info: 'TopComb.Torus.segmentLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.segmentLoop

#check TopComb.Torus.isLiftInvariant_cover
/-- info: 'TopComb.Torus.isLiftInvariant_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.isLiftInvariant_cover

#check TopComb.Torus.lift
/-- info: 'TopComb.Torus.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.lift

#check TopComb.Torus.commSubgroup
/-- info: 'TopComb.Torus.commSubgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.commSubgroup

#check TopComb.Torus.mem_commSubgroup
/-- info: 'TopComb.Torus.mem_commSubgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.mem_commSubgroup

#check TopComb.Torus.isClosed_commSubgroup
/-- info: 'TopComb.Torus.isClosed_commSubgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.isClosed_commSubgroup

#check TopComb.Torus.lift_add_eq_of_forall_mapOfEq
/-- info: 'TopComb.Torus.lift_add_eq_of_forall_mapOfEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.lift_add_eq_of_forall_mapOfEq

#check TopComb.Torus.lift_sub_lift
/-- info: 'TopComb.Torus.lift_sub_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.lift_sub_lift

#check TopComb.Torus.add_eq_of_lift
/-- info: 'TopComb.Torus.add_eq_of_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.add_eq_of_lift

#check TopComb.Torus.mem_commSubgroup_of_forall_mapOfEq
/-- info: 'TopComb.Torus.mem_commSubgroup_of_forall_mapOfEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.mem_commSubgroup_of_forall_mapOfEq

#check TopComb.Torus.exists_lift_prod
/-- info: 'TopComb.Torus.exists_lift_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.exists_lift_prod

#check TopComb.Torus.eq_one_of_mem_commSubgroup
/-- info: 'TopComb.Torus.eq_one_of_mem_commSubgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.eq_one_of_mem_commSubgroup

#check TopComb.Torus.eq_one_of_forall_mapOfEq_eq
/-- info: 'TopComb.Torus.eq_one_of_forall_mapOfEq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.eq_one_of_forall_mapOfEq_eq

#check TopComb.Torus.eq_one_of_smul_eq
/-- info: 'TopComb.Torus.eq_one_of_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.eq_one_of_smul_eq

#check TopComb.Torus.injective_mapOfEq
/-- info: 'TopComb.Torus.injective_mapOfEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.injective_mapOfEq

#check TopComb.Torus.nontrivial_circle
/-- info: 'TopComb.Torus.nontrivial_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.nontrivial_circle

#check TopComb.Torus.exists_circleLift
/-- info: 'TopComb.Torus.exists_circleLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.exists_circleLift

#check TopComb.Torus.eq_zero_of_forall_circleLift_eq
/-- info: 'TopComb.Torus.eq_zero_of_forall_circleLift_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.eq_zero_of_forall_circleLift_eq

#check TopComb.Torus.homotopic_refl_of_map_homotopic
/-- info: 'TopComb.Torus.homotopic_refl_of_map_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.homotopic_refl_of_map_homotopic

#check TopComb.Torus.injective_fundamentalGroup_map_orbit
/-- info: 'TopComb.Torus.injective_fundamentalGroup_map_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.injective_fundamentalGroup_map_orbit
