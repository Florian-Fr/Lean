module

import TopComb.BurnsideRing.FamilyLocalization
import TopComb.Mackey.Amitsur
import TopComb.Mackey.StableNaturality

/-! Axiom checks for finite-group Mackey functors and localization in tom Dieck IV §10. -/

#check @TopComb.MackeyFunctor.scalarsAt_quotObj
/--
info: 'TopComb.MackeyFunctor.scalarsAt_quotObj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.scalarsAt_quotObj

#check @TopComb.MackeyFunctor.pull_quotObj_smul
/--
info: 'TopComb.MackeyFunctor.pull_quotObj_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.pull_quotObj_smul

#check @TopComb.MackeyFunctor.pull_smul
/--
info: 'TopComb.MackeyFunctor.pull_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.pull_smul

#check @TopComb.MackeyFunctor.push_smul
/--
info: 'TopComb.MackeyFunctor.push_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.push_smul

#check @TopComb.MackeyFunctor.push_pull_point
/--
info: 'TopComb.MackeyFunctor.push_pull_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.push_pull_point

#check @TopComb.MackeyFunctor.push_pull_fst
/--
info: 'TopComb.MackeyFunctor.push_pull_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.push_pull_fst

#check @TopComb.MackeyFunctor.locPush_locPull_fst
/--
info: 'TopComb.MackeyFunctor.locPush_locPull_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.locPush_locPull_fst

#check @TopComb.MackeyFunctor.locMackey
/--
info: 'TopComb.MackeyFunctor.locMackey' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.locMackey

#check @TopComb.MackeyFunctor.locPull_mem_stableValues
/--
info: 'TopComb.MackeyFunctor.locPull_mem_stableValues' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.locPull_mem_stableValues

#check @TopComb.MackeyFunctor.locPull_locPush_of_stable
/--
info: 'TopComb.MackeyFunctor.locPull_locPush_of_stable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.locPull_locPush_of_stable

#check @TopComb.MackeyFunctor.stableValuesEquiv
/--
info: 'TopComb.MackeyFunctor.stableValuesEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.stableValuesEquiv

#check @TopComb.MackeyFunctor.stableValuesEquiv_apply
/--
info: 'TopComb.MackeyFunctor.stableValuesEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.stableValuesEquiv_apply

#check @TopComb.MackeyFunctor.Amitsur.face_comp
/--
info: 'TopComb.MackeyFunctor.Amitsur.face_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Amitsur.face_comp

#check @TopComb.MackeyFunctor.Amitsur.isPullback_face
/--
info: 'TopComb.MackeyFunctor.Amitsur.isPullback_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Amitsur.isPullback_face

#check @TopComb.MackeyFunctor.Amitsur.boundary_squared
/--
info: 'TopComb.MackeyFunctor.Amitsur.boundary_squared' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Amitsur.boundary_squared

#check @TopComb.MackeyFunctor.Amitsur.coboundary_squared
/--
info: 'TopComb.MackeyFunctor.Amitsur.coboundary_squared' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Amitsur.coboundary_squared

#check @TopComb.MackeyFunctor.Amitsur.push_pull_zero
/--
info: 'TopComb.MackeyFunctor.Amitsur.push_pull_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Amitsur.push_pull_zero

#check @TopComb.MackeyFunctor.Amitsur.boundary_homotopy
/--
info: 'TopComb.MackeyFunctor.Amitsur.boundary_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Amitsur.boundary_homotopy

#check @TopComb.MackeyFunctor.Amitsur.coboundary_homotopy
/--
info: 'TopComb.MackeyFunctor.Amitsur.coboundary_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Amitsur.coboundary_homotopy

#check @TopComb.MackeyFunctor.Amitsur.exact_boundary
/--
info: 'TopComb.MackeyFunctor.Amitsur.exact_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Amitsur.exact_boundary

#check @TopComb.MackeyFunctor.Amitsur.exact_coboundary
/--
info: 'TopComb.MackeyFunctor.Amitsur.exact_coboundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Amitsur.exact_coboundary

#check @TopComb.MackeyFunctor.Amitsur.exact_augmentation
/--
info: 'TopComb.MackeyFunctor.Amitsur.exact_augmentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Amitsur.exact_augmentation

#check @TopComb.MackeyFunctor.Amitsur.scalarsAt_face
/--
info: 'TopComb.MackeyFunctor.Amitsur.scalarsAt_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Amitsur.scalarsAt_face

#check @TopComb.MackeyFunctor.Amitsur.push_pull_face
/--
info: 'TopComb.MackeyFunctor.Amitsur.push_pull_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Amitsur.push_pull_face

#check @TopComb.BurnsideRing.exists_mul_blockIdempotent
/--
info: 'TopComb.BurnsideRing.exists_mul_blockIdempotent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_mul_blockIdempotent

#check @TopComb.BurnsideRing.exists_mul_blockIdempotent_eq_self
/--
info: 'TopComb.BurnsideRing.exists_mul_blockIdempotent_eq_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_mul_blockIdempotent_eq_self

#check @TopComb.BurnsideRing.bijective_smul_of_block
/--
info: 'TopComb.BurnsideRing.bijective_smul_of_block' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.bijective_smul_of_block

#check @TopComb.BurnsideRing.isLocalizedModule_of_block
/--
info: 'TopComb.BurnsideRing.isLocalizedModule_of_block' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isLocalizedModule_of_block

#check @TopComb.BurnsideRing.splitBlockProductEquiv
/--
info: 'TopComb.BurnsideRing.splitBlockProductEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.splitBlockProductEquiv

#check @TopComb.BurnsideRing.block_smul_mem_familyAction
/--
info: 'TopComb.BurnsideRing.block_smul_mem_familyAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.block_smul_mem_familyAction

#check @TopComb.BurnsideRing.block_smul_eq_zero
/--
info: 'TopComb.BurnsideRing.block_smul_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.block_smul_eq_zero

#check @TopComb.BurnsideRing.sub_block_smul_mem
/--
info: 'TopComb.BurnsideRing.sub_block_smul_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sub_block_smul_mem

#check @TopComb.BurnsideRing.relativeProjection_relativeInclusion
/--
info: 'TopComb.BurnsideRing.relativeProjection_relativeInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.relativeProjection_relativeInclusion

#check @TopComb.BurnsideRing.relativeInclusion_relativeProjection
/--
info: 'TopComb.BurnsideRing.relativeInclusion_relativeProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.relativeInclusion_relativeProjection

#check @TopComb.BurnsideRing.isLocalizedModule_relativeProjection
/--
info: 'TopComb.BurnsideRing.isLocalizedModule_relativeProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isLocalizedModule_relativeProjection

#check @TopComb.BurnsideRing.relativeProjection_mk
/--
info: 'TopComb.BurnsideRing.relativeProjection_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.relativeProjection_mk

#check @TopComb.BurnsideRing.relativeMap_relativeProjection
/--
info: 'TopComb.BurnsideRing.relativeMap_relativeProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.relativeMap_relativeProjection

#check @TopComb.BurnsideRing.smul_mem_smaller_family
/--
info: 'TopComb.BurnsideRing.smul_mem_smaller_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.smul_mem_smaller_family

#check @TopComb.BurnsideRing.block_smul_familyActionQuotient
/--
info: 'TopComb.BurnsideRing.block_smul_familyActionQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.block_smul_familyActionQuotient

#check @TopComb.BurnsideRing.isLocalizedModule_familyActionQuotient
/--
info: 'TopComb.BurnsideRing.isLocalizedModule_familyActionQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isLocalizedModule_familyActionQuotient

#check @TopComb.MackeyFunctor.mem_stableBlock
/--
info: 'TopComb.MackeyFunctor.mem_stableBlock' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.mem_stableBlock

#check @TopComb.MackeyFunctor.blockRestriction_apply
/--
info: 'TopComb.MackeyFunctor.blockRestriction_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.blockRestriction_apply

#check @TopComb.MackeyFunctor.weightedTransfer_apply
/--
info: 'TopComb.MackeyFunctor.weightedTransfer_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.weightedTransfer_apply

#check @TopComb.MackeyFunctor.blockRestriction_weightedTransfer
/--
info: 'TopComb.MackeyFunctor.blockRestriction_weightedTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.blockRestriction_weightedTransfer

#check @TopComb.MackeyFunctor.weightedTransfer_blockRestriction
/--
info: 'TopComb.MackeyFunctor.weightedTransfer_blockRestriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.weightedTransfer_blockRestriction

#check @TopComb.MackeyFunctor.isLocalizedModule_blockRestriction
/--
info: 'TopComb.MackeyFunctor.isLocalizedModule_blockRestriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.isLocalizedModule_blockRestriction

#check @TopComb.MackeyFunctor.localizedBlockEquiv
/--
info: 'TopComb.MackeyFunctor.localizedBlockEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.localizedBlockEquiv

#check @TopComb.MackeyFunctor.stableBlockProductEquiv
/--
info: 'TopComb.MackeyFunctor.stableBlockProductEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.stableBlockProductEquiv

#check @TopComb.MackeyFunctor.stableBlockProductEquiv_apply
/--
info: 'TopComb.MackeyFunctor.stableBlockProductEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.stableBlockProductEquiv_apply

#check @TopComb.MackeyFunctor.Hom.app_burnsideAct
/--
info: 'TopComb.MackeyFunctor.Hom.app_burnsideAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Hom.app_burnsideAct

#check @TopComb.MackeyFunctor.Hom.loc_pull
/--
info: 'TopComb.MackeyFunctor.Hom.loc_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Hom.loc_pull

#check @TopComb.MackeyFunctor.Hom.stable_blockRestriction
/--
info: 'TopComb.MackeyFunctor.Hom.stable_blockRestriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Hom.stable_blockRestriction

#check @TopComb.MackeyFunctor.localizedBlockEquiv_mk
/--
info: 'TopComb.MackeyFunctor.localizedBlockEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.localizedBlockEquiv_mk

#check @TopComb.MackeyFunctor.Hom.loc_push
/--
info: 'TopComb.MackeyFunctor.Hom.loc_push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Hom.loc_push

#check @TopComb.MackeyFunctor.Hom.loc_weightedTransfer
/--
info: 'TopComb.MackeyFunctor.Hom.loc_weightedTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Hom.loc_weightedTransfer
