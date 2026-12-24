module

import TopComb.TransformationGroups.BundleGrothendieckGroup.CircleCharacters
import TopComb.TransformationGroups.BundleGrothendieckGroup.Intertwiners
import TopComb.TransformationGroups.BundleGrothendieckGroup.Tensor
import TopComb.TransformationGroups.BundleGrothendieckGroup.TrivialAction

/-! Axiom audit of the groups `K_G(X)` of trivial `G`-spaces, tom Dieck I.(9.10) 1. -/

#check @TopComb.biMapGroup
/--
info: 'TopComb.biMapGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.biMapGroup

#check @TopComb.biMapGroup_of
/--
info: 'TopComb.biMapGroup_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.biMapGroup_of

#check @TopComb.tensor_groupHom_ext
/--
info: 'TopComb.tensor_groupHom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tensor_groupHom_ext

#check @TopComb.TopVectorBundle.tensorForm_map
/--
info: 'TopComb.TopVectorBundle.tensorForm_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.tensorForm_map

#check @TopComb.TopVectorBundle.map_lTensor_apply
/--
info: 'TopComb.TopVectorBundle.map_lTensor_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.map_lTensor_apply

#check @TopComb.TopVectorBundle.subsingleton_tensor_left
/--
info: 'TopComb.TopVectorBundle.subsingleton_tensor_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.subsingleton_tensor_left

#check @TopComb.TopVectorBundle.subsingleton_tensor_right
/--
info: 'TopComb.TopVectorBundle.subsingleton_tensor_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.subsingleton_tensor_right

#check @TopComb.TopVectorBundle.fst_prodLeft
/--
info: 'TopComb.TopVectorBundle.fst_prodLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.fst_prodLeft

#check @TopComb.TopVectorBundle.snd_prodLeft
/--
info: 'TopComb.TopVectorBundle.snd_prodLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.snd_prodLeft

#check @TopComb.TopVectorBundle.fst_prodRight
/--
info: 'TopComb.TopVectorBundle.fst_prodRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.fst_prodRight

#check @TopComb.TopVectorBundle.snd_prodRight
/--
info: 'TopComb.TopVectorBundle.snd_prodRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.snd_prodRight

#check @TopComb.TopVectorBundle.continuous_tmul
/--
info: 'TopComb.TopVectorBundle.continuous_tmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.continuous_tmul

#check @TopComb.TopVectorBundle.continuous_tensorMap
/--
info: 'TopComb.TopVectorBundle.continuous_tensorMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.continuous_tensorMap

#check @TopComb.EquivariantVectorBundle.tensorRep_map_smul
/--
info: 'TopComb.EquivariantVectorBundle.tensorRep_map_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.tensorRep_map_smul

#check @TopComb.EquivariantVectorBundle.tensorRepCongr
/--
info: 'TopComb.EquivariantVectorBundle.tensorRepCongr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.tensorRepCongr

#check @TopComb.EquivariantVectorBundle.tensorRepSumLeft
/--
info: 'TopComb.EquivariantVectorBundle.tensorRepSumLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.tensorRepSumLeft

#check @TopComb.EquivariantVectorBundle.tensorRepSumRight
/--
info: 'TopComb.EquivariantVectorBundle.tensorRepSumRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.tensorRepSumRight

#check @TopComb.EquivariantVectorBundle.tensorRepPullback
/--
info: 'TopComb.EquivariantVectorBundle.tensorRepPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.tensorRepPullback

#check @TopComb.EquivariantVectorBundle.pointRep
/--
info: 'TopComb.EquivariantVectorBundle.pointRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.pointRep

#check @TopComb.EquivariantVectorBundle.continuous_pointRep
/--
info: 'TopComb.EquivariantVectorBundle.continuous_pointRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.continuous_pointRep

#check @TopComb.EquivariantVectorBundle.mk_pointRep
/--
info: 'TopComb.EquivariantVectorBundle.mk_pointRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.mk_pointRep

#check @TopComb.EquivariantVectorBundle.tensorPoint
/--
info: 'TopComb.EquivariantVectorBundle.tensorPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.tensorPoint

#check @TopComb.EquivariantVectorBundle.tensorPoint_congr
/--
info: 'TopComb.EquivariantVectorBundle.tensorPoint_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.tensorPoint_congr

#check @TopComb.EquivariantVectorBundle.tensorRepClasses
/--
info: 'TopComb.EquivariantVectorBundle.tensorRepClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.tensorRepClasses

#check @TopComb.EquivariantVectorBundle.tensorClasses
/--
info: 'TopComb.EquivariantVectorBundle.tensorClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.tensorClasses

#check @TopComb.EquivariantVectorBundle.tensorClasses_cls
/--
info: 'TopComb.EquivariantVectorBundle.tensorClasses_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.tensorClasses_cls

#check @TopComb.EquivariantVectorBundle.tensorGroup
/--
info: 'TopComb.EquivariantVectorBundle.tensorGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.tensorGroup

#check @TopComb.EquivariantVectorBundle.tensorGroup_tmul_of
/--
info: 'TopComb.EquivariantVectorBundle.tensorGroup_tmul_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.tensorGroup_tmul_of

#check @TopComb.EquivariantVectorBundle.tensorGroup_tmul_cls
/--
info: 'TopComb.EquivariantVectorBundle.tensorGroup_tmul_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.tensorGroup_tmul_cls

#check @TopComb.EquivariantVectorBundle.tensorGroup_natural
/--
info: 'TopComb.EquivariantVectorBundle.tensorGroup_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.tensorGroup_natural

#check @Representation.injective_homEval
/--
info: 'Representation.injective_homEval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Representation.injective_homEval

#check @Representation.eq_zero_of_homEval_eq
/--
info: 'Representation.eq_zero_of_homEval_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Representation.eq_zero_of_homEval_eq

#check @TopComb.EquivariantVectorBundle.homOfFibers
/--
info: 'TopComb.EquivariantVectorBundle.homOfFibers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.homOfFibers

#check @TopComb.EquivariantVectorBundle.fiberMap_homOfFibers
/--
info: 'TopComb.EquivariantVectorBundle.fiberMap_homOfFibers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.fiberMap_homOfFibers

#check @TopComb.EquivariantVectorBundle.fiberMap_trivialRep
/--
info: 'TopComb.EquivariantVectorBundle.fiberMap_trivialRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.fiberMap_trivialRep

#check @TopComb.EquivariantVectorBundle.homBundleCongr
/--
info: 'TopComb.EquivariantVectorBundle.homBundleCongr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.homBundleCongr

#check @TopComb.EquivariantVectorBundle.fst_trivialRep_whitneySum
/--
info: 'TopComb.EquivariantVectorBundle.fst_trivialRep_whitneySum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.fst_trivialRep_whitneySum

#check @TopComb.EquivariantVectorBundle.snd_trivialRep_whitneySum
/--
info: 'TopComb.EquivariantVectorBundle.snd_trivialRep_whitneySum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.snd_trivialRep_whitneySum

#check @TopComb.EquivariantVectorBundle.intertwiningSum
/--
info: 'TopComb.EquivariantVectorBundle.intertwiningSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.intertwiningSum

#check @TopComb.EquivariantVectorBundle.homBundleSum
/--
info: 'TopComb.EquivariantVectorBundle.homBundleSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.homBundleSum

#check @TopComb.EquivariantVectorBundle.subsingleton_intertwiningMap
/--
info: 'TopComb.EquivariantVectorBundle.subsingleton_intertwiningMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.subsingleton_intertwiningMap

#check @TopComb.EquivariantVectorBundle.homClasses
/--
info: 'TopComb.EquivariantVectorBundle.homClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.homClasses

#check @TopComb.EquivariantVectorBundle.homClasses_cls
/--
info: 'TopComb.EquivariantVectorBundle.homClasses_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.homClasses_cls

#check @TopComb.EquivariantVectorBundle.continuous_irrepModel
/--
info: 'TopComb.EquivariantVectorBundle.continuous_irrepModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.continuous_irrepModel

#check @TopComb.EquivariantVectorBundle.irrepClasses
/--
info: 'TopComb.EquivariantVectorBundle.irrepClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.irrepClasses

#check @TopComb.EquivariantVectorBundle.homIrrepClasses
/--
info: 'TopComb.EquivariantVectorBundle.homIrrepClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.homIrrepClasses

#check @TopComb.EquivariantVectorBundle.cls_isotypicPart
/--
info: 'TopComb.EquivariantVectorBundle.cls_isotypicPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.cls_isotypicPart

#check @TopComb.EquivariantVectorBundle.tensorIrrep
/--
info: 'TopComb.EquivariantVectorBundle.tensorIrrep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.tensorIrrep

#check @TopComb.EquivariantVectorBundle.trivialRep_tensorIrrep
/--
info: 'TopComb.EquivariantVectorBundle.trivialRep_tensorIrrep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.trivialRep_tensorIrrep

#check @TopComb.EquivariantVectorBundle.tmulIntertwining
/--
info: 'TopComb.EquivariantVectorBundle.tmulIntertwining' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.tmulIntertwining

#check @TopComb.EquivariantVectorBundle.bijective_tmulIntertwining
/--
info: 'TopComb.EquivariantVectorBundle.bijective_tmulIntertwining' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.bijective_tmulIntertwining

#check @TopComb.EquivariantVectorBundle.homIrrepClasses_irrepClasses_self
/--
info: 'TopComb.EquivariantVectorBundle.homIrrepClasses_irrepClasses_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.homIrrepClasses_irrepClasses_self

#check @TopComb.EquivariantVectorBundle.homIrrepClasses_irrepClasses_of_ne
/--
info: 'TopComb.EquivariantVectorBundle.homIrrepClasses_irrepClasses_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.homIrrepClasses_irrepClasses_of_ne

#check @TopComb.TopVectorBundle.isoOfPoint
/--
info: 'TopComb.TopVectorBundle.isoOfPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.isoOfPoint

#check @TopComb.TopVectorBundle.pointLine
/--
info: 'TopComb.TopVectorBundle.pointLine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.pointLine

#check @TopComb.TopVectorBundle.exists_eq_nsmul_pointLine
/--
info: 'TopComb.TopVectorBundle.exists_eq_nsmul_pointLine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.exists_eq_nsmul_pointLine

#check @TopComb.EquivariantVectorBundle.isotypicEval
/--
info: 'TopComb.EquivariantVectorBundle.isotypicEval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isotypicEval

#check @TopComb.EquivariantVectorBundle.isotypicEval_trivialRep
/--
info: 'TopComb.EquivariantVectorBundle.isotypicEval_trivialRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isotypicEval_trivialRep

#check @TopComb.EquivariantVectorBundle.addIsotypicPart
/--
info: 'TopComb.EquivariantVectorBundle.addIsotypicPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.addIsotypicPart

#check @TopComb.EquivariantVectorBundle.fiberMap_addIsotypicPart
/--
info: 'TopComb.EquivariantVectorBundle.fiberMap_addIsotypicPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.fiberMap_addIsotypicPart

#check @TopComb.EquivariantVectorBundle.exists_partial_isotypicSum
/--
info: 'TopComb.EquivariantVectorBundle.exists_partial_isotypicSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.exists_partial_isotypicSum

#check @TopComb.EquivariantVectorBundle.cls_eq_sum_irrepClasses
/--
info: 'TopComb.EquivariantVectorBundle.cls_eq_sum_irrepClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.cls_eq_sum_irrepClasses

#check @TopComb.EquivariantVectorBundle.exists_finset_subsingleton_isotypicPart
/--
info: 'TopComb.EquivariantVectorBundle.exists_finset_subsingleton_isotypicPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.exists_finset_subsingleton_isotypicPart

#check @TopComb.EquivariantVectorBundle.irrepClass
/--
info: 'TopComb.EquivariantVectorBundle.irrepClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.irrepClass

#check @TopComb.EquivariantVectorBundle.tensorClasses_irrepClass
/--
info: 'TopComb.EquivariantVectorBundle.tensorClasses_irrepClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.tensorClasses_irrepClass

#check @TopComb.EquivariantVectorBundle.irrepSum
/--
info: 'TopComb.EquivariantVectorBundle.irrepSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.irrepSum

#check @TopComb.EquivariantVectorBundle.irrepSum_single
/--
info: 'TopComb.EquivariantVectorBundle.irrepSum_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.irrepSum_single

#check @TopComb.EquivariantVectorBundle.surjective_irrepSum
/--
info: 'TopComb.EquivariantVectorBundle.surjective_irrepSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.surjective_irrepSum

#check @TopComb.EquivariantVectorBundle.mapGroup_homIrrepClasses_tensorGroup
/--
info: 'TopComb.EquivariantVectorBundle.mapGroup_homIrrepClasses_tensorGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.mapGroup_homIrrepClasses_tensorGroup

#check @TopComb.EquivariantVectorBundle.injective_tensorGroup
/--
info: 'TopComb.EquivariantVectorBundle.injective_tensorGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.injective_tensorGroup

#check @TopComb.EquivariantVectorBundle.surjective_tensorGroup
/--
info: 'TopComb.EquivariantVectorBundle.surjective_tensorGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.surjective_tensorGroup

#check @TopComb.EquivariantVectorBundle.tensorGroupEquiv
/--
info: 'TopComb.EquivariantVectorBundle.tensorGroupEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.tensorGroupEquiv

#check @TopComb.EquivariantVectorBundle.tensorGroupEquiv_apply
/--
info: 'TopComb.EquivariantVectorBundle.tensorGroupEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.tensorGroupEquiv_apply

#check @TopComb.circleCharacter
/--
info: 'TopComb.circleCharacter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleCharacter

#check @TopComb.circleCharacter_apply
/--
info: 'TopComb.circleCharacter_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleCharacter_apply

#check @TopComb.isIrreducible_circleCharacter
/--
info: 'TopComb.isIrreducible_circleCharacter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIrreducible_circleCharacter

#check @TopComb.continuous_circleCharacter
/--
info: 'TopComb.continuous_circleCharacter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_circleCharacter

#check @TopComb.circle_zpow_injective
/--
info: 'TopComb.circle_zpow_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circle_zpow_injective

#check @TopComb.TopVectorBundle.rankAt
/--
info: 'TopComb.TopVectorBundle.rankAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.rankAt

#check @TopComb.TopVectorBundle.rankAt_cls
/--
info: 'TopComb.TopVectorBundle.rankAt_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.rankAt_cls

#check @TopComb.EquivariantVectorBundle.circleLineAction
/--
info: 'TopComb.EquivariantVectorBundle.circleLineAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.circleLineAction

#check @TopComb.EquivariantVectorBundle.circleLineBundle
/--
info: 'TopComb.EquivariantVectorBundle.circleLineBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.circleLineBundle

#check @TopComb.EquivariantVectorBundle.trivialRep_circleLineBundle
/--
info: 'TopComb.EquivariantVectorBundle.trivialRep_circleLineBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.trivialRep_circleLineBundle

#check @TopComb.EquivariantVectorBundle.not_surjective_tensorGroup
/--
info: 'TopComb.EquivariantVectorBundle.not_surjective_tensorGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.not_surjective_tensorGroup
