module

import TopComb.BurnsideRing.CartanContinuousDiscrete
import TopComb.BurnsideRing.CartanContinuousAverage
import TopComb.BurnsideRing.CartanContinuousRetract
import TopComb.BurnsideRing.CartanContinuousHomotopy

/-! Axiom checks for continuous equivariant K⁰ in IV (10.21). -/

#check @TopComb.BurnsideRing.MatrixContinuous.const
/--
info: 'TopComb.BurnsideRing.MatrixContinuous.const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.MatrixContinuous.const

#check @TopComb.BurnsideRing.MatrixContinuous.add
/--
info: 'TopComb.BurnsideRing.MatrixContinuous.add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.MatrixContinuous.add

#check @TopComb.BurnsideRing.MatrixContinuous.neg
/--
info: 'TopComb.BurnsideRing.MatrixContinuous.neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.MatrixContinuous.neg

#check @TopComb.BurnsideRing.MatrixContinuous.linear
/--
info: 'TopComb.BurnsideRing.MatrixContinuous.linear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.MatrixContinuous.linear

#check @TopComb.BurnsideRing.MatrixContinuous.pull
/--
info: 'TopComb.BurnsideRing.MatrixContinuous.pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.MatrixContinuous.pull

#check @TopComb.BurnsideRing.MatrixContinuous.coordinates
/--
info: 'TopComb.BurnsideRing.MatrixContinuous.coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.MatrixContinuous.coordinates

#check @TopComb.BurnsideRing.MatrixContinuous.bilinear
/--
info: 'TopComb.BurnsideRing.MatrixContinuous.bilinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.MatrixContinuous.bilinear

#check @TopComb.BurnsideRing.MatrixContinuous.comp
/--
info: 'TopComb.BurnsideRing.MatrixContinuous.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.MatrixContinuous.comp

#check @TopComb.BurnsideRing.MatrixContinuous.tensor
/--
info: 'TopComb.BurnsideRing.MatrixContinuous.tensor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.MatrixContinuous.tensor

#check @TopComb.BurnsideRing.Regular.add
/--
info: 'TopComb.BurnsideRing.Regular.add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Regular.add

#check @TopComb.BurnsideRing.Regular.neg
/--
info: 'TopComb.BurnsideRing.Regular.neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Regular.neg

#check @TopComb.BurnsideRing.Regular.zero
/--
info: 'TopComb.BurnsideRing.Regular.zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Regular.zero

#check @TopComb.BurnsideRing.Regular.comp
/--
info: 'TopComb.BurnsideRing.Regular.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Regular.comp

#check @TopComb.BurnsideRing.Regular.constant
/--
info: 'TopComb.BurnsideRing.Regular.constant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Regular.constant

#check @TopComb.BurnsideRing.ContinuousBundle.idempotent
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.idempotent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.idempotent

#check @TopComb.BurnsideRing.ContinuousBundle.directSum
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.directSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.directSum

#check @TopComb.BurnsideRing.Regular.tensor
/--
info: 'TopComb.BurnsideRing.Regular.tensor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Regular.tensor

#check @TopComb.BurnsideRing.ContinuousBundle.tensor
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.tensor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.tensor

#check @TopComb.BurnsideRing.ContinuousBundle.tensorAssoc_refl
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.tensorAssoc_refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.tensorAssoc_refl

#check @TopComb.BurnsideRing.ContinuousBundle.tensorLeft_refl
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.tensorLeft_refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.tensorLeft_refl

#check @TopComb.BurnsideRing.ContinuousBundle.tensorRight_refl
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.tensorRight_refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.tensorRight_refl

#check @TopComb.BurnsideRing.ContinuousBundle.inducingData
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.inducingData' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.inducingData

#check @TopComb.BurnsideRing.ContinuousBundle.productInvariant_tensor
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.productInvariant_tensor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.productInvariant_tensor

#check @TopComb.BurnsideRing.productBundleK
/--
info: 'TopComb.BurnsideRing.productBundleK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.productBundleK

#check @TopComb.BurnsideRing.productBundleK_of
/--
info: 'TopComb.BurnsideRing.productBundleK_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.productBundleK_of

#check @TopComb.BurnsideRing.forgetContinuousK
/--
info: 'TopComb.BurnsideRing.forgetContinuousK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.forgetContinuousK

#check @TopComb.BurnsideRing.forgetContinuousK_of
/--
info: 'TopComb.BurnsideRing.forgetContinuousK_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.forgetContinuousK_of

#check @TopComb.BurnsideRing.forgetContinuousK_productBundleK
/--
info: 'TopComb.BurnsideRing.forgetContinuousK_productBundleK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.forgetContinuousK_productBundleK

#check @TopComb.BurnsideRing.continuousKCartanEquiv
/--
info: 'TopComb.BurnsideRing.continuousKCartanEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuousKCartanEquiv

#check @TopComb.BurnsideRing.continuousKCartanEquiv_apply
/--
info: 'TopComb.BurnsideRing.continuousKCartanEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuousKCartanEquiv_apply

#check @TopComb.BurnsideRing.ContinuousBundle.pullInvariant_tensor
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.pullInvariant_tensor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.pullInvariant_tensor

#check @TopComb.BurnsideRing.pullContinuousK
/--
info: 'TopComb.BurnsideRing.pullContinuousK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pullContinuousK

#check @TopComb.BurnsideRing.pullContinuousK_of
/--
info: 'TopComb.BurnsideRing.pullContinuousK_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pullContinuousK_of

#check @TopComb.BurnsideRing.pullContinuousK_productBundleK
/--
info: 'TopComb.BurnsideRing.pullContinuousK_productBundleK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pullContinuousK_productBundleK

#check @TopComb.BurnsideRing.forgetContinuousK_pull
/--
info: 'TopComb.BurnsideRing.forgetContinuousK_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.forgetContinuousK_pull

#check @TopComb.BurnsideRing.pullContinuousKLinear
/--
info: 'TopComb.BurnsideRing.pullContinuousKLinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pullContinuousKLinear

#check @TopComb.BurnsideRing.continuousKCartanEquiv_natural
/--
info: 'TopComb.BurnsideRing.continuousKCartanEquiv_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuousKCartanEquiv_natural

#check @TopComb.BurnsideRing.Averaging.Presentation.arrow_eq
/--
info: 'TopComb.BurnsideRing.Averaging.Presentation.arrow_eq' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Averaging.Presentation.arrow_eq

#check @TopComb.BurnsideRing.Averaging.Presentation.into_eq
/--
info: 'TopComb.BurnsideRing.Averaging.Presentation.into_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Averaging.Presentation.into_eq

#check @TopComb.BurnsideRing.Averaging.Presentation.out_eq
/--
info: 'TopComb.BurnsideRing.Averaging.Presentation.out_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Averaging.Presentation.out_eq

#check @TopComb.BurnsideRing.Averaging.Presentation.out_into
/--
info: 'TopComb.BurnsideRing.Averaging.Presentation.out_into' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Averaging.Presentation.out_into

#check @TopComb.BurnsideRing.Averaging.Presentation.into_action
/--
info: 'TopComb.BurnsideRing.Averaging.Presentation.into_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Averaging.Presentation.into_action

#check @TopComb.BurnsideRing.Averaging.Presentation.out_action
/--
info: 'TopComb.BurnsideRing.Averaging.Presentation.out_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Averaging.Presentation.out_action

#check @TopComb.BurnsideRing.Averaging.Presentation.embed_average
/--
info: 'TopComb.BurnsideRing.Averaging.Presentation.embed_average' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Averaging.Presentation.embed_average

#check @TopComb.BurnsideRing.Averaging.Presentation.matrixAt_apply
/--
info: 'TopComb.BurnsideRing.Averaging.Presentation.matrixAt_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Averaging.Presentation.matrixAt_apply

#check @TopComb.BurnsideRing.Averaging.Presentation.block_eq
/--
info: 'TopComb.BurnsideRing.Averaging.Presentation.block_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Averaging.Presentation.block_eq

#check @TopComb.BurnsideRing.Averaging.Presentation.matrixAt_continuous
/--
info: 'TopComb.BurnsideRing.Averaging.Presentation.matrixAt_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Averaging.Presentation.matrixAt_continuous

#check @TopComb.BurnsideRing.Averaging.Presentation.average_regular
/--
info: 'TopComb.BurnsideRing.Averaging.Presentation.average_regular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Averaging.Presentation.average_regular

#check @TopComb.BurnsideRing.Averaging.Presentation.equivariant
/--
info: 'TopComb.BurnsideRing.Averaging.Presentation.equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Averaging.Presentation.equivariant

#check @TopComb.BurnsideRing.Averaging.Presentation.equivariant_family
/--
info: 'TopComb.BurnsideRing.Averaging.Presentation.equivariant_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Averaging.Presentation.equivariant_family

#check @TopComb.BurnsideRing.DiscreteBundle.translate_apply
/--
info: 'TopComb.BurnsideRing.DiscreteBundle.translate_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.DiscreteBundle.translate_apply

#check @TopComb.BurnsideRing.DiscreteBundle.sectionsRep
/--
info: 'TopComb.BurnsideRing.DiscreteBundle.sectionsRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.DiscreteBundle.sectionsRep

#check @TopComb.BurnsideRing.DiscreteBundle.translate_single
/--
info: 'TopComb.BurnsideRing.DiscreteBundle.translate_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.DiscreteBundle.translate_single

#check @TopComb.BurnsideRing.DiscreteBundle.insert_evaluate
/--
info: 'TopComb.BurnsideRing.DiscreteBundle.insert_evaluate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.DiscreteBundle.insert_evaluate

#check @TopComb.BurnsideRing.continuousKDiscreteEquiv
/--
info: 'TopComb.BurnsideRing.continuousKDiscreteEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuousKDiscreteEquiv

#check @TopComb.BurnsideRing.continuousKDiscreteEquiv_apply
/--
info: 'TopComb.BurnsideRing.continuousKDiscreteEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuousKDiscreteEquiv_apply

#check @TopComb.BurnsideRing.ContinuousBundle.inclusion_projection
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.inclusion_projection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.inclusion_projection

#check @TopComb.BurnsideRing.ContinuousBundle.exists_complement_of_retract
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.exists_complement_of_retract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.exists_complement_of_retract

#check @TopComb.BurnsideRing.ContinuousBundle.exists_complement
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.exists_complement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.exists_complement

#check @TopComb.BurnsideRing.continuousK_exists_bundle_sub_product
/--
info: 'TopComb.BurnsideRing.continuousK_exists_bundle_sub_product' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuousK_exists_bundle_sub_product

#check @TopComb.BurnsideRing.Regular.matrix_id
/--
info: 'TopComb.BurnsideRing.Regular.matrix_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Regular.matrix_id

#check @TopComb.BurnsideRing.Regular.matrix_comp
/--
info: 'TopComb.BurnsideRing.Regular.matrix_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Regular.matrix_comp

#check @TopComb.BurnsideRing.Regular.matrix_continuous_iff
/--
info: 'TopComb.BurnsideRing.Regular.matrix_continuous_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Regular.matrix_continuous_iff

#check @TopComb.BurnsideRing.Regular.isIso_of_det
/--
info: 'TopComb.BurnsideRing.Regular.isIso_of_det' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Regular.isIso_of_det

#check @TopComb.BurnsideRing.Regular.inverse_continuous
/--
info: 'TopComb.BurnsideRing.Regular.inverse_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Regular.inverse_continuous

#check @TopComb.BurnsideRing.Regular.continuous_det
/--
info: 'TopComb.BurnsideRing.Regular.continuous_det' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Regular.continuous_det

#check @TopComb.BurnsideRing.Regular.isIso
/--
info: 'TopComb.BurnsideRing.Regular.isIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Regular.isIso

#check @TopComb.BurnsideRing.Regular.inverse
/--
info: 'TopComb.BurnsideRing.Regular.inverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Regular.inverse

#check @TopComb.BurnsideRing.ContinuousBundle.comparison_self
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.comparison_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.comparison_self

#check @TopComb.BurnsideRing.ContinuousBundle.comparison_intertwines
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.comparison_intertwines' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.comparison_intertwines

#check @TopComb.BurnsideRing.ContinuousBundle.restrict_iso
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.restrict_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.restrict_iso

#check @TopComb.BurnsideRing.ContinuousBundle.regular_comparison
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.regular_comparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.regular_comparison

#check @TopComb.BurnsideRing.ContinuousBundle.pulledProjection_idempotent
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.pulledProjection_idempotent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.pulledProjection_idempotent

#check @TopComb.BurnsideRing.ContinuousBundle.regular_pulledProjection
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.regular_pulledProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.regular_pulledProjection

#check @TopComb.BurnsideRing.ContinuousBundle.exists_iso_of_det
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.exists_iso_of_det' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.exists_iso_of_det

#check @TopComb.BurnsideRing.ContinuousBundle.continuous_slice
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.continuous_slice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.continuous_slice

#check @TopComb.BurnsideRing.ContinuousBundle.entry_pulled
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.entry_pulled' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.entry_pulled

#check @TopComb.BurnsideRing.ContinuousBundle.det_pulled
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.det_pulled' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.det_pulled

#check @TopComb.BurnsideRing.ContinuousBundle.testDet_self
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.testDet_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.testDet_self

#check @TopComb.BurnsideRing.ContinuousBundle.continuous_testDet
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.continuous_testDet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.continuous_testDet

#check @TopComb.BurnsideRing.ContinuousBundle.uniform_nearby
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.uniform_nearby' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.uniform_nearby

#check @TopComb.BurnsideRing.ContinuousBundle.nonvanishing_nearby
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.nonvanishing_nearby' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.nonvanishing_nearby

#check @TopComb.BurnsideRing.ContinuousBundle.pull_locally_iso
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.pull_locally_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.pull_locally_iso

#check @TopComb.BurnsideRing.pullContinuousK_homotopy
/--
info: 'TopComb.BurnsideRing.pullContinuousK_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pullContinuousK_homotopy
