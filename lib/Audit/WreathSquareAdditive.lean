module

import TopComb.WreathSquare.AdditiveInclusion
import TopComb.WreathSquare.PowerProducts

/-!
Axiom audit of the library: the additive basis of the mod-2 cohomology of `(X × X × S^k)/±`, the
dimensions of the cohomology groups, induced maps, detection on a fibre and on the diagonal, products.
-/

#check @TopComb.Height.DoubleCover.exists_w₁_cup_eq
/-- info: 'TopComb.Height.DoubleCover.exists_w₁_cup_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.exists_w₁_cup_eq

#check @TopComb.Height.DoubleCover.transfer_cup_pull
/-- info: 'TopComb.Height.DoubleCover.transfer_cup_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.transfer_cup_pull

#check @TopComb.Height.DoubleCover.transferRing_mul_pullRing
/-- info: 'TopComb.Height.DoubleCover.transferRing_mul_pullRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.transferRing_mul_pullRing

#check @TopComb.Height.DoubleCover.transferRing_eq_zero_iff
/-- info: 'TopComb.Height.DoubleCover.transferRing_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.transferRing_eq_zero_iff

#check @TopComb.Height.DoubleCover.cls_w₁_mul_eq_zero_iff
/-- info: 'TopComb.Height.DoubleCover.cls_w₁_mul_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.cls_w₁_mul_eq_zero_iff

#check @TopComb.Height.DoubleCover.pullRing_eq_zero_iff
/-- info: 'TopComb.Height.DoubleCover.pullRing_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.pullRing_eq_zero_iff

#check @TopComb.Height.degreeBasis
/-- info: 'TopComb.Height.degreeBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.degreeBasis

#check @TopComb.Height.finrank_eq_card_degree
/-- info: 'TopComb.Height.finrank_eq_card_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.finrank_eq_card_degree

#check @TopComb.Height.pullRing_prodMap_injective
/-- info: 'TopComb.Height.pullRing_prodMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.pullRing_prodMap_injective

#check @TopComb.Height.exists_coefficient
/-- info: 'TopComb.Height.exists_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.exists_coefficient

#check @TopComb.WreathSquare.IsSwapSequence.basis
/-- info: 'TopComb.WreathSquare.IsSwapSequence.basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.IsSwapSequence.basis

#check @TopComb.WreathSquare.additiveBasis
/-- info: 'TopComb.WreathSquare.additiveBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.additiveBasis

#check @TopComb.WreathSquare.additiveBasis_inl
/-- info: 'TopComb.WreathSquare.additiveBasis_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.additiveBasis_inl

#check @TopComb.WreathSquare.additiveBasis_inr
/-- info: 'TopComb.WreathSquare.additiveBasis_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.additiveBasis_inr

#check @TopComb.WreathSquare.transferSphere_one
/-- info: 'TopComb.WreathSquare.transferSphere_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.transferSphere_one

#check @TopComb.WreathSquare.transferSphere_eq
/-- info: 'TopComb.WreathSquare.transferSphere_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.transferSphere_eq

#check @TopComb.WreathSquare.powerBasis
/-- info: 'TopComb.WreathSquare.powerBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.powerBasis

#check @TopComb.WreathSquare.powerBasis_inl
/-- info: 'TopComb.WreathSquare.powerBasis_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.powerBasis_inl

#check @TopComb.WreathSquare.powerBasis_inr
/-- info: 'TopComb.WreathSquare.powerBasis_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.powerBasis_inr

#check @TopComb.WreathSquare.exists_powerBasis_eq_cls
/-- info: 'TopComb.WreathSquare.exists_powerBasis_eq_cls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.exists_powerBasis_eq_cls

#check @TopComb.WreathSquare.two_mul_pairDim_add
/-- info: 'TopComb.WreathSquare.two_mul_pairDim_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.two_mul_pairDim_add

#check @TopComb.WreathSquare.finrank_cohomology
/-- info: 'TopComb.WreathSquare.finrank_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.finrank_cohomology

#check @TopComb.WreathSquare.pull_map_injective
/-- info: 'TopComb.WreathSquare.pull_map_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.pull_map_injective

#check @TopComb.WreathSquare.pull_inclusion_bijective
/-- info: 'TopComb.WreathSquare.pull_inclusion_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.pull_inclusion_bijective

#check @TopComb.WreathSquare.eq_zero_of_pull_fibre_of_pull_diagonal
/-- info: 'TopComb.WreathSquare.eq_zero_of_pull_fibre_of_pull_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.eq_zero_of_pull_fibre_of_pull_diagonal

#check @TopComb.WreathSquare.pull_ext_of_fibre_of_diagonal
/-- info: 'TopComb.WreathSquare.pull_ext_of_fibre_of_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.pull_ext_of_fibre_of_diagonal

#check @TopComb.WreathSquare.eq_zero_of_compatible
/-- info: 'TopComb.WreathSquare.eq_zero_of_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.eq_zero_of_compatible

#check @TopComb.WreathSquare.powerOp_cup
/-- info: 'TopComb.WreathSquare.powerOp_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.powerOp_cup

#check @TopComb.WreathSquare.cls_powerOp_mul
/-- info: 'TopComb.WreathSquare.cls_powerOp_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.cls_powerOp_mul

#check @TopComb.WreathSquare.powerOp_mul_pow_mul
/-- info: 'TopComb.WreathSquare.powerOp_mul_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.powerOp_mul_pow_mul

#check @TopComb.WreathSquare.cls_powerOp_add
/-- info: 'TopComb.WreathSquare.cls_powerOp_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.cls_powerOp_add

#check @TopComb.WreathSquare.transferClass_mul_powerOp
/-- info: 'TopComb.WreathSquare.transferClass_mul_powerOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.transferClass_mul_powerOp

#check @TopComb.WreathSquare.transferClass_mul_transferProd
/-- info: 'TopComb.WreathSquare.transferClass_mul_transferProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.transferClass_mul_transferProd

#check @TopComb.WreathSquare.transferSphere_mul_transferSphere
/-- info: 'TopComb.WreathSquare.transferSphere_mul_transferSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.transferSphere_mul_transferSphere

#check @TopComb.WreathSquare.firstClass_mul_eq_zero_iff
/-- info: 'TopComb.WreathSquare.firstClass_mul_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.firstClass_mul_eq_zero_iff
