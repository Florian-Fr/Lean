module

import TopComb.WreathSquare.ConfigurationSquare

/-!
Axiom audit of the library: powers of transfers and of the classes of the wreath square; the double
cover of a character; the class of the last sign on ordered configurations modulo an iterated wreath
product; the powers of the total class of the bundle over the space of unordered configurations.
-/

#check @TopComb.Height.hRing_add_pow_two_pow
/-- info: 'TopComb.Height.hRing_add_pow_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.hRing_add_pow_two_pow

#check @TopComb.Height.DoubleCover.transferRing_mul_deck
/-- info: 'TopComb.Height.DoubleCover.transferRing_mul_deck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.transferRing_mul_deck

#check @TopComb.Height.DoubleCover.transferRing_pow_two_pow
/-- info: 'TopComb.Height.DoubleCover.transferRing_pow_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.transferRing_pow_two_pow

#check @TopComb.WreathSquare.exists_powerOp_pow_eq
/-- info: 'TopComb.WreathSquare.exists_powerOp_pow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.exists_powerOp_pow_eq

#check @TopComb.ProjectionBundle.HasRank.cls_sw_pow_two_pow_eq_zero
/-- info: 'TopComb.ProjectionBundle.HasRank.cls_sw_pow_two_pow_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.cls_sw_pow_two_pow_eq_zero

#check @TopComb.ProjectionBundle.HasRank.powerOp_sw_pow_two_pow_eq_zero
/-- info: 'TopComb.ProjectionBundle.HasRank.powerOp_sw_pow_two_pow_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.powerOp_sw_pow_two_pow_eq_zero

#check @TopComb.ProjectionBundle.HasRank.totalSW_wreath_pow_two_pow
/-- info: 'TopComb.ProjectionBundle.HasRank.totalSW_wreath_pow_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.totalSW_wreath_pow_two_pow

#check @TopComb.CharacterCover
/-- info: 'TopComb.CharacterCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CharacterCover

#check @TopComb.CharacterCover.isQuotientCoveringMap_proj
/-- info: 'TopComb.CharacterCover.isQuotientCoveringMap_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CharacterCover.isQuotientCoveringMap_proj

#check @TopComb.CharacterCover.isQuotientCoveringMap_section
/-- info: 'TopComb.CharacterCover.isQuotientCoveringMap_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CharacterCover.isQuotientCoveringMap_section

#check @TopComb.Height.DoubleCover.pull_w₁_of_character
/-- info: 'TopComb.Height.DoubleCover.pull_w₁_of_character' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.pull_w₁_of_character

#check @TopComb.Height.DoubleCover.transfer_cl
/-- info: 'TopComb.Height.DoubleCover.transfer_cl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.transfer_cl

#check @TopComb.Height.DoubleCover.transferRing_w₁_of_character
/-- info: 'TopComb.Height.DoubleCover.transferRing_w₁_of_character' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.transferRing_w₁_of_character

#check @TopComb.Height.DoubleCover.mul_add_w₁_pow_eq_zero
/-- info: 'TopComb.Height.DoubleCover.mul_add_w₁_pow_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.mul_add_w₁_pow_eq_zero

#check @TopComb.Height.DoubleCover.pow_w₁_eq_zero_of_character
/-- info: 'TopComb.Height.DoubleCover.pow_w₁_eq_zero_of_character' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.pow_w₁_eq_zero_of_character

#check @TopComb.Configuration.PermConf
/-- info: 'TopComb.Configuration.PermConf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.PermConf

#check @TopComb.Configuration.PermQuot
/-- info: 'TopComb.Configuration.PermQuot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.PermQuot

#check @TopComb.Configuration.isQuotientCoveringMap_permProj
/-- info: 'TopComb.Configuration.isQuotientCoveringMap_permProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.isQuotientCoveringMap_permProj

#check @TopComb.Configuration.pull_toUnordered_injective
/-- info: 'TopComb.Configuration.pull_toUnordered_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.pull_toUnordered_injective

#check @TopComb.Configuration.lastClass
/-- info: 'TopComb.Configuration.lastClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.lastClass

#check @TopComb.Configuration.cls_lastClass_zero_pow
/-- info: 'TopComb.Configuration.cls_lastClass_zero_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.cls_lastClass_zero_pow

#check @TopComb.Configuration.cls_lastClass_succ_pow
/-- info: 'TopComb.Configuration.cls_lastClass_succ_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.cls_lastClass_succ_pow

#check @TopComb.Configuration.cls_lastClass_pow_eq_zero
/-- info: 'TopComb.Configuration.cls_lastClass_pow_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.cls_lastClass_pow_eq_zero

#check @TopComb.Configuration.pullRing_totalSW_split
/-- info: 'TopComb.Configuration.pullRing_totalSW_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.pullRing_totalSW_split

#check @TopComb.Configuration.totalSW_pow_add
/-- info: 'TopComb.Configuration.totalSW_pow_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.totalSW_pow_add

#check @TopComb.Configuration.pull_towerSquareMap_firstClass
/-- info: 'TopComb.Configuration.pull_towerSquareMap_firstClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.pull_towerSquareMap_firstClass

#check @TopComb.Configuration.pullRing_totalSW_square
/-- info: 'TopComb.Configuration.pullRing_totalSW_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.pullRing_totalSW_square

#check @TopComb.Configuration.totalSW_configurationBundle_two_pow_pow
/-- info: 'TopComb.Configuration.totalSW_configurationBundle_two_pow_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.totalSW_configurationBundle_two_pow_pow

#check @TopComb.Configuration.totalSW_configurationBundle_pow
/-- info: 'TopComb.Configuration.totalSW_configurationBundle_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.totalSW_configurationBundle_pow

#check @TopComb.Configuration.totalSW_copies_configurationBundle_eq_one
/-- info: 'TopComb.Configuration.totalSW_copies_configurationBundle_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.totalSW_copies_configurationBundle_eq_one

#check @TopComb.Configuration.dualSW_copies_configurationBundle_eq_zero
/-- info: 'TopComb.Configuration.dualSW_copies_configurationBundle_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_copies_configurationBundle_eq_zero

#check @TopComb.Configuration.totalSW_copies_configurationBundle_eq
/-- info: 'TopComb.Configuration.totalSW_copies_configurationBundle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.totalSW_copies_configurationBundle_eq

#check @TopComb.Configuration.dualSW_copies_configurationBundle_ne_zero_iff
/-- info: 'TopComb.Configuration.dualSW_copies_configurationBundle_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_copies_configurationBundle_ne_zero_iff
