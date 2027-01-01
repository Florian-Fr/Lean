import TopComb.TverbergCounts.LowerBounds
import TopComb.TverbergCounts.OrderedPartitions

/-! The lower bounds of *The number of Tverberg partitions beyond prime powers* (arXiv:2610.32086):
Theorems 1.4 and 1.9, Corollaries 1.5, 1.6 and 1.10, Lemmas 4.3, 4.4 and 4.5 and the discussion of
general position: public statements and their transitive axioms. No statement has a cited theorem
as a hypothesis. -/

#check TopComb.TverbergCounts.averaged_le_tverbergCount
/--
info: 'TopComb.TverbergCounts.averaged_le_tverbergCount' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.averaged_le_tverbergCount

#check TopComb.TverbergCounts.le_tverbergCount
/--
info: 'TopComb.TverbergCounts.le_tverbergCount' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.le_tverbergCount

#check TopComb.TverbergCounts.largestPrimePower_le_tverbergCount
/--
info: 'TopComb.TverbergCounts.largestPrimePower_le_tverbergCount' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.largestPrimePower_le_tverbergCount

#check TopComb.TverbergCounts.mul_blockRate_pow_le_tverbergCount
/--
info: 'TopComb.TverbergCounts.mul_blockRate_pow_le_tverbergCount' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.mul_blockRate_pow_le_tverbergCount

#check TopComb.TverbergCounts.blockRate_le_liminf_limsup_le
/--
info: 'TopComb.TverbergCounts.blockRate_le_liminf_limsup_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.blockRate_le_liminf_limsup_le

#check TopComb.TverbergCounts.max_blockRate_averagedRate_le_liminf
/--
info: 'TopComb.TverbergCounts.max_blockRate_averagedRate_le_liminf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.max_blockRate_averagedRate_le_liminf

#check TopComb.TverbergCounts.blockBound_le_averagedBound
/--
info: 'TopComb.TverbergCounts.blockBound_le_averagedBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.blockBound_le_averagedBound

#check TopComb.TverbergCounts.isGreatest_blockRate
/--
info: 'TopComb.TverbergCounts.isGreatest_blockRate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.isGreatest_blockRate

#check TopComb.TverbergCounts.isGreatest_averagedRate
/--
info: 'TopComb.TverbergCounts.isGreatest_averagedRate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.isGreatest_averagedRate

#check TopComb.TverbergCounts.existsUnique_pos_root
/--
info: 'TopComb.TverbergCounts.existsUnique_pos_root' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.existsUnique_pos_root

#check TopComb.TverbergCounts.isMaxOn_averagedRateTerm
/--
info: 'TopComb.TverbergCounts.isMaxOn_averagedRateTerm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.isMaxOn_averagedRateTerm

#check TopComb.TverbergCounts.three_le_largestPrimePower
/--
info: 'TopComb.TverbergCounts.three_le_largestPrimePower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.three_le_largestPrimePower

#check TopComb.TverbergCounts.choose_mul_sum_pow_pairsWithin
/--
info: 'TopComb.TverbergCounts.choose_mul_sum_pow_pairsWithin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.choose_mul_sum_pow_pairsWithin

#check TopComb.TverbergCounts.tendsto_choose_rpow_one_div
/--
info: 'TopComb.TverbergCounts.tendsto_choose_rpow_one_div' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.tendsto_choose_rpow_one_div

#check TopComb.TverbergCounts.ncard_isTverbergPartition
/--
info: 'TopComb.TverbergCounts.ncard_isTverbergPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.ncard_isTverbergPartition

#check TopComb.TverbergCounts.ncard_isTverbergFace
/--
info: 'TopComb.TverbergCounts.ncard_isTverbergFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.ncard_isTverbergFace

#check TopComb.TverbergCounts.IsTverbergPartition.eq_one_of_comp_eq
/--
info: 'TopComb.TverbergCounts.IsTverbergPartition.eq_one_of_comp_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.IsTverbergPartition.eq_one_of_comp_eq

#check TopComb.TverbergCounts.card_filter_le_of_isGood
/--
info: 'TopComb.TverbergCounts.card_filter_le_of_isGood' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.card_filter_le_of_isGood

#check TopComb.TverbergCounts.card_fits_translates
/--
info: 'TopComb.TverbergCounts.card_fits_translates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.card_fits_translates

#check TopComb.TverbergCounts.sub_mul_le_two_mul_blockPairs
/--
info: 'TopComb.TverbergCounts.sub_mul_le_two_mul_blockPairs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.sub_mul_le_two_mul_blockPairs

#check TopComb.TverbergCounts.dense_isInGeneralPosition
/--
info: 'TopComb.TverbergCounts.dense_isInGeneralPosition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.dense_isInGeneralPosition

#check TopComb.TverbergCounts.IsInGeneralPosition.sum_card_eq_and_card_le
/--
info: 'TopComb.TverbergCounts.IsInGeneralPosition.sum_card_eq_and_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.IsInGeneralPosition.sum_card_eq_and_card_le

#check TopComb.TverbergCounts.le_tverbergCount_of_isInGeneralPosition
/--
info: 'TopComb.TverbergCounts.le_tverbergCount_of_isInGeneralPosition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.le_tverbergCount_of_isInGeneralPosition

#check TopComb.TverbergCounts.minTverbergCount_le
/--
info: 'TopComb.TverbergCounts.minTverbergCount_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergCounts.minTverbergCount_le
