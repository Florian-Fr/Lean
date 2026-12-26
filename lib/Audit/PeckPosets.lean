import TopComb.PeckPosets.Overview

/-! Peck posets, representations of `sl₂` on posets, the Erdős–Moser conjecture. -/

#check @TopComb.PeckPosets.card_le_finrank_ker_pow
/--
info: 'TopComb.PeckPosets.card_le_finrank_ker_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeckPosets.card_le_finrank_ker_pow

#check @TopComb.PeckPosets.HasLefschetzProperty.finrank_ker_pow_le
/--
info: 'TopComb.PeckPosets.HasLefschetzProperty.finrank_ker_pow_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeckPosets.HasLefschetzProperty.finrank_ker_pow_le

#check @TopComb.PeckPosets.HasLefschetzProperty.card_le_sum_middle
/--
info: 'TopComb.PeckPosets.HasLefschetzProperty.card_le_sum_middle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeckPosets.HasLefschetzProperty.card_le_sum_middle

#check @TopComb.PeckPosets.HasLefschetzProperty.card_le_of_isAntichain
/--
info: 'TopComb.PeckPosets.HasLefschetzProperty.card_le_of_isAntichain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeckPosets.HasLefschetzProperty.card_le_of_isAntichain

#check @TopComb.PeckPosets.HasLefschetzProperty.isPeck
/--
info: 'TopComb.PeckPosets.HasLefschetzProperty.isPeck' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeckPosets.HasLefschetzProperty.isPeck

#check @TopComb.PeckPosets.IsSlTwoPair.isSl2Triple
/--
info: 'TopComb.PeckPosets.IsSlTwoPair.isSl2Triple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeckPosets.IsSlTwoPair.isSl2Triple

#check @TopComb.PeckPosets.IsSlTwoPair.hasLefschetzProperty
/--
info: 'TopComb.PeckPosets.IsSlTwoPair.hasLefschetzProperty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeckPosets.IsSlTwoPair.hasLefschetzProperty

#check @TopComb.PeckPosets.IsSlTwoPair.isPeck
/--
info: 'TopComb.PeckPosets.IsSlTwoPair.isPeck' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeckPosets.IsSlTwoPair.isPeck

#check @TopComb.PeckPosets.IsSlTwoPair.prod
/--
info: 'TopComb.PeckPosets.IsSlTwoPair.prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeckPosets.IsSlTwoPair.prod

#check @TopComb.PeckPosets.DistinctParts.ofParts_image_le_iff
/--
info: 'TopComb.PeckPosets.DistinctParts.ofParts_image_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeckPosets.DistinctParts.ofParts_image_le_iff

#check @TopComb.PeckPosets.DistinctParts.covBy_iff_isRaise
/--
info: 'TopComb.PeckPosets.DistinctParts.covBy_iff_isRaise' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeckPosets.DistinctParts.covBy_iff_isRaise

#check @TopComb.PeckPosets.DistinctParts.rank_eq_of_covBy
/--
info: 'TopComb.PeckPosets.DistinctParts.rank_eq_of_covBy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeckPosets.DistinctParts.rank_eq_of_covBy

#check @TopComb.PeckPosets.DistinctParts.rank_top
/--
info: 'TopComb.PeckPosets.DistinctParts.rank_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeckPosets.DistinctParts.rank_top

#check @TopComb.PeckPosets.DistinctParts.isSlTwoPair
/--
info: 'TopComb.PeckPosets.DistinctParts.isSlTwoPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeckPosets.DistinctParts.isSlTwoPair

#check @TopComb.PeckPosets.DistinctParts.isPeck
/--
info: 'TopComb.PeckPosets.DistinctParts.isPeck' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeckPosets.DistinctParts.isPeck

#check @TopComb.PeckPosets.DistinctParts.weight_strictMono
/--
info: 'TopComb.PeckPosets.DistinctParts.weight_strictMono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeckPosets.DistinctParts.weight_strictMono

#check @TopComb.PeckPosets.middleRankNumber_le_balanced
/--
info: 'TopComb.PeckPosets.middleRankNumber_le_balanced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeckPosets.middleRankNumber_le_balanced

#check @TopComb.PeckPosets.subsetSumCount_le_of_pos
/--
info: 'TopComb.PeckPosets.subsetSumCount_le_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeckPosets.subsetSumCount_le_of_pos

#check @TopComb.PeckPosets.subsetSumCount_le
/--
info: 'TopComb.PeckPosets.subsetSumCount_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeckPosets.subsetSumCount_le

#check @TopComb.PeckPosets.subsetSumCount_le_symmetric
/--
info: 'TopComb.PeckPosets.subsetSumCount_le_symmetric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeckPosets.subsetSumCount_le_symmetric

#check @TopComb.PeckPosets.card_filter_sum_eq_le_eight
/--
info: 'TopComb.PeckPosets.card_filter_sum_eq_le_eight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeckPosets.card_filter_sum_eq_le_eight
