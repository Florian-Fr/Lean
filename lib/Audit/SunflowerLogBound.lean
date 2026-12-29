import TopComb.Combinatorics.SunflowerLogBound

/-! # The sunflower bound of Bell, Chueluecha and Warnke, arXiv:2009.09327
The checks cover the encoding estimate, the fixed-error sampling bound, averaging over
disjoint classes, Lemma 2, Theorem 1 and its extension to singletons.
-/

#check TopComb.FiniteSample.bernoulliMean_large_fragment_le
/-- info: 'TopComb.FiniteSample.bernoulliMean_large_fragment_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteSample.bernoulliMean_large_fragment_le

#check TopComb.FiniteSample.bernoulliMean_union_samples
/-- info: 'TopComb.FiniteSample.bernoulliMean_union_samples' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteSample.bernoulliMean_union_samples

#check TopComb.FiniteSample.half_lt_bernoulliProb_hit_of_spread
/-- info: 'TopComb.FiniteSample.half_lt_bernoulliProb_hit_of_spread' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteSample.half_lt_bernoulliProb_hit_of_spread

#check TopComb.FiniteSample.exists_rate_of_spread
/-- info: 'TopComb.FiniteSample.exists_rate_of_spread' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteSample.exists_rate_of_spread

#check TopComb.FiniteSample.exists_pairwiseDisjoint_sum_ge
/-- info: 'TopComb.FiniteSample.exists_pairwiseDisjoint_sum_ge' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteSample.exists_pairwiseDisjoint_sum_ge

#check TopComb.FiniteSample.exists_disjoint_of_hit
/-- info: 'TopComb.FiniteSample.exists_disjoint_of_hit' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteSample.exists_disjoint_of_hit

#check TopComb.IsSpread.exists_matching_log
/-- info: 'TopComb.IsSpread.exists_matching_log' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSpread.exists_matching_log

#check TopComb.exists_matching_of_spread_log
/-- info: 'TopComb.exists_matching_of_spread_log' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_matching_of_spread_log

#check TopComb.exists_isSunflower_of_log_bound
/-- info: 'TopComb.exists_isSunflower_of_log_bound' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isSunflower_of_log_bound

#check TopComb.isLeast_sunflowerNumber
/-- info: 'TopComb.isLeast_sunflowerNumber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLeast_sunflowerNumber

#check TopComb.sunflowerNumber_le_log_pow
/-- info: 'TopComb.sunflowerNumber_le_log_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sunflowerNumber_le_log_pow

#check TopComb.exists_sunflowerNumber_le_log_pow
/-- info: 'TopComb.exists_sunflowerNumber_le_log_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sunflowerNumber_le_log_pow
