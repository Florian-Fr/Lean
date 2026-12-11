import TopComb.Convex.WeightedVariance

/-! Exact axiom guards for the reusable weighted-variance lemmas. -/

#check TopComb.Convex.weighted_sq_norm_sub

/-- info: 'TopComb.Convex.weighted_sq_norm_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Convex.weighted_sq_norm_sub

#check TopComb.Convex.weighted_variance

/-- info: 'TopComb.Convex.weighted_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Convex.weighted_variance

#check TopComb.Convex.weighted_parallel_axis

/-- info: 'TopComb.Convex.weighted_parallel_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Convex.weighted_parallel_axis

#check TopComb.Convex.weighted_pairwise_sq_dist

/-- info: 'TopComb.Convex.weighted_pairwise_sq_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Convex.weighted_pairwise_sq_dist

#check TopComb.Convex.weighted_variance_le_diameter

/-- info: 'TopComb.Convex.weighted_variance_le_diameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Convex.weighted_variance_le_diameter

#check TopComb.Convex.inv_le_sum_sq_of_card_le

/-- info: 'TopComb.Convex.inv_le_sum_sq_of_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Convex.inv_le_sum_sq_of_card_le
