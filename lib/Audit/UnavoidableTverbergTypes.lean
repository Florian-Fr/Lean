import TopComb.Por.UnavoidableTypes

/-! Check the public statements and reject any axiom beyond Lean's three standard axioms. -/

#check TopComb.factorial_mul_ncard_tverbergPartitions
#check TopComb.ncard_colorful
#check TopComb.hullsMeet_stretchedPts_iff
#check TopComb.not_hullsMeet_avoidable_of_colorful
#check TopComb.hullsMeet_avoidable_of_not_colorful
#check TopComb.exists_subseq_hullsMeet_iff_colorful
#check TopComb.hullsMeet_unavoidable_of_colorful
#check TopComb.not_hullsMeet_unavoidable_of_not_colorful
#check TopComb.ncard_tverbergPartitions_stretchedPts

/-- info: 'TopComb.factorial_mul_ncard_tverbergPartitions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.factorial_mul_ncard_tverbergPartitions

/-- info: 'TopComb.ncard_colorful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.ncard_colorful

/-- info: 'TopComb.hullsMeet_stretchedPts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.hullsMeet_stretchedPts_iff

/-- info: 'TopComb.not_hullsMeet_avoidable_of_colorful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.not_hullsMeet_avoidable_of_colorful

/-- info: 'TopComb.hullsMeet_avoidable_of_not_colorful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.hullsMeet_avoidable_of_not_colorful

/-- info: 'TopComb.exists_subseq_hullsMeet_iff_colorful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_subseq_hullsMeet_iff_colorful

/-- info: 'TopComb.hullsMeet_unavoidable_of_colorful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.hullsMeet_unavoidable_of_colorful

/-- info: 'TopComb.not_hullsMeet_unavoidable_of_not_colorful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.not_hullsMeet_unavoidable_of_not_colorful

/-- info: 'TopComb.ncard_tverbergPartitions_stretchedPts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.ncard_tverbergPartitions_stretchedPts
