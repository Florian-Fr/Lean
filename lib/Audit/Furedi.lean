module

import TopComb.Combinatorics.Furedi

/-! Audit of Füredi's rank bound (`TopComb/Combinatorics/Furedi.lean`). -/

#check @TopComb.exists_heavy_edge_of_rank_le
#check @TopComb.fracMatchingWeight_le_of_rank_le_of_matchingNum_le
#check @TopComb.fracMatchingWeight_le_of_rank_le
#check @TopComb.exists_isFracVertexCover_cost_le_of_rank_le

/-- info: 'TopComb.exists_heavy_edge_of_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_heavy_edge_of_rank_le

/-- info: 'TopComb.fracMatchingWeight_le_of_rank_le_of_matchingNum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fracMatchingWeight_le_of_rank_le_of_matchingNum_le

/-- info: 'TopComb.fracMatchingWeight_le_of_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fracMatchingWeight_le_of_rank_le

/-- info: 'TopComb.exists_isFracVertexCover_cost_le_of_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isFracVertexCover_cost_le_of_rank_le
