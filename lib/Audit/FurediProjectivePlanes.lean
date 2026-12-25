module

import TopComb.Combinatorics.IndependentSetBrooks
import TopComb.Combinatorics.FurediProjectivePlanes

/-! # Axiom audit: fractional matchings and disjoint projective planes -/

#check TopComb.exists_isIndepSet_of_cliqueFree
/--
info: 'TopComb.exists_isIndepSet_of_cliqueFree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isIndepSet_of_cliqueFree

#check TopComb.exists_isIndepSet_of_degree_le
/--
info: 'TopComb.exists_isIndepSet_of_degree_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isIndepSet_of_degree_le

#check TopComb.exists_matching_and_projectivePlanes
/--
info: 'TopComb.exists_matching_and_projectivePlanes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_matching_and_projectivePlanes

#check TopComb.regular_of_forall_lt_sum_meeting
/--
info: 'TopComb.regular_of_forall_lt_sum_meeting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regular_of_forall_lt_sum_meeting

#check TopComb.fracMatchingWeight_le_of_projectivePlanes_of_matchingNum_le
/--
info: 'TopComb.fracMatchingWeight_le_of_projectivePlanes_of_matchingNum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fracMatchingWeight_le_of_projectivePlanes_of_matchingNum_le

#check TopComb.fracMatchingWeight_le_of_projectivePlanes
/--
info: 'TopComb.fracMatchingWeight_le_of_projectivePlanes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fracMatchingWeight_le_of_projectivePlanes

#check TopComb.exists_isFracVertexCover_cost_le_of_projectivePlanes
/--
info: 'TopComb.exists_isFracVertexCover_cost_le_of_projectivePlanes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isFracVertexCover_cost_le_of_projectivePlanes

#check TopComb.fracMatchingWeight_le_of_no_projectivePlane
/--
info: 'TopComb.fracMatchingWeight_le_of_no_projectivePlane' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fracMatchingWeight_le_of_no_projectivePlane

#check TopComb.exists_projectivePlanes_of_le_fracMatchingWeight
/--
info: 'TopComb.exists_projectivePlanes_of_le_fracMatchingWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_projectivePlanes_of_le_fracMatchingWeight
