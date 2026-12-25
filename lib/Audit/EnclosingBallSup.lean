module

import TopComb.Convex.EnclosingBallSup

/-! # Axiom audit: enclosing balls with centre in the convex hull for the maximum norm -/

#check TopComb.exists_mem_closure_convexHull_forall_dist_le
/--
info: 'TopComb.exists_mem_closure_convexHull_forall_dist_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_closure_convexHull_forall_dist_le

#check TopComb.dist_single_one_le
/--
info: 'TopComb.dist_single_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dist_single_one_le

#check TopComb.exists_single_dist_ge
/--
info: 'TopComb.exists_single_dist_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_single_dist_ge
