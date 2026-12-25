module

import TopComb.Convex.EnclosingBallHilbert

/-! # Axiom audit: enclosing balls in Hilbert space -/

#check TopComb.exists_forall_dist_le_div_sqrt_two
/--
info: 'TopComb.exists_forall_dist_le_div_sqrt_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_dist_le_div_sqrt_two

#check TopComb.exists_orthonormal_enclosing_radius_ge
/--
info: 'TopComb.exists_orthonormal_enclosing_radius_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthonormal_enclosing_radius_ge
