module

import TopComb.Convex.JungExtension

/-! # Axiom audit: Dekster's extension of Jung's theorem -/

#check TopComb.Jung.exists_bilin_le_neg_one_div
/--
info: 'TopComb.Jung.exists_bilin_le_neg_one_div' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.exists_bilin_le_neg_one_div

#check TopComb.Jung.exists_simplex_of_neg_le_bilin
/--
info: 'TopComb.Jung.exists_simplex_of_neg_le_bilin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.exists_simplex_of_neg_le_bilin

#check TopComb.Jung.shortEdge_le
/--
info: 'TopComb.Jung.shortEdge_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.shortEdge_le

#check TopComb.Jung.shortEdge_of_mul_sq_eq
/--
info: 'TopComb.Jung.shortEdge_of_mul_sq_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.shortEdge_of_mul_sq_eq

#check TopComb.Jung.exists_simplex_of_diam_lt
/--
info: 'TopComb.Jung.exists_simplex_of_diam_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.exists_simplex_of_diam_lt

#check TopComb.Jung.exists_simplex_edge_eq_shortEdge
/--
info: 'TopComb.Jung.exists_simplex_edge_eq_shortEdge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.exists_simplex_edge_eq_shortEdge

#check TopComb.Jung.exists_circumradius_eq_one_diam_eq
/--
info: 'TopComb.Jung.exists_circumradius_eq_one_diam_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.exists_circumradius_eq_one_diam_eq
