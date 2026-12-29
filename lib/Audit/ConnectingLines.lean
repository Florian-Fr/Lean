module

import TopComb.Combinatorics.ConnectingLines

/-! # Axiom audit: the number of lines determined by a finite set of points -/

#check TopComb.ConnectingLines.card_le_ncard_and
/--
info: 'TopComb.ConnectingLines.card_le_ncard_and' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnectingLines.card_le_ncard_and

#check TopComb.card_le_ncard_connectingLines_affine
/--
info: 'TopComb.card_le_ncard_connectingLines_affine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_ncard_connectingLines_affine

#check TopComb.exists_mem_line_of_ncard_connectingLines_eq
/--
info: 'TopComb.exists_mem_line_of_ncard_connectingLines_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_line_of_ncard_connectingLines_eq

#check TopComb.card_le_ncard_connectingLines_projective
/--
info: 'TopComb.card_le_ncard_connectingLines_projective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_ncard_connectingLines_projective

#check TopComb.exists_mem_projectivization_of_ncard_connectingLines_eq
/--
info: 'TopComb.exists_mem_projectivization_of_ncard_connectingLines_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_projectivization_of_ncard_connectingLines_eq

#check TopComb.card_le_ncard_connectingLines_realProjectivePlane
/--
info: 'TopComb.card_le_ncard_connectingLines_realProjectivePlane' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_ncard_connectingLines_realProjectivePlane

#check TopComb.sylvester_gallai_projective
/--
info: 'TopComb.sylvester_gallai_projective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sylvester_gallai_projective

#check TopComb.three_le_ncard_ordinaryLines
/--
info: 'TopComb.three_le_ncard_ordinaryLines' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.three_le_ncard_ordinaryLines

#check TopComb.isCollinear_iff_exists_finrank_eq_two
/--
info: 'TopComb.isCollinear_iff_exists_finrank_eq_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCollinear_iff_exists_finrank_eq_two
