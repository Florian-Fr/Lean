module

import TopComb.Combinatorics.DeBruijnErdos

/-! # Axiom audit: the theorem of de Bruijn and Erdős on pairs in blocks -/

#check TopComb.nearPencil_or_projectivePlane
/--
info: 'TopComb.nearPencil_or_projectivePlane' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nearPencil_or_projectivePlane

#check TopComb.card_le_card_of_existsUnique_pair
/--
info: 'TopComb.card_le_card_of_existsUnique_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_card_of_existsUnique_pair

#check TopComb.ne_univ_of_one_lt_card
/--
info: 'TopComb.ne_univ_of_one_lt_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ne_univ_of_one_lt_card

#check TopComb.nearPencil_or_projectivePlane_of_card_eq
/--
info: 'TopComb.nearPencil_or_projectivePlane_of_card_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nearPencil_or_projectivePlane_of_card_eq
