module

import TopComb.Combinatorics.ErdosKoRado

/-! # Axiom audit: intersection theorems for antichains of finite sets -/

#check TopComb.card_le_choose_of_intersecting_antichain
/--
info: 'TopComb.card_le_choose_of_intersecting_antichain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_choose_of_intersecting_antichain

#check TopComb.card_lt_choose_of_intersecting_antichain
/--
info: 'TopComb.card_lt_choose_of_intersecting_antichain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_lt_choose_of_intersecting_antichain

#check TopComb.tIntersecting_alternative_of_sized
/--
info: 'TopComb.tIntersecting_alternative_of_sized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tIntersecting_alternative_of_sized

#check TopComb.tIntersecting_alternative_of_antichain
/--
info: 'TopComb.tIntersecting_alternative_of_antichain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tIntersecting_alternative_of_antichain

#check TopComb.card_le_choose_of_tIntersecting_sized
/--
info: 'TopComb.card_le_choose_of_tIntersecting_sized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_choose_of_tIntersecting_sized

#check TopComb.card_le_choose_of_tIntersecting_antichain
/--
info: 'TopComb.card_le_choose_of_tIntersecting_antichain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_choose_of_tIntersecting_antichain
