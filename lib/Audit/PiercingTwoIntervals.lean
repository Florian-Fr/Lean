module

import TopComb.Combinatorics.PiercingTwoIntervals

/-! # Axiom audit: families of 2-intervals with large piercing number -/

#check TopComb.exists_separated_twoIntervals
/--
info: 'TopComb.exists_separated_twoIntervals' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_separated_twoIntervals

#check TopComb.exists_twoIntervals
/--
info: 'TopComb.exists_twoIntervals' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_twoIntervals
