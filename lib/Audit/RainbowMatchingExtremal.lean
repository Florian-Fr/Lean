module

import TopComb.Combinatorics.RainbowMatchingExtremal

/-! # Axiom audit: the extreme cases in the theorems of Drisko and of Erdős, Ginzburg and Ziv -/

#check TopComb.exists_cycle_of_not_exists_rainbowMatching
/--
info: 'TopComb.exists_cycle_of_not_exists_rainbowMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cycle_of_not_exists_rainbowMatching

#check TopComb.not_exists_rainbowMatching_of_cycle
/--
info: 'TopComb.not_exists_rainbowMatching_of_cycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_exists_rainbowMatching_of_cycle

#check TopComb.forall_sum_ne_zero_iff
/--
info: 'TopComb.forall_sum_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_sum_ne_zero_iff
