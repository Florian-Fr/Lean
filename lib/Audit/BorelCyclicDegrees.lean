module

import TopComb.Cohomology.BorelCyclicDegrees
import TopComb.Cohomology.BorelCyclicLocalization

/-!
# Axiom audit for cyclic Borel cohomology in high degrees

The cyclic covering argument, the direct limit description of localization and the fixed point
restriction theorem of tom Dieck, *Transformation Groups*, III.(4.7)–(4.9).
-/

#check TopComb.BorelCyclicDegrees.exists_pbC
/--
info: 'TopComb.BorelCyclicDegrees.exists_pbC' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.exists_pbC

#check TopComb.BorelCyclicDegrees.exists_diff
/--
info: 'TopComb.BorelCyclicDegrees.exists_diff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.exists_diff

#check TopComb.BorelCyclicDegrees.injective_chase
/--
info: 'TopComb.BorelCyclicDegrees.injective_chase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.injective_chase

#check TopComb.BorelCyclicDegrees.surjective_chase
/--
info: 'TopComb.BorelCyclicDegrees.surjective_chase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.surjective_chase

#check TopComb.BorelCyclicDegrees.injective_cup_of_vanishing
/--
info: 'TopComb.BorelCyclicDegrees.injective_cup_of_vanishing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.injective_cup_of_vanishing

#check TopComb.BorelCyclicDegrees.surjective_cup_of_vanishing
/--
info: 'TopComb.BorelCyclicDegrees.surjective_cup_of_vanishing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.surjective_cup_of_vanishing

#check TopComb.BorelCyclicDegrees.injective_period
/--
info: 'TopComb.BorelCyclicDegrees.injective_period' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.injective_period

#check TopComb.BorelCyclicDegrees.surjective_period
/--
info: 'TopComb.BorelCyclicDegrees.surjective_period' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.surjective_period

#check TopComb.BorelCyclicDegrees.high_degree
/--
info: 'TopComb.BorelCyclicDegrees.high_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.high_degree

#check TopComb.BorelCyclicDegrees.surjective_stage_zero
/--
info: 'TopComb.BorelCyclicDegrees.surjective_stage_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.surjective_stage_zero

#check TopComb.BorelCyclicDegrees.injective_stage_zero
/--
info: 'TopComb.BorelCyclicDegrees.injective_stage_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.injective_stage_zero

#check TopComb.BorelCyclicDegrees.high_degree_localization
/--
info: 'TopComb.BorelCyclicDegrees.high_degree_localization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.high_degree_localization

#check TopComb.BorelCyclicDegrees.high_degree_powers
/--
info: 'TopComb.BorelCyclicDegrees.high_degree_powers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.high_degree_powers

#check TopComb.BorelCyclicDegrees.injective_action_trivial
/--
info: 'TopComb.BorelCyclicDegrees.injective_action_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.injective_action_trivial

#check TopComb.BorelCyclicDegrees.high_degree_fixed
/--
info: 'TopComb.BorelCyclicDegrees.high_degree_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCyclicDegrees.high_degree_fixed
