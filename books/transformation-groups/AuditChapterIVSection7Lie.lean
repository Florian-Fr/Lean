module

import TomDieck.ChapterIV.Section3Euler
import TomDieck.ChapterIV.Section4Lie
import TomDieck.ChapterIV.Section5Lie
import TomDieck.ChapterIV.Section7Components
import TomDieck.ChapterIV.Section7Lie

/-! Axiom checks for the results of tom Dieck, *Transformation Groups*, Sections IV.2-IV.5 and IV.7,
on the Burnside ring of a compact Lie group. Each `#print axioms` is guarded to list at most Lean's
three standard axioms. -/

#check @TomDieck.proposition_IV_3_5
/--
info: 'TomDieck.proposition_IV_3_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_3_5

#check @TomDieck.burnsideRing_IV_2
/--
info: 'TomDieck.burnsideRing_IV_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.burnsideRing_IV_2

#check @TomDieck.display_IV_2_1_lie
/--
info: 'TomDieck.display_IV_2_1_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_IV_2_1_lie

#check @TomDieck.proposition_IV_2_2_lie
/--
info: 'TomDieck.proposition_IV_2_2_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_2_2_lie

#check @TomDieck.orbit_eq_zero_IV_2
/--
info: 'TomDieck.orbit_eq_zero_IV_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.orbit_eq_zero_IV_2

#check @TomDieck.burnsideRing_IV_2_finite
/--
info: 'TomDieck.burnsideRing_IV_2_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.burnsideRing_IV_2_finite

#check @TomDieck.display_IV_4_1_lie
/--
info: 'TomDieck.display_IV_4_1_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_IV_4_1_lie

#check @TomDieck.theorem_IV_4_2_exists_lie
/--
info: 'TomDieck.theorem_IV_4_2_exists_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theorem_IV_4_2_exists_lie

#check @TomDieck.proposition_IV_4_5_i_lie
/--
info: 'TomDieck.proposition_IV_4_5_i_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_4_5_i_lie

#check @TomDieck.proposition_IV_4_6_lie
/--
info: 'TomDieck.proposition_IV_4_6_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_4_6_lie

#check @TomDieck.proposition_IV_4_14_lie
/--
info: 'TomDieck.proposition_IV_4_14_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_4_14_lie

#check @TomDieck.exercise_IV_4_15_2_i
/--
info: 'TomDieck.exercise_IV_4_15_2_i' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_IV_4_15_2_i

#check @TomDieck.exercise_IV_4_15_2_ii
/--
info: 'TomDieck.exercise_IV_4_15_2_ii' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_IV_4_15_2_ii

#check @TomDieck.exercise_IV_4_15_2_iii
/--
info: 'TomDieck.exercise_IV_4_15_2_iii' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_IV_4_15_2_iii

#check @TomDieck.congruenceCoeff_IV_5_lie
/--
info: 'TomDieck.congruenceCoeff_IV_5_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.congruenceCoeff_IV_5_lie

#check @TomDieck.display_IV_5_6
/--
info: 'TomDieck.display_IV_5_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_IV_5_6

#check @TomDieck.theorem_IV_5_7_lie
/--
info: 'TomDieck.theorem_IV_5_7_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theorem_IV_5_7_lie

#check @TomDieck.proposition_IV_5_8
/--
info: 'TomDieck.proposition_IV_5_8' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_5_8

#check @TomDieck.proposition_IV_7_2
/--
info: 'TomDieck.proposition_IV_7_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_7_2

#check @TomDieck.proposition_IV_7_3
/--
info: 'TomDieck.proposition_IV_7_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_7_3

#check @TomDieck.isIdempotentElem_IV_7
/--
info: 'TomDieck.isIdempotentElem_IV_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.isIdempotentElem_IV_7

#check @TomDieck.proposition_IV_7_1_lie
/--
info: 'TomDieck.proposition_IV_7_1_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_7_1_lie

#check @TomDieck.proposition_IV_7_7_lie
/--
info: 'TomDieck.proposition_IV_7_7_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_7_7_lie

#check @TomDieck.quotientMap_IV_7
/--
info: 'TomDieck.quotientMap_IV_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.quotientMap_IV_7

#check @TomDieck.proposition_IV_7_4
/--
info: 'TomDieck.proposition_IV_7_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_7_4

#check @TomDieck.theorem_IV_7_5
/--
info: 'TomDieck.theorem_IV_7_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theorem_IV_7_5
