module

import TomDieck.ChapterIV.Section10Cohomology
import TomDieck.ChapterIV.Section10Degrees
import TomDieck.ChapterIV.Section10Rational

/-! The statements of IV (10.3), (10.16), (10.17) and (10.22), Exercise 4, for the prime ideals
`q(H, 0)` in `TomDieck/ChapterIV/Section10Rational.lean` and for cohomology theories in
`TomDieck/ChapterIV/Section10Cohomology.lean`, and of IV (10.21) in the degrees `-n` in
`TomDieck/ChapterIV/Section10Degrees.lean`: each `#print axioms` is guarded to list only Lean's
three standard axioms. -/

#check @TomDieck.primeIdeal_IV_10_zero
/--
info: 'TomDieck.primeIdeal_IV_10_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.primeIdeal_IV_10_zero

#check @TomDieck.proposition_IV_10_3_rational
/--
info: 'TomDieck.proposition_IV_10_3_rational'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_10_3_rational

#check @TomDieck.display_IV_10_16_rational
/--
info: 'TomDieck.display_IV_10_16_rational'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_IV_10_16_rational

#check @TomDieck.proposition_IV_10_17_i_rational
/--
info: 'TomDieck.proposition_IV_10_17_i_rational'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_10_17_i_rational

#check @TomDieck.proposition_IV_10_17_ii_rational
/--
info: 'TomDieck.proposition_IV_10_17_ii_rational'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_10_17_ii_rational

#check @TomDieck.exercise_IV_10_22_4_rational
/--
info: 'TomDieck.exercise_IV_10_22_4_rational'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_IV_10_22_4_rational

#check @TomDieck.proposition_IV_10_17_iii_rational
/--
info: 'TomDieck.proposition_IV_10_17_iii_rational'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_10_17_iii_rational

#check @TomDieck.value_IV_10_point_cohomology
/--
info: 'TomDieck.value_IV_10_point_cohomology'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.value_IV_10_point_cohomology

#check @TomDieck.proposition_IV_10_3_cohomology
/--
info: 'TomDieck.proposition_IV_10_3_cohomology'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_10_3_cohomology

#check @TomDieck.proposition_IV_10_3_cohomology_rational
/--
info: 'TomDieck.proposition_IV_10_3_cohomology_rational'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_10_3_cohomology_rational

#check @TomDieck.block_IV_10_cohomology
/--
info: 'TomDieck.block_IV_10_cohomology'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.block_IV_10_cohomology

#check @TomDieck.display_IV_10_16_cohomology
/--
info: 'TomDieck.display_IV_10_16_cohomology'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_IV_10_16_cohomology

#check @TomDieck.proposition_IV_10_17_i_cohomology
/--
info: 'TomDieck.proposition_IV_10_17_i_cohomology'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_10_17_i_cohomology

#check @TomDieck.proposition_IV_10_17_ii_cohomology
/--
info: 'TomDieck.proposition_IV_10_17_ii_cohomology'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_10_17_ii_cohomology

#check @TomDieck.exercise_IV_10_22_4_cohomology
/--
info: 'TomDieck.exercise_IV_10_22_4_cohomology'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_IV_10_22_4_cohomology

#check @TomDieck.proposition_IV_10_17_iii_cohomology
/--
info: 'TomDieck.proposition_IV_10_17_iii_cohomology'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_10_17_iii_cohomology

#check @TomDieck.proposition_IV_10_17_iii_cohomology_rational
/--
info: 'TomDieck.proposition_IV_10_17_iii_cohomology_rational'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_10_17_iii_cohomology_rational

#check @TomDieck.definition_IV_10_21_degrees
/--
info: 'TomDieck.definition_IV_10_21_degrees'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.definition_IV_10_21_degrees

#check @TomDieck.functor_IV_10_21_degrees
/--
info: 'TomDieck.functor_IV_10_21_degrees'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.functor_IV_10_21_degrees

#check @TomDieck.degree_zero_IV_10_21
/--
info: 'TomDieck.degree_zero_IV_10_21' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.degree_zero_IV_10_21

#check @TomDieck.corollary_IV_10_21_degrees
/--
info: 'TomDieck.corollary_IV_10_21_degrees'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.corollary_IV_10_21_degrees

#check @TomDieck.corollary_IV_10_21_degrees_space
/--
info: 'TomDieck.corollary_IV_10_21_degrees_space'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.corollary_IV_10_21_degrees_space

#check @TomDieck.corollary_IV_10_21_degrees_natural
/--
info: 'TomDieck.corollary_IV_10_21_degrees_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.corollary_IV_10_21_degrees_natural

#check @TomDieck.corollary_IV_10_21_linear_natural
/--
info: 'TomDieck.corollary_IV_10_21_linear_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.corollary_IV_10_21_linear_natural
