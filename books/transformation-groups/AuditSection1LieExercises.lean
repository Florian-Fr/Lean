module

import TomDieck.ChapterIII.Section1LieExercises

/-!
# Axiom audit for exercises III.(1.19), 1 and 2 for topological and compact Lie groups

T. tom Dieck, *Transformation Groups*, p. 183. Every guarded axiom list is contained in
`[propext, Classical.choice, Quot.sound]`.
-/

#check @TomDieck.exercise_III_1_19_1_pair_topological
/--
info: 'TomDieck.exercise_III_1_19_1_pair_topological' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_1_19_1_pair_topological

#check @TomDieck.exercise_III_1_19_1_base_topological
/--
info: 'TomDieck.exercise_III_1_19_1_base_topological' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_1_19_1_base_topological

#check @TomDieck.exercise_III_1_19_1_topological
/--
info: 'TomDieck.exercise_III_1_19_1_topological' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_1_19_1_topological

#check @TomDieck.exercise_III_1_19_1_topological_nonzero
/--
info: 'TomDieck.exercise_III_1_19_1_topological_nonzero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_1_19_1_topological_nonzero

#check @TomDieck.exercise_III_1_19_2_lie
/--
info: 'TomDieck.exercise_III_1_19_2_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_1_19_2_lie

#check @TomDieck.exercise_III_1_19_2_lie_finite
/--
info: 'TomDieck.exercise_III_1_19_2_lie_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_1_19_2_lie_finite
