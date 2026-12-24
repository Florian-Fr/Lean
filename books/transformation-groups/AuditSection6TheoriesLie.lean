module

import TomDieck.ChapterII.Section6TheoriesLie

/-! Chapter II for compact Lie groups: stable equivariant theories, (6.8), and the isomorphism
for induced spaces, (6.9), p. 144–146; Exercise 9 of (8.13), p. 160. Each `#print axioms` is guarded
to list only Lean's three standard axioms. -/

#check @TomDieck.representationRing_II_6_8_lie
/--
info: 'TomDieck.representationRing_II_6_8_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.representationRing_II_6_8_lie

#check @TomDieck.representationRing_II_6_8_lie_class
/--
info: 'TomDieck.representationRing_II_6_8_lie_class' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.representationRing_II_6_8_lie_class

#check @TomDieck.definition_II_6_8_lie
/--
info: 'TomDieck.definition_II_6_8_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.definition_II_6_8_lie

#check @TomDieck.definition_II_6_8_cohomology_lie
/--
info: 'TomDieck.definition_II_6_8_cohomology_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.definition_II_6_8_cohomology_lie

#check @TomDieck.definition_II_6_8_unstable_lie
/--
info: 'TomDieck.definition_II_6_8_unstable_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.definition_II_6_8_unstable_lie

#check @TomDieck.definition_II_6_8_cohomology_unstable_lie
/--
info: 'TomDieck.definition_II_6_8_cohomology_unstable_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.definition_II_6_8_cohomology_unstable_lie

#check @TomDieck.comparison_II_6_8_lie
/--
info: 'TomDieck.comparison_II_6_8_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.comparison_II_6_8_lie

#check @TomDieck.comparison_II_6_8_cohomology_lie
/--
info: 'TomDieck.comparison_II_6_8_cohomology_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.comparison_II_6_8_cohomology_lie

#check @TomDieck.theory_II_6_8_lie
/--
info: 'TomDieck.theory_II_6_8_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theory_II_6_8_lie

#check @TomDieck.cohomotopy_II_6_8_lie
/--
info: 'TomDieck.cohomotopy_II_6_8_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.cohomotopy_II_6_8_lie

#check @TomDieck.theory_II_6_8_degrees_lie
/--
info: 'TomDieck.theory_II_6_8_degrees_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theory_II_6_8_degrees_lie

#check @TomDieck.theory_II_6_8_groups_lie
/--
info: 'TomDieck.theory_II_6_8_groups_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theory_II_6_8_groups_lie

#check @TomDieck.theory_II_6_8_groups_lie_map
/--
info: 'TomDieck.theory_II_6_8_groups_lie_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theory_II_6_8_groups_lie_map

#check @TomDieck.cohomotopy_II_6_8_degree_lie
/--
info: 'TomDieck.cohomotopy_II_6_8_degree_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.cohomotopy_II_6_8_degree_lie

#check @TomDieck.cohomotopy_II_6_8_groups_lie
/--
info: 'TomDieck.cohomotopy_II_6_8_groups_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.cohomotopy_II_6_8_groups_lie

#check @TomDieck.cohomotopy_II_6_8_groups_lie_map
/--
info: 'TomDieck.cohomotopy_II_6_8_groups_lie_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.cohomotopy_II_6_8_groups_lie_map

#check @TomDieck.theory_II_6_8_integral_lie
/--
info: 'TomDieck.theory_II_6_8_integral_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theory_II_6_8_integral_lie

#check @TomDieck.cohomotopy_II_6_8_integral_lie
/--
info: 'TomDieck.cohomotopy_II_6_8_integral_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.cohomotopy_II_6_8_integral_lie

#check @TomDieck.additive_II_6_lie
/--
info: 'TomDieck.additive_II_6_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.additive_II_6_lie

#check @TomDieck.stableHomology_II_7_lie
/--
info: 'TomDieck.stableHomology_II_7_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.stableHomology_II_7_lie

#check @TomDieck.stableHomology_II_7_lie_obj
/--
info: 'TomDieck.stableHomology_II_7_lie_obj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.stableHomology_II_7_lie_obj

#check @TomDieck.isAdditive_stableHomology_II_7_lie
/--
info: 'TomDieck.isAdditive_stableHomology_II_7_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.isAdditive_stableHomology_II_7_lie

#check @TomDieck.stableHomology_II_7_space_lie
/--
info: 'TomDieck.stableHomology_II_7_space_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.stableHomology_II_7_space_lie

#check @TomDieck.stableHomology_II_7_quotient_lie
/--
info: 'TomDieck.stableHomology_II_7_quotient_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.stableHomology_II_7_quotient_lie

#check @TomDieck.proposition_II_7_1_stable_lie
/--
info: 'TomDieck.proposition_II_7_1_stable_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_II_7_1_stable_lie

#check @TomDieck.restricted_II_6_lie
/--
info: 'TomDieck.restricted_II_6_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.restricted_II_6_lie

#check @TomDieck.display_II_6_9_unstable_lie
/--
info: 'TomDieck.display_II_6_9_unstable_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_6_9_unstable_lie

#check @TomDieck.display_II_6_9_lie
/--
info: 'TomDieck.display_II_6_9_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_6_9_lie

#check @TomDieck.description_II_6_9_lie
/--
info: 'TomDieck.description_II_6_9_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.description_II_6_9_lie

#check @TomDieck.description_II_6_9_unstable_lie
/--
info: 'TomDieck.description_II_6_9_unstable_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.description_II_6_9_unstable_lie

#check @TomDieck.naturality_II_6_9_lie
/--
info: 'TomDieck.naturality_II_6_9_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.naturality_II_6_9_lie

#check @TomDieck.display_II_6_9_graded_lie
/--
info: 'TomDieck.display_II_6_9_graded_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_6_9_graded_lie

#check @TomDieck.display_II_6_9_graded_zero_lie
/--
info: 'TomDieck.display_II_6_9_graded_zero_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_6_9_graded_zero_lie

#check @TomDieck.naturality_II_6_9_graded_lie
/--
info: 'TomDieck.naturality_II_6_9_graded_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.naturality_II_6_9_graded_lie

#check @TomDieck.comparison_II_6_9_lie
/--
info: 'TomDieck.comparison_II_6_9_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.comparison_II_6_9_lie

#check @TomDieck.exercise_II_8_13_9_lie
/--
info: 'TomDieck.exercise_II_8_13_9_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_II_8_13_9_lie

#check @TomDieck.exercise_II_8_13_9_homology_lie
/--
info: 'TomDieck.exercise_II_8_13_9_homology_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_II_8_13_9_homology_lie

#check @TomDieck.exercise_II_8_13_9_cohomology_lie
/--
info: 'TomDieck.exercise_II_8_13_9_cohomology_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_II_8_13_9_cohomology_lie

#check @TomDieck.suspension_II_8_13_9_lie
/--
info: 'TomDieck.suspension_II_8_13_9_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.suspension_II_8_13_9_lie

#check @TomDieck.exercise_II_8_13_9_burnside_homology_lie
/--
info: 'TomDieck.exercise_II_8_13_9_burnside_homology_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_II_8_13_9_burnside_homology_lie

#check @TomDieck.exercise_II_8_13_9_burnside_cohomology_lie
/--
info: 'TomDieck.exercise_II_8_13_9_burnside_cohomology_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_II_8_13_9_burnside_cohomology_lie
