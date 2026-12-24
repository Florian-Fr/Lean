module

import TomDieck.ChapterII.Section9StableCohomology
import TomDieck.ChapterIII.Section3Cohomology
import TomDieck.ChapterIII.Section4CirclePairRestriction
import TomDieck.ChapterIII.Section4SemidirectPairs

/-! The statements of `TomDieck/ChapterII/Section9StableCohomology.lean`,
`TomDieck/ChapterIII/Section3Cohomology.lean`,
`TomDieck/ChapterIII/Section4CirclePairRestriction.lean` and
`TomDieck/ChapterIII/Section4SemidirectPairs.lean`: stable equivariant cohomotopy and its gradings,
II.(6.8); Mackey structures for pairs, II.(9.16), Exercise 5; localization in cohomology,
III.(3.12); III.(4.1) and (4.9) for circle pairs; III.(4.45), Exercise 3, for pairs. Each
`#print axioms` is guarded to list only Lean's three standard axioms. -/

#check @TomDieck.theory_II_6_8_cohomology
/--
info: 'TomDieck.theory_II_6_8_cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theory_II_6_8_cohomology

#check @TomDieck.cohomotopy_II_6_8_degree
/--
info: 'TomDieck.cohomotopy_II_6_8_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.cohomotopy_II_6_8_degree

#check @TomDieck.theory_II_6_8_cohomology_groups
/--
info: 'TomDieck.theory_II_6_8_cohomology_groups' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theory_II_6_8_cohomology_groups

#check @TomDieck.theory_II_6_8_cohomology_integral
/--
info: 'TomDieck.theory_II_6_8_cohomology_integral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theory_II_6_8_cohomology_integral

#check @TomDieck.display_II_6_gradings
/--
info: 'TomDieck.display_II_6_gradings' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_6_gradings

#check @TomDieck.theory_II_6_8_gradingRO
/--
info: 'TomDieck.theory_II_6_8_gradingRO' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theory_II_6_8_gradingRO

#check @TomDieck.theory_II_6_8_gradingInt
/--
info: 'TomDieck.theory_II_6_8_gradingInt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theory_II_6_8_gradingInt

#check @TomDieck.theory_II_6_8_cohomology_gradingRO
/--
info: 'TomDieck.theory_II_6_8_cohomology_gradingRO' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theory_II_6_8_cohomology_gradingRO

#check @TomDieck.theory_II_6_8_cohomology_gradingInt
/--
info: 'TomDieck.theory_II_6_8_cohomology_gradingInt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theory_II_6_8_cohomology_gradingInt

#check @TomDieck.theory_II_6_8_gradings_condition
/--
info: 'TomDieck.theory_II_6_8_gradings_condition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theory_II_6_8_gradings_condition

#check @TomDieck.theory_II_6_8_cohomology_gradings_condition
/--
info: 'TomDieck.theory_II_6_8_cohomology_gradings_condition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theory_II_6_8_cohomology_gradings_condition

#check @TomDieck.display_II_9_pairTransfer
/--
info: 'TomDieck.display_II_9_pairTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_9_pairTransfer

#check @TomDieck.display_II_9_mackeyFunctor_pair
/--
info: 'TomDieck.display_II_9_mackeyFunctor_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_9_mackeyFunctor_pair

#check @TomDieck.display_II_9_mackeyFunctor_pair_maps
/--
info: 'TomDieck.display_II_9_mackeyFunctor_pair_maps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_9_mackeyFunctor_pair_maps

#check @TomDieck.display_II_9_pairTransfer_natural
/--
info: 'TomDieck.display_II_9_pairTransfer_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_9_pairTransfer_natural

#check @TomDieck.exercise_II_9_16_5_homology_pair
/--
info: 'TomDieck.exercise_II_9_16_5_homology_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_II_9_16_5_homology_pair

#check @TomDieck.display_II_9_additive
/--
info: 'TomDieck.display_II_9_additive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_9_additive

#check @TomDieck.display_II_9_additive_stableHomotopy
/--
info: 'TomDieck.display_II_9_additive_stableHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_9_additive_stableHomotopy

#check @TomDieck.display_II_9_pairTransfer_cohomology
/--
info: 'TomDieck.display_II_9_pairTransfer_cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_9_pairTransfer_cohomology

#check @TomDieck.display_II_9_mackeyFunctor_pairCohomology
/--
info: 'TomDieck.display_II_9_mackeyFunctor_pairCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_9_mackeyFunctor_pairCohomology

#check @TomDieck.display_II_9_mackeyFunctor_pairCohomology_maps
/--
info: 'TomDieck.display_II_9_mackeyFunctor_pairCohomology_maps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_9_mackeyFunctor_pairCohomology_maps

#check @TomDieck.display_II_9_pairTransfer_cohomology_natural
/--
info: 'TomDieck.display_II_9_pairTransfer_cohomology_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_9_pairTransfer_cohomology_natural

#check @TomDieck.exercise_II_9_16_5_cohomology_pair
/--
info: 'TomDieck.exercise_II_9_16_5_cohomology_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_II_9_16_5_cohomology_pair

#check @TomDieck.display_II_9_additive_cohomology
/--
info: 'TomDieck.display_II_9_additive_cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_9_additive_cohomology

#check @TomDieck.display_III_3_cohomotopy_action
/--
info: 'TomDieck.display_III_3_cohomotopy_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_III_3_cohomotopy_action

#check @TomDieck.display_III_3_euler_action
/--
info: 'TomDieck.display_III_3_euler_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_III_3_euler_action

#check @TomDieck.display_III_3_cohomotopy_action_localized
/--
info: 'TomDieck.display_III_3_cohomotopy_action_localized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_III_3_cohomotopy_action_localized

#check @TomDieck.display_III_3_localized_module
/--
info: 'TomDieck.display_III_3_localized_module' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_III_3_localized_module

#check @TomDieck.display_III_3_euler_linear
/--
info: 'TomDieck.display_III_3_euler_linear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_III_3_euler_linear

#check @TomDieck.display_III_3_gysin
/--
info: 'TomDieck.display_III_3_gysin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_III_3_gysin

#check @TomDieck.limit_III_3_12_gysin
/--
info: 'TomDieck.limit_III_3_12_gysin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.limit_III_3_12_gysin

#check @TomDieck.remark_III_3_12_cohomology
/--
info: 'TomDieck.remark_III_3_12_cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.remark_III_3_12_cohomology

#check @TomDieck.display_III_4_1_family_cyclic
/--
info: 'TomDieck.display_III_4_1_family_cyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_III_4_1_family_cyclic

#check @TomDieck.display_III_4_1_family_circle
/--
info: 'TomDieck.display_III_4_1_family_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_III_4_1_family_circle

#check @TomDieck.display_III_4_family_top
/--
info: 'TomDieck.display_III_4_family_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_III_4_family_top

#check @TomDieck.display_III_4_singular_set
/--
info: 'TomDieck.display_III_4_singular_set' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_III_4_singular_set

#check @TomDieck.proposition_III_4_9_circle_pair_prime
/--
info: 'TomDieck.proposition_III_4_9_circle_pair_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_III_4_9_circle_pair_prime

#check @TomDieck.proposition_III_4_9_circle_pair_rational
/--
info: 'TomDieck.proposition_III_4_9_circle_pair_rational' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_III_4_9_circle_pair_rational

#check @TomDieck.proposition_III_4_9_circle_pair_injective
/--
info: 'TomDieck.proposition_III_4_9_circle_pair_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_III_4_9_circle_pair_injective

#check @TomDieck.proposition_III_4_9_circle_pair_torsionFree
/--
info: 'TomDieck.proposition_III_4_9_circle_pair_torsionFree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_III_4_9_circle_pair_torsionFree

#check @TomDieck.proposition_III_4_9_circle_pair_vanishing
/--
info: 'TomDieck.proposition_III_4_9_circle_pair_vanishing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_III_4_9_circle_pair_vanishing

#check @TomDieck.exercise_III_4_45_3_pair_products
/--
info: 'TomDieck.exercise_III_4_45_3_pair_products' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_4_45_3_pair_products

#check @TomDieck.exercise_III_4_45_3_pair_graded
/--
info: 'TomDieck.exercise_III_4_45_3_pair_graded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_4_45_3_pair_graded

#check @TomDieck.exercise_III_4_45_3_pair
/--
info: 'TomDieck.exercise_III_4_45_3_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_4_45_3_pair
