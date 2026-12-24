module

import TomDieck.ChapterII.Section2SuspensionLie

/-! # Axiom audit: the equivariant suspension theorem for compact Lie groups

Prints the statements of `TomDieck/ChapterII/Section2SuspensionLie.lean` and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true AuditSection2SuspensionLie.lean`.
-/

#check @TomDieck.Condition_II_2_9_lie
/--
info: 'TomDieck.Condition_II_2_9_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.Condition_II_2_9_lie

#check @TomDieck.condition_II_2_9_lie_iff
/--
info: 'TomDieck.condition_II_2_9_lie_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.condition_II_2_9_lie_iff

#check @TomDieck.theorem_II_2_10_lie
/--
info: 'TomDieck.theorem_II_2_10_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theorem_II_2_10_lie

#check @TomDieck.theorem_II_2_10_lie_weylDim
/--
info: 'TomDieck.theorem_II_2_10_lie_weylDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theorem_II_2_10_lie_weylDim

#check @TomDieck.theorem_II_2_10_complex_lie
/--
info: 'TomDieck.theorem_II_2_10_complex_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theorem_II_2_10_complex_lie

#check @TomDieck.theorem_II_2_10_genr_lie
/--
info: 'TomDieck.theorem_II_2_10_genr_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theorem_II_2_10_genr_lie

#check @TomDieck.theorem_II_2_10_homotopySets_lie
/--
info: 'TomDieck.theorem_II_2_10_homotopySets_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theorem_II_2_10_homotopySets_lie

#check @TomDieck.theorem_II_2_10_spheres_lie
/--
info: 'TomDieck.theorem_II_2_10_spheres_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theorem_II_2_10_spheres_lie

#check @TomDieck.theorem_II_2_10_of_lie
/--
info: 'TomDieck.theorem_II_2_10_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theorem_II_2_10_of_lie

#check @TomDieck.IsLargeFor_II_2_11_3_lie
/--
info: 'TomDieck.IsLargeFor_II_2_11_3_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.IsLargeFor_II_2_11_3_lie

#check @TomDieck.IsLargeFor_II_2_11_3.lie
/--
info: 'TomDieck.IsLargeFor_II_2_11_3.lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.IsLargeFor_II_2_11_3.lie

#check @TomDieck.exercise_II_2_11_3_lie
/--
info: 'TomDieck.exercise_II_2_11_3_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_II_2_11_3_lie

#check @TomDieck.exercise_II_2_11_3_exists_lie
/--
info: 'TomDieck.exercise_II_2_11_3_exists_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_II_2_11_3_exists_lie

#check @TomDieck.exercise_II_2_11_3_orthogonalTwo
/--
info: 'TomDieck.exercise_II_2_11_3_orthogonalTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_II_2_11_3_orthogonalTwo

#check @TomDieck.exercise_II_2_11_9_lie
/--
info: 'TomDieck.exercise_II_2_11_9_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_II_2_11_9_lie

#check @TomDieck.exercise_II_2_11_8_bijective_lie
/--
info: 'TomDieck.exercise_II_2_11_8_bijective_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_II_2_11_8_bijective_lie

#check @TomDieck.exercise_II_2_11_8_surjective_lie
/--
info: 'TomDieck.exercise_II_2_11_8_surjective_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_II_2_11_8_surjective_lie
