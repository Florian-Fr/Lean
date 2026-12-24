module

import TomDieck.ChapterII.Section5PointedDegrees
import TomDieck.ChapterII.Section6IntegerGrading
import TomDieck.ChapterII.Section10PicardRing

/-! Chapter II: the K-theory degree of pointed maps, (5.2) and (5.3); theories graded over `ℤ`,
p. 145; the Picard group of the Burnside ring, p. 175. Each `#print axioms` is guarded to list only
Lean's three standard axioms. -/

#check @TomDieck.degree_II_5_K
/--
info: 'TomDieck.degree_II_5_K' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.degree_II_5_K

#check @TomDieck.degree_II_5_K_radial
/--
info: 'TomDieck.degree_II_5_K_radial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.degree_II_5_K_radial

#check @TomDieck.degree_II_5_K_suspension
/--
info: 'TomDieck.degree_II_5_K_suspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.degree_II_5_K_suspension

#check @TomDieck.degree_II_5_K_id
/--
info: 'TomDieck.degree_II_5_K_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.degree_II_5_K_id

#check @TomDieck.degree_II_5_K_comp
/--
info: 'TomDieck.degree_II_5_K_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.degree_II_5_K_comp

#check @TomDieck.degree_II_5_K_homotopic
/--
info: 'TomDieck.degree_II_5_K_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.degree_II_5_K_homotopic

#check @TomDieck.degree_II_5_K_smash
/--
info: 'TomDieck.degree_II_5_K_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.degree_II_5_K_smash

#check @TomDieck.degree_II_5_K_res
/--
info: 'TomDieck.degree_II_5_K_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.degree_II_5_K_res

#check @TomDieck.degree_II_5_K_euler
/--
info: 'TomDieck.degree_II_5_K_euler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.degree_II_5_K_euler

#check @TomDieck.display_II_5_2
/--
info: 'TomDieck.display_II_5_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_5_2

#check @TomDieck.proposition_II_5_6_ring
/--
info: 'TomDieck.proposition_II_5_6_ring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_II_5_6_ring

#check @TomDieck.display_II_5_3_restriction
/--
info: 'TomDieck.display_II_5_3_restriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_5_3_restriction

#check @TomDieck.display_II_5_3_pointed
/--
info: 'TomDieck.display_II_5_3_pointed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_5_3_pointed

#check @TomDieck.display_II_5_7_pointed
/--
info: 'TomDieck.display_II_5_7_pointed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_5_7_pointed

#check @TomDieck.proposition_II_5_6_lambda
/--
info: 'TomDieck.proposition_II_5_6_lambda' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_II_5_6_lambda

#check @TomDieck.display_II_6_augmentation
/--
info: 'TomDieck.display_II_6_augmentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_6_augmentation

#check @TomDieck.definition_II_6_ThomSystem_homology
/--
info: 'TomDieck.definition_II_6_ThomSystem_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.definition_II_6_ThomSystem_homology

#check @TomDieck.definition_II_6_ThomSystem
/--
info: 'TomDieck.definition_II_6_ThomSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.definition_II_6_ThomSystem

#check @TomDieck.theory_II_6_8_integerGrading
/--
info: 'TomDieck.theory_II_6_8_integerGrading' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theory_II_6_8_integerGrading

#check @TomDieck.theory_II_6_8_cohomology_integerGrading
/--
info: 'TomDieck.theory_II_6_8_cohomology_integerGrading' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theory_II_6_8_cohomology_integerGrading

#check @TomDieck.theory_II_6_8_singleGradingInt
/--
info: 'TomDieck.theory_II_6_8_singleGradingInt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theory_II_6_8_singleGradingInt

#check @TomDieck.theory_II_6_8_cohomology_singleGradingInt
/--
info: 'TomDieck.theory_II_6_8_cohomology_singleGradingInt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theory_II_6_8_cohomology_singleGradingInt

#check @TomDieck.example_II_6_8_integerGrading_K
/--
info: 'TomDieck.example_II_6_8_integerGrading_K' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.example_II_6_8_integerGrading_K

#check @TomDieck.example_II_6_8_integerGrading_degrees
/--
info: 'TomDieck.example_II_6_8_integerGrading_degrees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.example_II_6_8_integerGrading_degrees

#check @TomDieck.example_II_6_8_integerGrading_cohomotopy
/--
info: 'TomDieck.example_II_6_8_integerGrading_cohomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.example_II_6_8_integerGrading_cohomotopy

#check @TomDieck.module_II_10_24
/--
info: 'TomDieck.module_II_10_24' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.module_II_10_24

#check @TomDieck.module_II_10_24_mem
/--
info: 'TomDieck.module_II_10_24_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.module_II_10_24_mem

#check @TomDieck.module_II_10_24_invertible
/--
info: 'TomDieck.module_II_10_24_invertible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.module_II_10_24_invertible

#check @TomDieck.picard_II_10_24
/--
info: 'TomDieck.picard_II_10_24' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.picard_II_10_24

#check @TomDieck.picard_II_10_24_class
/--
info: 'TomDieck.picard_II_10_24_class' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.picard_II_10_24_class

#check @TomDieck.picard_II_10_24_modules
/--
info: 'TomDieck.picard_II_10_24_modules' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.picard_II_10_24_modules

#check @TomDieck.theorem_II_10_27_picard
/--
info: 'TomDieck.theorem_II_10_27_picard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theorem_II_10_27_picard

#check @TomDieck.theorem_II_10_27_picard_eq
/--
info: 'TomDieck.theorem_II_10_27_picard_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theorem_II_10_27_picard_eq
