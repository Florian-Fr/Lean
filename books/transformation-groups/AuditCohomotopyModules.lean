module

import TomDieck.ChapterI.Section9InverseExample
import TomDieck.ChapterIII.Section3Modules
import TomDieck.ChapterIII.Section4Surjectivity

/-! The statements of `TomDieck/ChapterIII/Section3Modules.lean`,
`TomDieck/ChapterIII/Section4Surjectivity.lean` and `TomDieck/ChapterI/Section9InverseExample.lean`:
the module structure over the graded ring of stable equivariant cohomotopy, III §3, p. 194; the
surjectivity of the restriction in III.(4.9); the condition "numerable of finite type" in I.(9.7).
Each `#print axioms` is guarded to list only Lean's three standard axioms. -/

#check @TomDieck.display_III_3_cohomotopy_ring
/--
info: 'TomDieck.display_III_3_cohomotopy_ring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_III_3_cohomotopy_ring

#check @TomDieck.display_III_3_cohomotopy_module
/--
info: 'TomDieck.display_III_3_cohomotopy_module' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_III_3_cohomotopy_module

#check @TomDieck.display_III_3_cohomotopy_module_special
/--
info: 'TomDieck.display_III_3_cohomotopy_module_special' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_III_3_cohomotopy_module_special

#check @TomDieck.display_III_3_cohomotopy_module_homology
/--
info: 'TomDieck.display_III_3_cohomotopy_module_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_III_3_cohomotopy_module_homology

#check @TomDieck.display_III_3_cohomotopy_module_integral
/--
info: 'TomDieck.display_III_3_cohomotopy_module_integral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_III_3_cohomotopy_module_integral

#check @TomDieck.display_III_3_cohomotopy_module_line
/--
info: 'TomDieck.display_III_3_cohomotopy_module_line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_III_3_cohomotopy_module_line

#check @TomDieck.proposition_III_4_9_cyclic_pair_iff
/--
info: 'TomDieck.proposition_III_4_9_cyclic_pair_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_III_4_9_cyclic_pair_iff

#check @TomDieck.proposition_III_4_9_cyclic_pair_torsion
/--
info: 'TomDieck.proposition_III_4_9_cyclic_pair_torsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_III_4_9_cyclic_pair_torsion

#check @TomDieck.proposition_III_4_9_circle_pair_iff
/--
info: 'TomDieck.proposition_III_4_9_circle_pair_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_III_4_9_circle_pair_iff

#check @TomDieck.proposition_III_4_9_integral_example
/--
info: 'TomDieck.proposition_III_4_9_integral_example' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_III_4_9_integral_example

#check @TomDieck.proposition_I_9_7_example
/--
info: 'TomDieck.proposition_I_9_7_example' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_I_9_7_example
