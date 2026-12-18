module

import CompactTransformationGroups.ChapterIII.CechFreeActions

/-! The statements of Section III.8 in Čech cohomology (Theorems III.8.1 and III.8.2 and the
remark on p. 148) in `CompactTransformationGroups/ChapterIII/CechFreeActions.lean`: each
`#print axioms` is guarded to list only Lean's three standard axioms. -/

#check CompactTransformationGroups.theorem_III_8_1
/--
info: 'CompactTransformationGroups.theorem_III_8_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_III_8_1

#check CompactTransformationGroups.theorem_III_8_2
/--
info: 'CompactTransformationGroups.theorem_III_8_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_III_8_2

#check CompactTransformationGroups.remark_III_8_even_cech
/--
info: 'CompactTransformationGroups.remark_III_8_even_cech' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_III_8_even_cech
