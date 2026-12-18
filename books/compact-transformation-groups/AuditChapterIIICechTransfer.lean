module

import CompactTransformationGroups.ChapterIII.CechTransfer

/-! The statements of Chapter III, Section 7 on the transfer in Čech cohomology ((7.1) and
Theorem III.7.2 in cohomology) in `CompactTransformationGroups/ChapterIII/CechTransfer.lean`: each
`#print axioms` is guarded to list only Lean's three standard axioms. -/

#check CompactTransformationGroups.equation_III_7_1
/--
info: 'CompactTransformationGroups.equation_III_7_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.equation_III_7_1

#check CompactTransformationGroups.theorem_III_7_2
/--
info: 'CompactTransformationGroups.theorem_III_7_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_III_7_2
