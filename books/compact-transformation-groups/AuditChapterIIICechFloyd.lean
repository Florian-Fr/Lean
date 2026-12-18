module

import CompactTransformationGroups.ChapterIII.CechFloyd

/-! The statements of Chapter III, Section 7, Theorems III.7.9 and III.7.10 (Floyd's inequality
and Euler characteristics in Čech cohomology) in
`CompactTransformationGroups/ChapterIII/CechFloyd.lean`: each `#print axioms` is guarded to list
only Lean's three standard axioms. -/

#check CompactTransformationGroups.theorem_III_7_9
/--
info: 'CompactTransformationGroups.theorem_III_7_9' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_III_7_9

#check CompactTransformationGroups.theorem_III_7_10
/--
info: 'CompactTransformationGroups.theorem_III_7_10' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_III_7_10
