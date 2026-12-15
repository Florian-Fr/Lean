module

import CompactTransformationGroups.ChapterIII.Section4

/-! The statements of Chapter III, Section 4 (Floyd's theorems) in
`CompactTransformationGroups/ChapterIII/Section4.lean`: each `#print axioms` is guarded to list only
Lean's three standard axioms. -/

#check CompactTransformationGroups.theorem_III_4_1
/--
info: 'CompactTransformationGroups.theorem_III_4_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_III_4_1

#check CompactTransformationGroups.theorem_III_4_3
/--
info: 'CompactTransformationGroups.theorem_III_4_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_III_4_3

#check CompactTransformationGroups.eulerChar_formula_of_finite
/--
info: 'CompactTransformationGroups.eulerChar_formula_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.eulerChar_formula_of_finite
