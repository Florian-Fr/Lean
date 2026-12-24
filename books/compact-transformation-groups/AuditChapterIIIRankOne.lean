module

import CompactTransformationGroups.ChapterIII.RankOne

/-! The statements of Chapter III, Section 8, Theorem III.8.5 (compact Lie groups acting freely on
spheres) and of the remark on p. 148 for compact Lie groups in
`CompactTransformationGroups/ChapterIII/RankOne.lean`: each `#print axioms` is guarded to list
only Lean's three standard axioms. -/

#check CompactTransformationGroups.theorem_III_8_5
/--
info: 'CompactTransformationGroups.theorem_III_8_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_III_8_5

#check CompactTransformationGroups.remark_III_8_even_lie
/--
info: 'CompactTransformationGroups.remark_III_8_even_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_III_8_even_lie

#check CompactTransformationGroups.theorem_III_8_5_translation
/-- info: 'CompactTransformationGroups.theorem_III_8_5_translation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_III_8_5_translation
