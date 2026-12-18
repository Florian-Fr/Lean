module

import CompactTransformationGroups.ChapterIII.OrbitSpace

/-! The statements of Chapter III, Section 6, for Theorem III.6.7 and the remark on p. 141 in
`CompactTransformationGroups/ChapterIII/OrbitSpace.lean`: each `#print axioms` is guarded to list
only Lean's three standard axioms. -/

#check CompactTransformationGroups.theorem_III_6_7
/--
info: 'CompactTransformationGroups.theorem_III_6_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_III_6_7

#check CompactTransformationGroups.theorem_III_6_7_natural
/--
info: 'CompactTransformationGroups.theorem_III_6_7_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_III_6_7_natural

#check CompactTransformationGroups.remark_III_6_7_cofinal
/--
info: 'CompactTransformationGroups.remark_III_6_7_cofinal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_III_6_7_cofinal
