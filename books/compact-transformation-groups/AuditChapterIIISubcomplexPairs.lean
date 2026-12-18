module

import CompactTransformationGroups.ChapterIII.SubcomplexPairs

/-! The statement after Lemma III.6.4 (Chapter III, Section 6, p. 139) in
`CompactTransformationGroups/ChapterIII/SubcomplexPairs.lean`: its `#print axioms` is guarded to
list only Lean's three standard axioms. -/

#check CompactTransformationGroups.remark_III_6_4
/--
info: 'CompactTransformationGroups.remark_III_6_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_III_6_4
