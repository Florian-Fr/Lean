module

import CompactTransformationGroups.ChapterVI.Involutions

/-! The statement of Lemma VI.8.1 in `CompactTransformationGroups/ChapterVI/Involutions.lean`: its
`#print axioms` is guarded to list only Lean's three standard axioms. -/

#check CompactTransformationGroups.lemma_VI_8_1
/--
info: 'CompactTransformationGroups.lemma_VI_8_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.lemma_VI_8_1
