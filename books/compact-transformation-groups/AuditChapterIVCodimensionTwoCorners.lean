module

import CompactTransformationGroups.ChapterIV.CodimensionTwoCorners

/-! The statements of the sentence after Proposition IV.8.3 and of Lemma IV.8.4 in
`CompactTransformationGroups/ChapterIV/CodimensionTwoCorners.lean`: each `#print axioms` is guarded to list
only axioms among Lean's three standard ones. -/

#check CompactTransformationGroups.remark_IV_8_corners
/-- info: 'CompactTransformationGroups.remark_IV_8_corners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_IV_8_corners

#check CompactTransformationGroups.lemma_IV_8_4
/-- info: 'CompactTransformationGroups.lemma_IV_8_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.lemma_IV_8_4
