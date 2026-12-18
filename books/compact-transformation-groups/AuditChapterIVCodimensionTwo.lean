module

import CompactTransformationGroups.ChapterIV.CodimensionTwo

/-! The statement of Proposition IV.8.3 in
`CompactTransformationGroups/ChapterIV/CodimensionTwo.lean`: each `#print axioms` is guarded to list
only axioms among Lean's three standard ones. -/

#check CompactTransformationGroups.proposition_IV_8_3
/-- info: 'CompactTransformationGroups.proposition_IV_8_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.proposition_IV_8_3
