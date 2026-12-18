module

import CompactTransformationGroups.ChapterIV.CodimensionOne

/-! The statements of the discussion opening Section IV.8 and of Theorem IV.8.1 in
`CompactTransformationGroups/ChapterIV/CodimensionOne.lean`: each `#print axioms` is guarded to list
only axioms among Lean's three standard ones. -/

#check CompactTransformationGroups.remark_IV_8_boundary
/-- info: 'CompactTransformationGroups.remark_IV_8_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_IV_8_boundary

#check CompactTransformationGroups.theorem_IV_8_1
/-- info: 'CompactTransformationGroups.theorem_IV_8_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_8_1
