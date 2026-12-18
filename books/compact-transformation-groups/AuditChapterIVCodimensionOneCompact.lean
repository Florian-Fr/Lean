module

import CompactTransformationGroups.ChapterIV.CodimensionOneCompact

/-! The statements of the remark after Theorem IV.8.1 and of Theorem IV.8.2 in
`CompactTransformationGroups/ChapterIV/CodimensionOneCompact.lean`: each `#print axioms` is guarded
to list only axioms among Lean's three standard ones. -/

#check CompactTransformationGroups.remark_IV_8_cylinder
/-- info: 'CompactTransformationGroups.remark_IV_8_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_IV_8_cylinder

#check CompactTransformationGroups.theorem_IV_8_2
/-- info: 'CompactTransformationGroups.theorem_IV_8_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_8_2
