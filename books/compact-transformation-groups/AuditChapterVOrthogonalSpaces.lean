module

import CompactTransformationGroups.ChapterV.OrthogonalSpaces

/-! The statements of Proposition V.10.1 and Theorem V.11.3 in
`CompactTransformationGroups/ChapterV/OrthogonalSpaces.lean`: each `#print axioms`
is guarded to list only Lean's three standard axioms. -/

#check CompactTransformationGroups.proposition_V_10_1
/-- info: 'CompactTransformationGroups.proposition_V_10_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.proposition_V_10_1

#check CompactTransformationGroups.theorem_V_11_3
/-- info: 'CompactTransformationGroups.theorem_V_11_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_V_11_3
