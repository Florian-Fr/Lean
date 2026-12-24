module

import CompactTransformationGroups.ChapterV.PlumbingOne

/-! The statements of Theorem V.8.1 for `k = 1` and of the classification half of Example V.5.2 in
`CompactTransformationGroups/ChapterV/PlumbingOne.lean`: each `#print axioms` is guarded to list
only Lean's three standard axioms. -/

#check CompactTransformationGroups.theorem_V_8_1_one
/-- info: 'CompactTransformationGroups.theorem_V_8_1_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_V_8_1_one

#check CompactTransformationGroups.example_V_5_2_classification
/-- info: 'CompactTransformationGroups.example_V_5_2_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.example_V_5_2_classification
