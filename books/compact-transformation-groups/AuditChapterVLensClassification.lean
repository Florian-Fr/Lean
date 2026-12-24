module

import CompactTransformationGroups.ChapterV.LensClassification

/-! The statements of Theorem V.6.4, Example V.6.3 (second half) and Theorem V.9.2 in
`CompactTransformationGroups/ChapterV/LensClassification.lean`: each `#print axioms` is guarded to
list only Lean's three standard axioms. -/

#check CompactTransformationGroups.theorem_V_6_4
/-- info: 'CompactTransformationGroups.theorem_V_6_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_V_6_4

#check CompactTransformationGroups.example_V_6_3_sigma
/-- info: 'CompactTransformationGroups.example_V_6_3_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.example_V_6_3_sigma

#check CompactTransformationGroups.theorem_V_9_2
/-- info: 'CompactTransformationGroups.theorem_V_9_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_V_9_2
