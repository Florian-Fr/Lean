module

import CompactTransformationGroups.ChapterVI.BundleStructures

/-! The statements of Proposition VI.11.1 and Exercise VI.14 in
`CompactTransformationGroups/ChapterVI/BundleStructures.lean`: each `#print axioms` is guarded to
list only Lean's three standard axioms. -/

#check CompactTransformationGroups.proposition_VI_11_1
/-- info: 'CompactTransformationGroups.proposition_VI_11_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.proposition_VI_11_1

#check CompactTransformationGroups.proposition_VI_11_1_natural
/-- info: 'CompactTransformationGroups.proposition_VI_11_1_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.proposition_VI_11_1_natural

#check CompactTransformationGroups.exercise_VI_14
/-- info: 'CompactTransformationGroups.exercise_VI_14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.exercise_VI_14
