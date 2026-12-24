module

import CompactTransformationGroups.ChapterVI.Approximation

/-! The statements of Theorem VI.4.1, Theorem VI.4.2, Corollary VI.4.3 and Exercise VI.15 in
`CompactTransformationGroups/ChapterVI/Approximation.lean`: each `#print axioms` is guarded to list
only axioms among Lean's three standard ones. -/

#check CompactTransformationGroups.theorem_VI_4_1
/-- info: 'CompactTransformationGroups.theorem_VI_4_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_VI_4_1

#check CompactTransformationGroups.theorem_VI_4_2
/-- info: 'CompactTransformationGroups.theorem_VI_4_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_VI_4_2

#check CompactTransformationGroups.corollary_VI_4_3
/-- info: 'CompactTransformationGroups.corollary_VI_4_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.corollary_VI_4_3

#check CompactTransformationGroups.exercise_VI_15
/-- info: 'CompactTransformationGroups.exercise_VI_15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.exercise_VI_15
