module

import CompactTransformationGroups.ChapterV.ExercisesSigma

/-! The statement of Exercise V.4 (second part) in
`CompactTransformationGroups/ChapterV/ExercisesSigma.lean`: each `#print axioms`
is guarded to list only Lean's three standard axioms. -/

#check CompactTransformationGroups.exercise_V_4_sigma
/-- info: 'CompactTransformationGroups.exercise_V_4_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.exercise_V_4_sigma
