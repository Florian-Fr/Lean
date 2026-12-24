module

import CompactTransformationGroups.ChapterVI.ExercisesStable

/-! The statements of Exercise VI.9 and of the first part of Exercise VI.13 in
`CompactTransformationGroups/ChapterVI/ExercisesStable.lean`: each `#print axioms` is guarded to
list only Lean's three standard axioms. -/

#check CompactTransformationGroups.exercise_VI_9
/-- info: 'CompactTransformationGroups.exercise_VI_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.exercise_VI_9

#check CompactTransformationGroups.exercise_VI_13_part1
/-- info: 'CompactTransformationGroups.exercise_VI_13_part1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.exercise_VI_13_part1
