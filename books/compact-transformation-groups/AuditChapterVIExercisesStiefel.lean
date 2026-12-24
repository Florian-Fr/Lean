module

import CompactTransformationGroups.ChapterVI.ExercisesStiefel

/-! The statements of Exercise VI.10 in
`CompactTransformationGroups/ChapterVI/ExercisesStiefel.lean`: each `#print axioms` is guarded to
list only Lean's three standard axioms. -/

#check CompactTransformationGroups.exercise_VI_10
/-- info: 'CompactTransformationGroups.exercise_VI_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.exercise_VI_10

#check CompactTransformationGroups.exercise_VI_10_diffeomorph
/-- info: 'CompactTransformationGroups.exercise_VI_10_diffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.exercise_VI_10_diffeomorph
