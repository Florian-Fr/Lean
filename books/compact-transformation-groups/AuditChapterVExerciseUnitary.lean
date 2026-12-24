module

import CompactTransformationGroups.ChapterV.ExerciseUnitary

/-! The statements of Exercise V.6 in
`CompactTransformationGroups/ChapterV/ExerciseUnitary.lean`: each `#print axioms` is guarded to list
only Lean's three standard axioms. -/

#check CompactTransformationGroups.exercise_V_6_unitary
/-- info: 'CompactTransformationGroups.exercise_V_6_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.exercise_V_6_unitary

#check CompactTransformationGroups.exercise_V_6_symplectic
/-- info: 'CompactTransformationGroups.exercise_V_6_symplectic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.exercise_V_6_symplectic
