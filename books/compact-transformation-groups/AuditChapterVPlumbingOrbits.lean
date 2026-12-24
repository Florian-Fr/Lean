module

import CompactTransformationGroups.ChapterV.PlumbingOrbits

/-! The statement on the plumbing of Exercise V.5 in
`CompactTransformationGroups/ChapterV/PlumbingOrbits.lean`: the `#print axioms` is guarded to list
only Lean's three standard axioms. -/

#check CompactTransformationGroups.exercise_V_5_plumbing
/-- info: 'CompactTransformationGroups.exercise_V_5_plumbing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.exercise_V_5_plumbing
