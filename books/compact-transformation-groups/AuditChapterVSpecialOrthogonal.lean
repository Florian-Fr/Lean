module

import CompactTransformationGroups.ChapterV.SpecialOrthogonal

/-! The statements of Exercise V.2 (for `SO(3)`), Corollary V.9.3 for `n = 3` and Exercise V.7 in
`CompactTransformationGroups/ChapterV/SpecialOrthogonal.lean`: each `#print axioms` is guarded to
list only Lean's three standard axioms. -/

#check CompactTransformationGroups.exercise_V_2
/-- info: 'CompactTransformationGroups.exercise_V_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.exercise_V_2

#check CompactTransformationGroups.corollary_V_9_3_three
/-- info: 'CompactTransformationGroups.corollary_V_9_3_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.corollary_V_9_3_three

#check CompactTransformationGroups.exercise_V_7
/-- info: 'CompactTransformationGroups.exercise_V_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.exercise_V_7
