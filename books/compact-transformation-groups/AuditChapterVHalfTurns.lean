module

import CompactTransformationGroups.ChapterV.HalfTurns

/-! The statement of Example V.7.4 in `CompactTransformationGroups/ChapterV/HalfTurns.lean`:
each `#print axioms` is guarded to list only Lean's three standard axioms. -/

#check CompactTransformationGroups.example_V_7_4
/-- info: 'CompactTransformationGroups.example_V_7_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.example_V_7_4
