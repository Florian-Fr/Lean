module

import CompactTransformationGroups.ChapterV.WildPoints

/-! The statement in `CompactTransformationGroups/ChapterV/WildPoints.lean`, Theorem V.11.4 with at
most one wild point: `#print axioms` is guarded to list only Lean's three standard axioms. -/

#check CompactTransformationGroups.theorem_V_11_4_one_wild_point
/-- info: 'CompactTransformationGroups.theorem_V_11_4_one_wild_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_V_11_4_one_wild_point
