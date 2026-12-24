module

import CompactTransformationGroups.ChapterIAcyclic

/-! The statements of
`CompactTransformationGroups/ChapterIAcyclic.lean` (Theorem I.8.2):
each `#print axioms` is guarded to list only Lean's three standard axioms. -/

#check CompactTransformationGroups.theorem_I_8_2
/-- info: 'CompactTransformationGroups.theorem_I_8_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_I_8_2
