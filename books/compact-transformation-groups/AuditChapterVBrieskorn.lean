module

import CompactTransformationGroups.ChapterV.Brieskorn

/-! The statements of Lemma V.9.1, Theorem V.9.4 and Corollary V.9.5 in
`CompactTransformationGroups/ChapterV/Brieskorn.lean`: each `#print axioms`
is guarded to list only Lean's three standard axioms. -/

#check CompactTransformationGroups.lemma_V_9_1
/-- info: 'CompactTransformationGroups.lemma_V_9_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.lemma_V_9_1

#check CompactTransformationGroups.theorem_V_9_4
/-- info: 'CompactTransformationGroups.theorem_V_9_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_V_9_4

#check CompactTransformationGroups.corollary_V_9_5
/-- info: 'CompactTransformationGroups.corollary_V_9_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.corollary_V_9_5
