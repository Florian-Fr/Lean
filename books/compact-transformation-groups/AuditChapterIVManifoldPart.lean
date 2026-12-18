module

import CompactTransformationGroups.ChapterIV.ManifoldPart

/-! The statements of Lemma IV.4.1, Lemma IV.4.2 and Theorem IV.4.3 in
`CompactTransformationGroups/ChapterIV/ManifoldPart.lean`: each `#print axioms` is guarded to list
only axioms among Lean's three standard ones. -/

#check CompactTransformationGroups.lemma_IV_4_1
/-- info: 'CompactTransformationGroups.lemma_IV_4_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.lemma_IV_4_1

#check CompactTransformationGroups.lemma_IV_4_2
/-- info: 'CompactTransformationGroups.lemma_IV_4_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.lemma_IV_4_2

#check CompactTransformationGroups.theorem_IV_4_3
/-- info: 'CompactTransformationGroups.theorem_IV_4_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_4_3
