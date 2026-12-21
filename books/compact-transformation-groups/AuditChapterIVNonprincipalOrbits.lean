module

import CompactTransformationGroups.ChapterIV.NonprincipalOrbits

/-! The statements of Lemma IV.7.1 and Theorem IV.7.2 (`p`-groups are conjugate into the
normalizer of a maximal torus; `B ∪ E` is connected) in
`CompactTransformationGroups/ChapterIV/NonprincipalOrbits.lean`: each `#print axioms` is
guarded to list only axioms among Lean's three standard ones. -/

#check CompactTransformationGroups.lemma_IV_7_1
/-- info: 'CompactTransformationGroups.lemma_IV_7_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.lemma_IV_7_1

#check CompactTransformationGroups.theorem_IV_7_2
/-- info: 'CompactTransformationGroups.theorem_IV_7_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_7_2
