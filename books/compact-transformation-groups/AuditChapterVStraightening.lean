module

import CompactTransformationGroups.ChapterV.Straightening

/-! The statements of Section V.4 up to the Tube Theorem (the group `Homeo_I^G(M_π)`, the
monomorphism of `[N(H) ∩ N(K)]/H`, Lemma V.4.1 and the group `S(π)`) in
`CompactTransformationGroups/ChapterV/Straightening.lean`: each `#print axioms` is guarded to list
only axioms among Lean's three standard ones. -/

#check CompactTransformationGroups.remark_V_4_topologicalGroup
/-- info: 'CompactTransformationGroups.remark_V_4_topologicalGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_V_4_topologicalGroup

#check CompactTransformationGroups.remark_V_4_monomorphism
/-- info: 'CompactTransformationGroups.remark_V_4_monomorphism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_V_4_monomorphism

#check CompactTransformationGroups.lemma_V_4_1
/-- info: 'CompactTransformationGroups.lemma_V_4_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.lemma_V_4_1

#check CompactTransformationGroups.remark_V_4_1_general
/-- info: 'CompactTransformationGroups.remark_V_4_1_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_V_4_1_general
