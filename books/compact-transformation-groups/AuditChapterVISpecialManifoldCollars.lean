module

import CompactTransformationGroups.ChapterVI.SpecialManifoldCollars

/-! The statements of Theorem VI.6.1 in
`CompactTransformationGroups/ChapterVI/SpecialManifoldCollars.lean`: each `#print axioms` is guarded
to list only axioms among Lean's three standard ones. -/

#check CompactTransformationGroups.theorem_VI_6_1
/-- info: 'CompactTransformationGroups.theorem_VI_6_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_VI_6_1

#check CompactTransformationGroups.theorem_VI_6_1_of_isOpen
/-- info: 'CompactTransformationGroups.theorem_VI_6_1_of_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_VI_6_1_of_isOpen
