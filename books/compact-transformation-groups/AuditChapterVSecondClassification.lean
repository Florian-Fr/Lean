module

import CompactTransformationGroups.ChapterV.SecondClassification

/-! The statements of the Second Classification Theorem V.6.1, Corollary V.6.2 and Example V.6.3 in
`CompactTransformationGroups/ChapterV/SecondClassification.lean`: each `#print axioms` is guarded
to list only axioms among Lean's three standard ones. -/

#check CompactTransformationGroups.theorem_V_6_1
/-- info: 'CompactTransformationGroups.theorem_V_6_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_V_6_1

#check CompactTransformationGroups.corollary_V_6_2
/-- info: 'CompactTransformationGroups.corollary_V_6_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.corollary_V_6_2

#check CompactTransformationGroups.example_V_6_3_invariant
/-- info: 'CompactTransformationGroups.example_V_6_3_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.example_V_6_3_invariant

#check CompactTransformationGroups.example_V_6_3
/-- info: 'CompactTransformationGroups.example_V_6_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.example_V_6_3

#check CompactTransformationGroups.example_V_6_3_orthogonal
/-- info: 'CompactTransformationGroups.example_V_6_3_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.example_V_6_3_orthogonal
