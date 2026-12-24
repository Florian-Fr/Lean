module

import CompactTransformationGroups.ChapterV.SelfEquivalences

/-! The statements of Theorem V.7.1, Proposition V.7.2 and Corollary V.7.3 in
`CompactTransformationGroups/ChapterV/SelfEquivalences.lean`: each `#print axioms` is guarded
to list only axioms among Lean's three standard ones. -/

#check CompactTransformationGroups.theorem_V_7_1
/-- info: 'CompactTransformationGroups.theorem_V_7_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_V_7_1

#check CompactTransformationGroups.proposition_V_7_2
/-- info: 'CompactTransformationGroups.proposition_V_7_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.proposition_V_7_2

#check CompactTransformationGroups.corollary_V_7_3
/-- info: 'CompactTransformationGroups.corollary_V_7_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.corollary_V_7_3

#check CompactTransformationGroups.corollary_V_7_3_contractible
/-- info: 'CompactTransformationGroups.corollary_V_7_3_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.corollary_V_7_3_contractible
