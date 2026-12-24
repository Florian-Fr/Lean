module

import CompactTransformationGroups.ChapterIV.SingularForms

/-! The singular forms of Corollary IV.1.5 and Theorems IV.2.6 and IV.7.2 in
`CompactTransformationGroups/ChapterIV/SingularForms.lean`: each `#print axioms` is guarded to
list only axioms among Lean's three standard ones. -/

#check CompactTransformationGroups.corollary_IV_1_5_singular
/-- info: 'CompactTransformationGroups.corollary_IV_1_5_singular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.corollary_IV_1_5_singular

#check CompactTransformationGroups.corollary_IV_1_5_mod_singular
/-- info: 'CompactTransformationGroups.corollary_IV_1_5_mod_singular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.corollary_IV_1_5_mod_singular

#check CompactTransformationGroups.theorem_IV_2_6_singular
/-- info: 'CompactTransformationGroups.theorem_IV_2_6_singular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_2_6_singular

#check CompactTransformationGroups.theorem_IV_7_2_singular
/-- info: 'CompactTransformationGroups.theorem_IV_7_2_singular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_7_2_singular
