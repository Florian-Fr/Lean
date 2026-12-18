module

import CompactTransformationGroups.ChapterIV.ToralOrbitTypes

/-! The statements of Theorem IV.1.3, Lemma IV.1.4 and Corollary IV.1.5 (over the integers and
mod `p`) in `CompactTransformationGroups/ChapterIV/ToralOrbitTypes.lean`: each `#print axioms` is
guarded to list only axioms among Lean's three standard ones. -/

#check CompactTransformationGroups.remark_IV_1_4_hausdorff
/-- info: 'CompactTransformationGroups.remark_IV_1_4_hausdorff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_IV_1_4_hausdorff

#check CompactTransformationGroups.theorem_IV_1_3
/-- info: 'CompactTransformationGroups.theorem_IV_1_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_1_3

#check CompactTransformationGroups.lemma_IV_1_4
/-- info: 'CompactTransformationGroups.lemma_IV_1_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.lemma_IV_1_4

#check CompactTransformationGroups.remark_IV_1_4_fixedPoints
/-- info: 'CompactTransformationGroups.remark_IV_1_4_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_IV_1_4_fixedPoints

#check CompactTransformationGroups.corollary_IV_1_5_mod
/-- info: 'CompactTransformationGroups.corollary_IV_1_5_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.corollary_IV_1_5_mod

#check CompactTransformationGroups.corollary_IV_1_5
/-- info: 'CompactTransformationGroups.corollary_IV_1_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.corollary_IV_1_5
