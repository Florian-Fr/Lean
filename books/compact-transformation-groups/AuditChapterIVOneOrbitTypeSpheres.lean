module

import CompactTransformationGroups.ChapterIV.OneOrbitTypeSpheres

/-!
# Axiom audit of Section IV.6 and Theorem IV.7.3 of Bredon's transformation groups

Run with `lake env lean -DwarningAsError=true AuditChapterIVOneOrbitTypeSpheres.lean`.
-/

#check CompactTransformationGroups.theorem_IV_6_1
/-- info: 'CompactTransformationGroups.theorem_IV_6_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_6_1

#check CompactTransformationGroups.theorem_IV_6_2
/-- info: 'CompactTransformationGroups.theorem_IV_6_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_6_2

#check CompactTransformationGroups.corollary_IV_6_3
/-- info: 'CompactTransformationGroups.corollary_IV_6_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.corollary_IV_6_3

#check CompactTransformationGroups.theorem_IV_7_3
/-- info: 'CompactTransformationGroups.theorem_IV_7_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_7_3
