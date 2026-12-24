module

import CompactTransformationGroups.ChapterIV.SurfaceOrbitSpaces

/-! # Axiom audit: orbit spaces in low codimension

Prints the statements of `ChapterIV/SurfaceOrbitSpaces.lean` and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
Run with `lake env lean -DwarningAsError=true AuditChapterIVSurfaceOrbitSpaces.lean`. -/

#check CompactTransformationGroups.theorem_IV_4_6
/-- info: 'CompactTransformationGroups.theorem_IV_4_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_4_6

#check CompactTransformationGroups.corollary_IV_4_7
/-- info: 'CompactTransformationGroups.corollary_IV_4_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.corollary_IV_4_7

#check CompactTransformationGroups.theorem_IV_8_5
/-- info: 'CompactTransformationGroups.theorem_IV_8_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_8_5

#check CompactTransformationGroups.theorem_IV_8_6
/-- info: 'CompactTransformationGroups.theorem_IV_8_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_8_6

#check CompactTransformationGroups.theorem_IV_4_6_singular
/-- info: 'CompactTransformationGroups.theorem_IV_4_6_singular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_4_6_singular

#check CompactTransformationGroups.theorem_IV_8_5_singular
/-- info: 'CompactTransformationGroups.theorem_IV_8_5_singular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_8_5_singular

#check CompactTransformationGroups.theorem_IV_8_6_singular
/-- info: 'CompactTransformationGroups.theorem_IV_8_6_singular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_8_6_singular

#check CompactTransformationGroups.theorem_IV_8_7_i
/-- info: 'CompactTransformationGroups.theorem_IV_8_7_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_8_7_i

#check CompactTransformationGroups.theorem_IV_8_7_ii
/-- info: 'CompactTransformationGroups.theorem_IV_8_7_ii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_8_7_ii

#check CompactTransformationGroups.theorem_IV_8_7_remark
/-- info: 'CompactTransformationGroups.theorem_IV_8_7_remark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_8_7_remark

#check CompactTransformationGroups.theorem_IV_8_7_remark_fixedPoints
/-- info: 'CompactTransformationGroups.theorem_IV_8_7_remark_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_8_7_remark_fixedPoints
