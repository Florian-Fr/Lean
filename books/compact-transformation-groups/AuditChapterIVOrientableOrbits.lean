module

import CompactTransformationGroups.ChapterIV.OrientableOrbits

/-! # Axiom audit: Theorem IV.4.4, Corollary IV.4.5 and Exercise IV.10

Prints the statements of `ChapterIV/OrientableOrbits.lean` and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound`.
Run with `lake env lean -DwarningAsError=true AuditChapterIVOrientableOrbits.lean`. -/

#check CompactTransformationGroups.theorem_IV_4_4
/-- info: 'CompactTransformationGroups.theorem_IV_4_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_4_4

#check CompactTransformationGroups.corollary_IV_4_5
/-- info: 'CompactTransformationGroups.corollary_IV_4_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.corollary_IV_4_5

#check CompactTransformationGroups.exercise_IV_10
/-- info: 'CompactTransformationGroups.exercise_IV_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.exercise_IV_10

#check CompactTransformationGroups.theorem_IV_4_4_singular
/-- info: 'CompactTransformationGroups.theorem_IV_4_4_singular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_4_4_singular

#check CompactTransformationGroups.corollary_IV_4_5_singular
/-- info: 'CompactTransformationGroups.corollary_IV_4_5_singular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.corollary_IV_4_5_singular

#check CompactTransformationGroups.exercise_IV_10_singular
/-- info: 'CompactTransformationGroups.exercise_IV_10_singular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.exercise_IV_10_singular
