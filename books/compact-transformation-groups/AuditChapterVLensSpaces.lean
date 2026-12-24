module

import CompactTransformationGroups.ChapterV.LensSpaces

/-! The statements of Corollary V.9.3 (last assertion), Exercise V.4 (first part) and the facts on
lens spaces used for Theorems V.6.4 and V.9.2 in
`CompactTransformationGroups/ChapterV/LensSpaces.lean`: each `#print axioms` is guarded to list
only Lean's three standard axioms. -/

#check CompactTransformationGroups.corollary_V_9_3_lensSpace
/-- info: 'CompactTransformationGroups.corollary_V_9_3_lensSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.corollary_V_9_3_lensSpace

#check CompactTransformationGroups.exercise_V_4_brieskorn
/-- info: 'CompactTransformationGroups.exercise_V_4_brieskorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.exercise_V_4_brieskorn

#check CompactTransformationGroups.sigmaSpace_three_lensSpace
/-- info: 'CompactTransformationGroups.sigmaSpace_three_lensSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.sigmaSpace_three_lensSpace

#check CompactTransformationGroups.brieskorn_spaceOver_disk
/-- info: 'CompactTransformationGroups.brieskorn_spaceOver_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.brieskorn_spaceOver_disk
