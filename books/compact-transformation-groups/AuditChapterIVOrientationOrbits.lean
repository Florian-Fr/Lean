module

import CompactTransformationGroups.ChapterIV.OrientationOrbits

/-! The statements of Proposition IV.3.9 and the remark after it (top classes of `G(M^K)` mod `2`)
and of Proposition IV.3.11 (orientability of principal and special exceptional orbits) in
`CompactTransformationGroups/ChapterIV/OrientationOrbits.lean`: each `#print axioms` is guarded
to list only axioms among Lean's three standard ones. -/

#check CompactTransformationGroups.proposition_IV_3_9
/-- info: 'CompactTransformationGroups.proposition_IV_3_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.proposition_IV_3_9

#check CompactTransformationGroups.remark_IV_3_9
/-- info: 'CompactTransformationGroups.remark_IV_3_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_IV_3_9

#check CompactTransformationGroups.proposition_IV_3_11
/-- info: 'CompactTransformationGroups.proposition_IV_3_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.proposition_IV_3_11
