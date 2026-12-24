module

import CompactTransformationGroups.ChapterV.SigmaSelfEquivalences

/-! The statements of Example V.7.5 in
`CompactTransformationGroups/ChapterV/SigmaSelfEquivalences.lean`: each `#print axioms` is guarded
to list only Lean's three standard axioms. -/

#check CompactTransformationGroups.example_V_7_5_overDisk
/-- info: 'CompactTransformationGroups.example_V_7_5_overDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.example_V_7_5_overDisk

#check CompactTransformationGroups.example_V_7_5_reflection
/-- info: 'CompactTransformationGroups.example_V_7_5_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.example_V_7_5_reflection

#check CompactTransformationGroups.example_V_7_5_orientation
/-- info: 'CompactTransformationGroups.example_V_7_5_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.example_V_7_5_orientation
