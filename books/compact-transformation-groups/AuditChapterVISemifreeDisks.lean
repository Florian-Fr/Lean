module

import CompactTransformationGroups.ChapterVI.SemifreeDisks

/-! The statements of Theorem VI.9.1 in `CompactTransformationGroups/ChapterVI/SemifreeDisks.lean`:
each `#print axioms` is guarded to list only axioms among Lean's three standard ones. -/

#check CompactTransformationGroups.theorem_VI_9_1
/-- info: 'CompactTransformationGroups.theorem_VI_9_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_VI_9_1

#check CompactTransformationGroups.theorem_VI_9_1_fixedPoint
/-- info: 'CompactTransformationGroups.theorem_VI_9_1_fixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_VI_9_1_fixedPoint

#check CompactTransformationGroups.theorem_VI_9_1_of_injective_mfderiv
/-- info: 'CompactTransformationGroups.theorem_VI_9_1_of_injective_mfderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_VI_9_1_of_injective_mfderiv
