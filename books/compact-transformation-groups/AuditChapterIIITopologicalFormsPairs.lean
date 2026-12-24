module

import CompactTransformationGroups.ChapterIII.TopologicalFormsPairs

/-! The statements of Chapter III, Theorems III.4.3 and III.5.2 for pairs in singular homology, in
`CompactTransformationGroups/ChapterIII/TopologicalFormsPairs.lean`: each `#print axioms` is
guarded to list only Lean's three standard axioms. -/

#check CompactTransformationGroups.theorem_III_4_3_realization_pair
/--
info: 'CompactTransformationGroups.theorem_III_4_3_realization_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_III_4_3_realization_pair

#check CompactTransformationGroups.theorem_III_5_2_realization_pair
/--
info: 'CompactTransformationGroups.theorem_III_5_2_realization_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_III_5_2_realization_pair
