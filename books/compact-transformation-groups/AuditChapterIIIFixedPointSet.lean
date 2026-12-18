module

import CompactTransformationGroups.ChapterIII.FixedPointSet

/-! The statement of Theorem III.6.6 (the Čech cohomology of the fixed point set) in
`CompactTransformationGroups/ChapterIII/FixedPointSet.lean`: each `#print axioms` is guarded to list
only Lean's three standard axioms. -/

#check CompactTransformationGroups.theorem_III_6_6
/--
info: 'CompactTransformationGroups.theorem_III_6_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_III_6_6
