module

import CompactTransformationGroups.ChapterIII.CechQuotientVanishing

/-! The statement of Chapter III, Section 7, Theorem III.7.13 (vanishing of the Čech cohomology
of orbit spaces) in `CompactTransformationGroups/ChapterIII/CechQuotientVanishing.lean`: each
`#print axioms` is guarded to list only Lean's three standard axioms. -/

#check CompactTransformationGroups.theorem_III_7_13
/--
info: 'CompactTransformationGroups.theorem_III_7_13' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_III_7_13
