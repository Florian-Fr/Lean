module

import CompactTransformationGroups.ChapterIII.CechAcyclic

/-! The statement of Chapter III, Section 7, Theorem III.7.12 (acyclicity of orbit spaces in Čech
cohomology) in `CompactTransformationGroups/ChapterIII/CechAcyclic.lean`: each `#print axioms` is
guarded to list only Lean's three standard axioms. -/

#check CompactTransformationGroups.theorem_III_7_12
/--
info: 'CompactTransformationGroups.theorem_III_7_12' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_III_7_12
