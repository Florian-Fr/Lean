module

import CompactTransformationGroups.ChapterVII.HopfInvariant

/-! The statement of Chapter VII in
`CompactTransformationGroups/ChapterVII/HopfInvariant.lean`: the `#print axioms` is guarded to list
only Lean's three standard axioms. -/

#check CompactTransformationGroups.theorem_VII_9_1_spheres
/--
info: 'CompactTransformationGroups.theorem_VII_9_1_spheres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_VII_9_1_spheres
