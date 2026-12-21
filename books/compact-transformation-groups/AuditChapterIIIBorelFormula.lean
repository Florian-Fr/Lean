module

import CompactTransformationGroups.ChapterIII.BorelFormula

/-! The statement of Chapter III, Section 10, Theorem III.10.12 (Borel's formula, with `r(H)`
odd) in `CompactTransformationGroups/ChapterIII/BorelFormula.lean`: its `#print axioms` is guarded
to list only Lean's three standard axioms. -/

#check CompactTransformationGroups.theorem_III_10_12
/--
info: 'CompactTransformationGroups.theorem_III_10_12' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_III_10_12
