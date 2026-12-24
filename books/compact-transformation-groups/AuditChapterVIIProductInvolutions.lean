module

import CompactTransformationGroups.ChapterVII.ProductInvolutions

/-! The statements of Chapter VII, Section 8 (Theorem VII.8.1 with the values of `q`) in
`CompactTransformationGroups/ChapterVII/ProductInvolutions.lean`: each `#print axioms` is guarded to
list only Lean's three standard axioms. -/

#check CompactTransformationGroups.degree_of_square_ne_zero
/--
info: 'CompactTransformationGroups.degree_of_square_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.degree_of_square_ne_zero

#check CompactTransformationGroups.theorem_VII_8_1_degrees
/--
info: 'CompactTransformationGroups.theorem_VII_8_1_degrees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_VII_8_1_degrees
