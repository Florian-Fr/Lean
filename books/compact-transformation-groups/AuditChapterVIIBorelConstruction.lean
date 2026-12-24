module

import CompactTransformationGroups.ChapterVII.BorelConstruction

/-! The statements of Chapter VII, Section 1, on the definition of `Ȟⁿ(X_G; K)` (pp. 369–370) in
`CompactTransformationGroups/ChapterVII/BorelConstruction.lean`: each `#print axioms` is guarded to
list only Lean's three standard axioms. -/

#check CompactTransformationGroups.remark_VII_1_stability
/--
info: 'CompactTransformationGroups.remark_VII_1_stability' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_VII_1_stability

#check CompactTransformationGroups.remark_VII_1_limit
/--
info: 'CompactTransformationGroups.remark_VII_1_limit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_VII_1_limit

#check CompactTransformationGroups.remark_VII_1_borel
/--
info: 'CompactTransformationGroups.remark_VII_1_borel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_VII_1_borel

#check CompactTransformationGroups.remark_VII_1_finite
/--
info: 'CompactTransformationGroups.remark_VII_1_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_VII_1_finite
