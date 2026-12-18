module

import CompactTransformationGroups.ChapterIISection10

/-! The statements of Chapter II, Section 10 (Theorem II.10.1, Corollary II.10.2 and the remark
after it: linear embedding of `G`-spaces) in `CompactTransformationGroups/ChapterIISection10.lean`:
each `#print axioms` is guarded to list only axioms among Lean's three standard ones. -/

#check CompactTransformationGroups.theorem_II_10_1
/--
info: 'CompactTransformationGroups.theorem_II_10_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_II_10_1

#check CompactTransformationGroups.corollary_II_10_2
/--
info: 'CompactTransformationGroups.corollary_II_10_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.corollary_II_10_2

#check CompactTransformationGroups.remark_II_10_2
/--
info: 'CompactTransformationGroups.remark_II_10_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_II_10_2
