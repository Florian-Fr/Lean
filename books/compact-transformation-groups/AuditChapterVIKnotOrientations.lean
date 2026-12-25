module

import CompactTransformationGroups.ChapterVI.KnotOrientations

/-! The statements on the orientations of `O(n)`-knot manifolds (Section VI.7, p. 337) in
`CompactTransformationGroups/ChapterVI/KnotOrientations.lean`. Each `#print axioms` is guarded to
list only Lean's three standard axioms. -/

#check CompactTransformationGroups.remark_VI_7_orientation_even
/--
info: 'CompactTransformationGroups.remark_VI_7_orientation_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_VI_7_orientation_even

#check CompactTransformationGroups.remark_VI_7_orientation_odd
/--
info: 'CompactTransformationGroups.remark_VI_7_orientation_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_VI_7_orientation_odd

#check CompactTransformationGroups.remark_VI_7_four_orientations
/--
info: 'CompactTransformationGroups.remark_VI_7_four_orientations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_VI_7_four_orientations

#check CompactTransformationGroups.remark_VI_7_oriented_correspondence
/--
info: 'CompactTransformationGroups.remark_VI_7_oriented_correspondence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_VI_7_oriented_correspondence
