module

import CompactTransformationGroups.ChapterIII.Contiguity

/-! The statements on contiguous equivariant maps (the remark at the end of Chapter III, Section 3)
in `CompactTransformationGroups/ChapterIII/Contiguity.lean`: each `#print axioms` is guarded to
list only Lean's three standard axioms. -/

#check CompactTransformationGroups.remark_III_3_contiguity
/--
info: 'CompactTransformationGroups.remark_III_3_contiguity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_III_3_contiguity

#check CompactTransformationGroups.remark_III_3_contiguity_homology
/--
info: 'CompactTransformationGroups.remark_III_3_contiguity_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_III_3_contiguity_homology

#check CompactTransformationGroups.remark_III_3_contiguity_cohomology
/--
info: 'CompactTransformationGroups.remark_III_3_contiguity_cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_III_3_contiguity_cohomology
