module

import CompactTransformationGroups.ChapterVI.InvolutionGroups

/-! The statements of Section VI.8 in
`CompactTransformationGroups/ChapterVI/InvolutionGroups.lean`: Theorem VI.8.2 and the abelian
semigroup of p. 337. Each `#print axioms` is guarded to list only Lean's three standard axioms. -/

#check CompactTransformationGroups.remark_VI_8_semigroup
/--
info: 'CompactTransformationGroups.remark_VI_8_semigroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_VI_8_semigroup

#check CompactTransformationGroups.theorem_VI_8_2
/--
info: 'CompactTransformationGroups.theorem_VI_8_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_VI_8_2
