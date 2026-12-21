module

import CompactTransformationGroups.ChapterIV.TopDegree

/-! The statements of Theorem IV.2.6 (involutions with fixed sets of codimension one on integral
cohomology spheres) and Theorem IV.3.12 (absence of special exceptional orbits) in
`CompactTransformationGroups/ChapterIV/TopDegree.lean`: each `#print axioms` is guarded to
list only axioms among Lean's three standard ones. -/

#check CompactTransformationGroups.theorem_IV_2_6
/-- info: 'CompactTransformationGroups.theorem_IV_2_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_2_6

#check CompactTransformationGroups.theorem_IV_3_12
/-- info: 'CompactTransformationGroups.theorem_IV_3_12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_3_12
