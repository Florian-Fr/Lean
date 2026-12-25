module

import CompactTransformationGroups.ChapterVII.BrieskornExample

/-! The Brieskorn example of Section VII.4 in
`CompactTransformationGroups/ChapterVII/BrieskornExample.lean`: the `#print axioms` is guarded to
list only Lean's three standard axioms. -/

#check CompactTransformationGroups.example_VII_4_brieskorn
/-- info: 'CompactTransformationGroups.example_VII_4_brieskorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.example_VII_4_brieskorn

/-- info: 'CompactTransformationGroups.nonempty_homeomorph_sphere_rotVariety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.nonempty_homeomorph_sphere_rotVariety
