module

import CompactTransformationGroups.ChapterVII.UniversalBundles

/-! The statements of `CompactTransformationGroups/ChapterVII/UniversalBundles.lean` (independence
of `Ȟ^*(X_G)` of the universal bundle, p. 370): the `#print axioms` of each is guarded to list only
Lean's three standard axioms. -/

#check CompactTransformationGroups.remark_VII_1_universalBundle
/-- info: 'CompactTransformationGroups.remark_VII_1_universalBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_VII_1_universalBundle

#check CompactTransformationGroups.remark_VII_1_universalBundle_naturality
/-- info: 'CompactTransformationGroups.remark_VII_1_universalBundle_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_VII_1_universalBundle_naturality

#check CompactTransformationGroups.remark_VII_1_universalBundle_map
/-- info: 'CompactTransformationGroups.remark_VII_1_universalBundle_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_VII_1_universalBundle_map
