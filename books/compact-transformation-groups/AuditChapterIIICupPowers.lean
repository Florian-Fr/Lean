module

import CompactTransformationGroups.ChapterIII.CupPowers

/-! The statement of Chapter III, Section 10, Lemma III.10.8 (powers of classes on finitistic
spaces) in `CompactTransformationGroups/ChapterIII/CupPowers.lean`: each `#print axioms` is
guarded to list only Lean's three standard axioms. -/

#check CompactTransformationGroups.lemma_III_10_8
/--
info: 'CompactTransformationGroups.lemma_III_10_8' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.lemma_III_10_8
