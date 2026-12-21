module

import CompactTransformationGroups.ChapterIV.ActionsOnTori

/-! The statements of Section IV.9 (Theorem IV.9.2, the freeness part of Theorem IV.9.3 and
Lemma IV.9.4) in `CompactTransformationGroups/ChapterIV/ActionsOnTori.lean`: each `#print axioms`
is guarded to list only Lean's three standard axioms. -/

#check CompactTransformationGroups.theorem_IV_9_2
/--
info: 'CompactTransformationGroups.theorem_IV_9_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_9_2

#check CompactTransformationGroups.theorem_IV_9_3_free
/--
info: 'CompactTransformationGroups.theorem_IV_9_3_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_IV_9_3_free

#check CompactTransformationGroups.lemma_IV_9_4
/--
info: 'CompactTransformationGroups.lemma_IV_9_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.lemma_IV_9_4
