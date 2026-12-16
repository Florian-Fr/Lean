module

import CompactTransformationGroups.Chapter0Section5

/-! The statements of Chapter 0, Section 5 (Theorems 0.5.1 and 0.5.2, Lemma 0.5.3 and
Theorem 0.5.4) in `CompactTransformationGroups/Chapter0Section5.lean`: each `#print axioms` is
guarded to list only Lean's three standard axioms. -/

#check CompactTransformationGroups.theorem_0_5_1
/--
info: 'CompactTransformationGroups.theorem_0_5_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_0_5_1

#check CompactTransformationGroups.theorem_0_5_2
/--
info: 'CompactTransformationGroups.theorem_0_5_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_0_5_2

#check CompactTransformationGroups.lemma_0_5_3
/--
info: 'CompactTransformationGroups.lemma_0_5_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.lemma_0_5_3

#check CompactTransformationGroups.theorem_0_5_4
/--
info: 'CompactTransformationGroups.theorem_0_5_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_0_5_4
