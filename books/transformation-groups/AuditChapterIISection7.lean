module

import TomDieck.ChapterII.Section7
import TomDieck.ChapterII.Section7Models

/-! The statements of Chapter II, Section 7 (homology with families) in
`TomDieck/ChapterII/Section7.lean` and `TomDieck/ChapterII/Section7Models.lean`: each
`#print axioms` is guarded to list only Lean's three standard axioms. -/

#check @TomDieck.IsAdjacentPair
/--
info: 'TomDieck.IsAdjacentPair' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.IsAdjacentPair

#check @TomDieck.exists_familyPair
/--
info: 'TomDieck.exists_familyPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exists_familyPair

#check @TomDieck.familyPair_unique
/--
info: 'TomDieck.familyPair_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.familyPair_unique

#check @TomDieck.proposition_II_7_1
/--
info: 'TomDieck.proposition_II_7_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_II_7_1

#check @TomDieck.IsAdjacentPair.not_conj_le
/--
info: 'TomDieck.IsAdjacentPair.not_conj_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.IsAdjacentPair.not_conj_le

#check @TomDieck.IsAdjacentPair.sub_notMem_fixedPoints
/--
info: 'TomDieck.IsAdjacentPair.sub_notMem_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.IsAdjacentPair.sub_notMem_fixedPoints

#check @TomDieck.lemma_II_7_5
/--
info: 'TomDieck.lemma_II_7_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.lemma_II_7_5

#check @TomDieck.display_II_7_3
/--
info: 'TomDieck.display_II_7_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_7_3

#check @TomDieck.proposition_II_7_4
/--
info: 'TomDieck.proposition_II_7_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_II_7_4

#check @TomDieck.exercise_II_7_8_4
/--
info: 'TomDieck.exercise_II_7_8_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_II_7_8_4

#check @TomDieck.IsIsotropyFamily.isOpenSubgroupFamily
/--
info: 'TomDieck.IsIsotropyFamily.isOpenSubgroupFamily' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.IsIsotropyFamily.isOpenSubgroupFamily

#check @TomDieck.exercise_II_7_8_1
/--
info: 'TomDieck.exercise_II_7_8_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_II_7_8_1

#check @TomDieck.exercise_II_7_8_2
/--
info: 'TomDieck.exercise_II_7_8_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_II_7_8_2
