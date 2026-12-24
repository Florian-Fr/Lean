module

import TomDieck.ChapterII.Section7Join

/-! The statements of `TomDieck/ChapterII/Section7Join.lean` (Chapter II, Section 7: existence of
models and fixed points of classifying spaces): each `#print axioms` is guarded to list only Lean's
three standard axioms. -/

#check @TomDieck.exercise_II_7_8_1_exists
/--
info: 'TomDieck.exercise_II_7_8_1_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_II_7_8_1_exists

#check @TomDieck.IsAdjacentPair.conj_eq_of_le
/--
info: 'TomDieck.IsAdjacentPair.conj_eq_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.IsAdjacentPair.conj_eq_of_le

#check @TomDieck.IsAdjacentPair.mem
/--
info: 'TomDieck.IsAdjacentPair.mem' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.IsAdjacentPair.mem

#check @TomDieck.fixedPoints_equiv_universalSpace
/--
info: 'TomDieck.fixedPoints_equiv_universalSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.fixedPoints_equiv_universalSpace

#check @TomDieck.quotient_fixedPoints_equiv_universalSpace
/--
info: 'TomDieck.quotient_fixedPoints_equiv_universalSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.quotient_fixedPoints_equiv_universalSpace

#check @TomDieck.exercise_II_7_8_5_component
/--
info: 'TomDieck.exercise_II_7_8_5_component' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_II_7_8_5_component
