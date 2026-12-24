module

import TomDieck.ChapterIII.Section4ExercisesFixedDegree

/-! The statements of Chapter III, (4.45), Exercise 4: each `#print axioms` is guarded to
list only Lean's three standard axioms. -/

#check TomDieck.exercise_III_4_45_4_modules
/--
info: 'TomDieck.exercise_III_4_45_4_modules' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_4_45_4_modules

#check TomDieck.exercise_III_4_45_4_realization
/--
info: 'TomDieck.exercise_III_4_45_4_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_4_45_4_realization

#check TomDieck.exercise_III_4_45_4
/--
info: 'TomDieck.exercise_III_4_45_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_III_4_45_4
