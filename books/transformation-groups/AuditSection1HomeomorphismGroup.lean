module

import TomDieck.ChapterI.Section1HomeomorphismGroup

/-! The statements of Chapter I, (1.24), p. 8, in
`TomDieck/ChapterI/Section1HomeomorphismGroup.lean`: each `#print axioms` is guarded to list only
Lean's three standard axioms. -/

#check @TomDieck.proposition_I_1_24
/--
info: 'TomDieck.proposition_I_1_24' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_I_1_24

#check @TomDieck.proposition_I_1_24_action
/--
info: 'TomDieck.proposition_I_1_24_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_I_1_24_action

#check @TomDieck.remark_I_1_24
/--
info: 'TomDieck.remark_I_1_24' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.remark_I_1_24
