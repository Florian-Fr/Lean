module

import TomDieck.ChapterIV.Section2RitterSegal

/-! Axiom checks for the results of tom Dieck, *Transformation Groups*, IV (2.9). Each
`#print axioms` is guarded to list at most Lean's three standard axioms. -/

#check @TomDieck.proposition_IV_2_9
/--
info: 'TomDieck.proposition_IV_2_9' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_2_9

#check @TomDieck.proposition_IV_2_9_representations
/--
info: 'TomDieck.proposition_IV_2_9_representations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_2_9_representations

#check @TomDieck.proposition_IV_2_9_lie
/--
info: 'TomDieck.proposition_IV_2_9_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_2_9_lie
