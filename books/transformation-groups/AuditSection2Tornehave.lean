module

import TomDieck.ChapterIV.Section2Tornehave

/-! Axiom checks for the results of tom Dieck, *Transformation Groups*, IV (2.11). Each
`#print axioms` is guarded to list at most Lean's three standard axioms. -/

#check @TomDieck.theorem_IV_2_11
/--
info: 'TomDieck.theorem_IV_2_11' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theorem_IV_2_11

#check @TomDieck.theorem_IV_2_11_representations
/--
info: 'TomDieck.theorem_IV_2_11_representations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theorem_IV_2_11_representations

#check @TomDieck.theorem_IV_2_11_lie
/--
info: 'TomDieck.theorem_IV_2_11_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theorem_IV_2_11_lie
