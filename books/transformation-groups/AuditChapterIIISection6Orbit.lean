module

import TomDieck.ChapterIII.Section6Invariants

/-! The statements of Chapter III, Section 6 (the inequality with invariants) in
`TomDieck/ChapterIII/Section6Invariants.lean`: each `#print axioms` is guarded to list only Lean's
three standard axioms. -/

#check TomDieck.proposition_III_6_6_prime
/--
info: 'TomDieck.proposition_III_6_6_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_III_6_6_prime

#check TomDieck.proposition_III_6_6_circle
/--
info: 'TomDieck.proposition_III_6_6_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_III_6_6_circle
