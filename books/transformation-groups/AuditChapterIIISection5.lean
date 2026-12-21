module

import TomDieck.ChapterIII.Section5

/-! The statements of Chapter III, Section 5 (p-groups and characters) in
`TomDieck/ChapterIII/Section5.lean`: each `#print axioms` is guarded to list only Lean's three
standard axioms. -/

#check TomDieck.lemma_III_5_3
/--
info: 'TomDieck.lemma_III_5_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.lemma_III_5_3

#check TomDieck.display_III_5_6
/--
info: 'TomDieck.display_III_5_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_III_5_6
