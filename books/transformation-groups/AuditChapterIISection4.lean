module

import TomDieck.ChapterII.Section4

/-! The statements of Chapter II, Section 4 (the classification theorem of Hopf)
in `TomDieck/ChapterII/Section4.lean`: each `#print axioms` is guarded to list only Lean's three
standard axioms. -/

#check TomDieck.lemma_II_4_5_i
/--
info: 'TomDieck.lemma_II_4_5_i' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.lemma_II_4_5_i

#check TomDieck.lemma_II_4_5_ii
/--
info: 'TomDieck.lemma_II_4_5_ii' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.lemma_II_4_5_ii
