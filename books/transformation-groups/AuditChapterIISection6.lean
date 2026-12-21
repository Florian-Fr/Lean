module

import TomDieck.ChapterII.Section6

/-! The statements of Chapter II, Section 6 (stable homotopy, homology, cohomology)
in `TomDieck/ChapterII/Section6.lean`: each `#print axioms` is guarded to list only Lean's three
standard axioms. -/

#check TomDieck.lemma_II_6_1
/--
info: 'TomDieck.lemma_II_6_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.lemma_II_6_1

#check TomDieck.display_II_6_10
/--
info: 'TomDieck.display_II_6_10' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_6_10
