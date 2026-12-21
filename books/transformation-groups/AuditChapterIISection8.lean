module

import TomDieck.ChapterII.Section8

/-! The statements of Chapter II, Section 8 (the Burnside ring and stable homotopy)
in `TomDieck/ChapterII/Section8.lean`: each `#print axioms` is guarded to list only Lean's three
standard axioms. -/

#check TomDieck.proposition_II_8_6
/--
info: 'TomDieck.proposition_II_8_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_II_8_6

#check TomDieck.burnsideRing_classOf_eq_iff_card_fixedPoints
/--
info: 'TomDieck.burnsideRing_classOf_eq_iff_card_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.burnsideRing_classOf_eq_iff_card_fixedPoints

#check TomDieck.burnsideRing_degreeFunction_injective
/--
info: 'TomDieck.burnsideRing_degreeFunction_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.burnsideRing_degreeFunction_injective
