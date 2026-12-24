module

import TomDieck.ChapterIV.Section2Stems

/-! The statements of Chapter IV, Section 2 on the Burnside ring and stable self-maps of `S⁰` of a
finite group (pp. 157, 240 and 244): each `#print axioms` is guarded to list only Lean's three
standard axioms. -/

#check @TomDieck.eulerRelation
/--
info: 'TomDieck.eulerRelation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.eulerRelation

#check @TomDieck.eulerRelation_iff
/--
info: 'TomDieck.eulerRelation_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.eulerRelation_iff

#check @TomDieck.display_II_8_4_burnside
/--
info: 'TomDieck.display_II_8_4_burnside' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_8_4_burnside

#check @TomDieck.proposition_IV_2_2_stems
/--
info: 'TomDieck.proposition_IV_2_2_stems' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_2_2_stems

#check @TomDieck.degree_index_IV_2
/--
info: 'TomDieck.degree_index_IV_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.degree_index_IV_2

#check @TomDieck.restriction_index_IV_2
/--
info: 'TomDieck.restriction_index_IV_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.restriction_index_IV_2
