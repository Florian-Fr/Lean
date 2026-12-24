module

import TomDieck.ChapterIV.Section2StableLie

/-! The statements of Chapter IV, Section 2 (maps between the rings of stable self-maps of `S⁰` for
compact Lie groups) in `TomDieck/ChapterIV/Section2StableLie.lean`: each `#print axioms` is guarded
to list only Lean's three standard axioms. -/

#check @TomDieck.index_IV_2_stable_lie
/--
info: 'TomDieck.index_IV_2_stable_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.index_IV_2_stable_lie

#check @TomDieck.restriction_index_IV_2_stable_lie
/--
info: 'TomDieck.restriction_index_IV_2_stable_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.restriction_index_IV_2_stable_lie

#check @TomDieck.fixedPoints_index_IV_2_stable_lie
/--
info: 'TomDieck.fixedPoints_index_IV_2_stable_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.fixedPoints_index_IV_2_stable_lie

#check @TomDieck.display_IV_2_17_stable_lie
/--
info: 'TomDieck.display_IV_2_17_stable_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_IV_2_17_stable_lie

#check @TomDieck.finite_IV_2_stable_lie
/--
info: 'TomDieck.finite_IV_2_stable_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.finite_IV_2_stable_lie
