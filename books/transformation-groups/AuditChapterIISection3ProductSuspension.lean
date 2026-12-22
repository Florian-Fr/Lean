module

import TomDieck.ChapterII.Section3ProductSuspension

/-! Axiom audit for Chapter II, Section 3, the product and prism suspensions. -/

#check @TomDieck.display_II_3_8_prism
/--
info: 'TomDieck.display_II_3_8_prism' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_3_8_prism

#check @TomDieck.display_II_3_8_product_iso
/--
info: 'TomDieck.display_II_3_8_product_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_3_8_product_iso

#check @TomDieck.display_II_3_8_product
/--
info: 'TomDieck.display_II_3_8_product' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_3_8_product

#check @TomDieck.display_II_3_8_product_d
/--
info: 'TomDieck.display_II_3_8_product_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_3_8_product_d
