module

import TomDieck.ChapterIII.Section4Semifree

/-! Axiom audit for the semifree example in tom Dieck, *Transformation Groups*, III.(4.42). -/

#check @TomDieck.remark_III_4_42
/--
info: 'TomDieck.remark_III_4_42' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.remark_III_4_42

#check @TomDieck.deformation_III_4_42
/--
info: 'TomDieck.deformation_III_4_42' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.deformation_III_4_42

#check @TomDieck.inclusion_III_4_42
/--
info: 'TomDieck.inclusion_III_4_42' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.inclusion_III_4_42
