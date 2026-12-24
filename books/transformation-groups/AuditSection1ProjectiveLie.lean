module

import TomDieck.ChapterIV.Section1ProjectiveLie

/-! Axiom checks for the remark after IV (1.34), p. 240, for compact Lie groups:
`K(𝔄_G(1)) ≅ K₀(ℤ[G/G₀])` -/

#check @TomDieck.remark_IV_1_34_isomorphism_lie
/--
info: 'TomDieck.remark_IV_1_34_isomorphism_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.remark_IV_1_34_isomorphism_lie

#check @TomDieck.remark_IV_1_34_realization_lie
/--
info: 'TomDieck.remark_IV_1_34_realization_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.remark_IV_1_34_realization_lie

#check @TomDieck.remark_IV_1_34_stable_lie
/--
info: 'TomDieck.remark_IV_1_34_stable_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.remark_IV_1_34_stable_lie
