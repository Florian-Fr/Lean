module

import TomDieck.ChapterIV.Section1Projective

/-! Axiom checks for the remark after IV (1.34), p. 240: `K(𝔄_G(1)) ≅ K₀(ℤ[G])` -/

#check @TomDieck.remark_IV_1_34_isomorphism
/--
info: 'TomDieck.remark_IV_1_34_isomorphism' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.remark_IV_1_34_isomorphism

#check @TomDieck.remark_IV_1_34_stable
/--
info: 'TomDieck.remark_IV_1_34_stable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.remark_IV_1_34_stable
