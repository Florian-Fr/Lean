module

import TomDieck.ChapterIII.Section4Algebras

/-! Axiom audit for display (4.15) as an isomorphism of algebras, `p ≠ 0`, in tom Dieck,
*Transformation Groups*, Chapter III, Section 4. -/

#check @TomDieck.display_III_4_15_homomorphism

/-- info: 'TomDieck.display_III_4_15_homomorphism' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_III_4_15_homomorphism

#check @TomDieck.display_III_4_15_parity

/-- info: 'TomDieck.display_III_4_15_parity' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_III_4_15_parity

#check @TomDieck.display_III_4_15_algebra

/-- info: 'TomDieck.display_III_4_15_algebra' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_III_4_15_algebra

#check @TomDieck.display_III_4_15_kernel

/-- info: 'TomDieck.display_III_4_15_kernel' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_III_4_15_kernel
