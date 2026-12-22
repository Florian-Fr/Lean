module

import TomDieck.ChapterI.Section4

/-! Axiom audit for base change in Chapter I, display (4.13).
The other statements of Section 4 are checked in `AuditChapterI.lean`. -/

#check @TomDieck.display_I_4_13
/--
info: 'TomDieck.display_I_4_13' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_I_4_13
