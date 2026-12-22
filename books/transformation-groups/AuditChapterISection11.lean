module

import TomDieck.ChapterI.Section11

/-! Audit for the comparison with induction of group representations, Example I(11.10).
The other statements of Section 11 are audited in `AuditChapterI.lean`. -/

#check TomDieck.example_I_11_10
/--
info: 'TomDieck.example_I_11_10' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.example_I_11_10
