import TomDieck.ChapterIV.Section6Cokernel

/-!
# Axiom audit: Chapter IV, Section 6, the exponent of the cokernel of `A(G) → C(G)`

Run with `lake env lean AuditChapterIVSection6Cokernel.lean`.
-/

#check TomDieck.proposition_IV_6_15_lie
/-- info: 'TomDieck.proposition_IV_6_15_lie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TomDieck.proposition_IV_6_15_lie
