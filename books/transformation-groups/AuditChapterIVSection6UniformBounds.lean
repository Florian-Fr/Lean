import TomDieck.ChapterIV.Section6UniformBounds

/-!
# Axiom audit: Chapter IV, Section 6, the bound for `F(G)`

Run with `lake env lean AuditChapterIVSection6UniformBounds.lean`.
-/

#check TomDieck.theorem_IV_6_9_bddAbove_uniform
/-- info: 'TomDieck.theorem_IV_6_9_bddAbove_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TomDieck.theorem_IV_6_9_bddAbove_uniform
