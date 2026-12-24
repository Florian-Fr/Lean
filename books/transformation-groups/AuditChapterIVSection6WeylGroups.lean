import TomDieck.ChapterIV.Section6MaximalRank
import TomDieck.ChapterIV.Section6WeylGroups

/-!
# Axiom audit: Chapter IV, Section 6, subgroups of maximal rank and the groups `WH`

Run with `lake env lean AuditChapterIVSection6WeylGroups.lean`.
-/

/-! ### `TomDieck.ChapterIV.Section6MaximalRank` -/

#check TomDieck.theorem_IV_6_6
/-- info: 'TomDieck.theorem_IV_6_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TomDieck.theorem_IV_6_6

#check TomDieck.theorem_IV_6_6_normalizer
/-- info: 'TomDieck.theorem_IV_6_6_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TomDieck.theorem_IV_6_6_normalizer

/-! ### `TomDieck.ChapterIV.Section6WeylGroups` -/

#check TomDieck.theorem_IV_6_9_finite
/-- info: 'TomDieck.theorem_IV_6_9_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TomDieck.theorem_IV_6_9_finite

#check TomDieck.theorem_IV_6_9_bddAbove
/-- info: 'TomDieck.theorem_IV_6_9_bddAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TomDieck.theorem_IV_6_9_bddAbove

#check TomDieck.display_IV_6_12
/-- info: 'TomDieck.display_IV_6_12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TomDieck.display_IV_6_12

#check TomDieck.theorem_IV_6_9
/-- info: 'TomDieck.theorem_IV_6_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TomDieck.theorem_IV_6_9

#check TomDieck.proposition_IV_6_14
/-- info: 'TomDieck.proposition_IV_6_14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TomDieck.proposition_IV_6_14
