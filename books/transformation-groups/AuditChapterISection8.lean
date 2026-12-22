module

import TomDieck.ChapterI.Section8

/-! Axiom audit of Chapter I, (8.7)–(8.10), and the description of local objects on p. 57.
The earlier statements of Section 8 are checked in `AuditChapterI.lean`. -/

#check @TomDieck.definition_I_8_7
/--
info: 'TomDieck.definition_I_8_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.definition_I_8_7

#check @TomDieck.example_I_8_8
/--
info: 'TomDieck.example_I_8_8' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.example_I_8_8

#check @TomDieck.localObject_graph
/--
info: 'TomDieck.localObject_graph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.localObject_graph

#check @TomDieck.lemma_I_8_9
/--
info: 'TomDieck.lemma_I_8_9' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.lemma_I_8_9

#check @TomDieck.proposition_I_8_10
/--
info: 'TomDieck.proposition_I_8_10' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_I_8_10
