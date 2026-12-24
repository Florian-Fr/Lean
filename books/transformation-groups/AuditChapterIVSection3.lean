module

import TomDieck.ChapterIV.Section3
import TomDieck.ChapterIV.Section3Extensions

/-! The statements of Chapter IV, Section 3 (the space of subgroups) in
`TomDieck/ChapterIV/Section3.lean` and `TomDieck/ChapterIV/Section3Extensions.lean`, with the
library definitions they use: each `#print axioms` is guarded to list at most Lean's three standard
axioms. -/

#check @TopComb.NonemptyCloseds
/--
info: 'TopComb.NonemptyCloseds' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyCloseds

#check @TopComb.SubgroupSpace
/--
info: 'TopComb.SubgroupSpace' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace

#check @TopComb.SubgroupClassSpace
/--
info: 'TopComb.SubgroupClassSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace

#check @TopComb.finiteWeylClasses
/--
info: 'TopComb.finiteWeylClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteWeylClasses

#check @TomDieck.hausdorffMetric_IV_3
/--
info: 'TomDieck.hausdorffMetric_IV_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.hausdorffMetric_IV_3

#check @TomDieck.hausdorffMetric_IV_3_eq_zero_iff
/--
info: 'TomDieck.hausdorffMetric_IV_3_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.hausdorffMetric_IV_3_eq_zero_iff

#check @TomDieck.hausdorffMetric_IV_3_complete
/--
info: 'TomDieck.hausdorffMetric_IV_3_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.hausdorffMetric_IV_3_complete

#check @TomDieck.hausdorffMetric_IV_3_compact
/--
info: 'TomDieck.hausdorffMetric_IV_3_compact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.hausdorffMetric_IV_3_compact

#check @TomDieck.display_IV_3_1
/--
info: 'TomDieck.display_IV_3_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_IV_3_1

#check @TomDieck.display_IV_3_1_iInter
/--
info: 'TomDieck.display_IV_3_1_iInter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_IV_3_1_iInter

#check @TomDieck.subgroupSpace_IV_3_tendsto_iff
/--
info: 'TomDieck.subgroupSpace_IV_3_tendsto_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.subgroupSpace_IV_3_tendsto_iff

#check @TomDieck.proposition_IV_3_2_i
/--
info: 'TomDieck.proposition_IV_3_2_i' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_3_2_i

#check @TomDieck.proposition_IV_3_2_ii_continuous
/--
info: 'TomDieck.proposition_IV_3_2_ii_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_3_2_ii_continuous

#check @TomDieck.proposition_IV_3_2_ii
/--
info: 'TomDieck.proposition_IV_3_2_ii' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_3_2_ii

#check @TomDieck.proposition_IV_3_2_iii
/--
info: 'TomDieck.proposition_IV_3_2_iii' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_3_2_iii

#check @TomDieck.proposition_IV_3_3
/--
info: 'TomDieck.proposition_IV_3_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_3_3

#check @TomDieck.exercise_IV_3_8_1
/--
info: 'TomDieck.exercise_IV_3_8_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exercise_IV_3_8_1

#check @TomDieck.proposition_IV_3_4
/--
info: 'TomDieck.proposition_IV_3_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_3_4

#check @TomDieck.isTorus_range_IV_3_6
/--
info: 'TomDieck.isTorus_range_IV_3_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.isTorus_range_IV_3_6

#check @TomDieck.proposition_IV_3_6_subgroups
/--
info: 'TomDieck.proposition_IV_3_6_subgroups' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_3_6_subgroups

#check @TomDieck.proposition_IV_3_6_tendsto
/--
info: 'TomDieck.proposition_IV_3_6_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_3_6_tendsto

#check @TomDieck.proposition_IV_3_6
/--
info: 'TomDieck.proposition_IV_3_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_IV_3_6
