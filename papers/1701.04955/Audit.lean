module

import FairDivisionKKM

/-! # Axiom audit

Checks that every result of arXiv:1701.04955 formalized here depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit.lean`. -/

#check FairDivisionKKM.corollary_3_4
/-- info: 'FairDivisionKKM.corollary_3_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.corollary_3_4

#check FairDivisionKKM.theorem_3_5
/-- info: 'FairDivisionKKM.theorem_3_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_3_5

#check FairDivisionKKM.theorem_3_5_count
/-- info: 'FairDivisionKKM.theorem_3_5_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_3_5_count

#check FairDivisionKKM.theorem_3_6
/-- info: 'FairDivisionKKM.theorem_3_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_3_6

#check FairDivisionKKM.corollary_3_7
/-- info: 'FairDivisionKKM.corollary_3_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.corollary_3_7

#check FairDivisionKKM.theorem_3_8
/-- info: 'FairDivisionKKM.theorem_3_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_3_8

#check FairDivisionKKM.corollary_3_9
/-- info: 'FairDivisionKKM.corollary_3_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.corollary_3_9

#check FairDivisionKKM.ham_sandwich
/-- info: 'FairDivisionKKM.ham_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.ham_sandwich

#check FairDivisionKKM.massDelta_one_le
/-- info: 'FairDivisionKKM.massDelta_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.massDelta_one_le

#check FairDivisionKKM.avis_ramos
/-- info: 'FairDivisionKKM.avis_ramos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.avis_ramos

#check FairDivisionKKM.theorem_2_2_one
/-- info: 'FairDivisionKKM.theorem_2_2_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_2_2_one

#check FairDivisionKKM.theorem_2_2_two
/-- info: 'FairDivisionKKM.theorem_2_2_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_2_2_two

#check FairDivisionKKM.theorem_2_2_three
/-- info: 'FairDivisionKKM.theorem_2_2_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_2_2_three

#check FairDivisionKKM.isSpernerColoring_iff
/-- info: 'FairDivisionKKM.isSpernerColoring_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.isSpernerColoring_iff

#check FairDivisionKKM.lemma_3_1
/-- info: 'FairDivisionKKM.lemma_3_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.lemma_3_1

#check FairDivisionKKM.theorem_3_2
/-- info: 'FairDivisionKKM.theorem_3_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_3_2

#check FairDivisionKKM.theorem_4_1
/-- info: 'FairDivisionKKM.theorem_4_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_4_1

#check FairDivisionKKM.theorem_4_2
/-- info: 'FairDivisionKKM.theorem_4_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_4_2

#check FairDivisionKKM.theorem_4_2_sphere
/-- info: 'FairDivisionKKM.theorem_4_2_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_4_2_sphere

#check FairDivisionKKM.lemma_4_3
/-- info: 'FairDivisionKKM.lemma_4_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.lemma_4_3

#check FairDivisionKKM.theorem_4_4
/-- info: 'FairDivisionKKM.theorem_4_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_4_4

#check FairDivisionKKM.theorem_4_4_strict
/-- info: 'FairDivisionKKM.theorem_4_4_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_4_4_strict

#check FairDivisionKKM.theorem_4_4_general
/-- info: 'FairDivisionKKM.theorem_4_4_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_4_4_general

#check FairDivisionKKM.theorem_4_4_facets_div
/-- info: 'FairDivisionKKM.theorem_4_4_facets_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_4_4_facets_div

#check FairDivisionKKM.lemma_4_6
/-- info: 'FairDivisionKKM.lemma_4_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.lemma_4_6

#check FairDivisionKKM.theorem_4_7
/-- info: 'FairDivisionKKM.theorem_4_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_4_7

#check FairDivisionKKM.theorem_4_7_stacked
/-- info: 'FairDivisionKKM.theorem_4_7_stacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_4_7_stacked

#check FairDivisionKKM.theorem_4_7_sphere
/-- info: 'FairDivisionKKM.theorem_4_7_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_4_7_sphere

#check FairDivisionKKM.theorem_4_8
/-- info: 'FairDivisionKKM.theorem_4_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_4_8

#check FairDivisionKKM.lemma_2_3
/-- info: 'FairDivisionKKM.lemma_2_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.lemma_2_3

#check FairDivisionKKM.theorem_2_1
/--
info: 'FairDivisionKKM.theorem_2_1' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_2_1

#check FairDivisionKKM.lemma_2_8
/-- info: 'FairDivisionKKM.lemma_2_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.lemma_2_8

#check FairDivisionKKM.lemma_2_9
/-- info: 'FairDivisionKKM.lemma_2_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.lemma_2_9

#check FairDivisionKKM.theorem_2_7
/--
info: 'FairDivisionKKM.theorem_2_7' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_2_7

#check FairDivisionKKM.binary_splitting_of_le_two
/--
info: 'FairDivisionKKM.binary_splitting_of_le_two' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.binary_splitting_of_le_two

#check FairDivisionKKM.example_2_5
/--
info: 'FairDivisionKKM.example_2_5' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.example_2_5

#check FairDivisionKKM.example_2_5_four
/--
info: 'FairDivisionKKM.example_2_5_four' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.example_2_5_four

#check FairDivisionKKM.example_2_10
/--
info: 'FairDivisionKKM.example_2_10' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.example_2_10

#check FairDivisionKKM.theorem_2_4
/--
info: 'FairDivisionKKM.theorem_2_4' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_2_4

#check FairDivisionKKM.binary_splitting_four
/--
info: 'FairDivisionKKM.binary_splitting_four' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.binary_splitting_four

#check FairDivisionKKM.Conjecture_2_11

#check FairDivisionKKM.theorem_4_9
/-- info: 'FairDivisionKKM.theorem_4_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.theorem_4_9

#check FairDivisionKKM.lemma_4_5
/-- info: 'FairDivisionKKM.lemma_4_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FairDivisionKKM.lemma_4_5
