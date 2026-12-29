module

import FanCovering.SignedClosedSets

/-! # Axiom audit: signed closed sets on spheres and balls

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true AuditSignedClosedSets.lean`.

Source: K. Fan, *A generalization of Tucker's combinatorial lemma with topological applications*,
Ann. of Math. 56 (1952), 431–437. -/

#check FanCovering.fan_signed_closed_sets
#check FanCovering.fan_odd_functions
#check FanCovering.fan_signed_closed_sets_ball
#check FanCovering.exists_mem_iff_neg_mem_of_card_eq
#check FanCovering.alternating_closed_cover
#check FanCovering.theorem_1_1
#check FanCovering.le_of_strictMono_fin

/-- info: 'FanCovering.fan_signed_closed_sets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FanCovering.fan_signed_closed_sets

/-- info: 'FanCovering.fan_odd_functions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FanCovering.fan_odd_functions

/-- info: 'FanCovering.fan_signed_closed_sets_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FanCovering.fan_signed_closed_sets_ball

/-- info: 'FanCovering.exists_mem_iff_neg_mem_of_card_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FanCovering.exists_mem_iff_neg_mem_of_card_eq

/-- info: 'FanCovering.alternating_closed_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FanCovering.alternating_closed_cover

/-- info: 'FanCovering.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FanCovering.theorem_1_1

/-- info: 'FanCovering.le_of_strictMono_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FanCovering.le_of_strictMono_fin
