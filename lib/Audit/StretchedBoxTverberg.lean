import TopComb.Por.StretchedGrid

/-! Check the public statements and reject any axiom beyond Lean's three standard axioms. -/

#check TopComb.injective_of_solutions_pos
#check TopComb.exists_nonneg_solution_of_path
#check TopComb.Separated.card_ge_and_layered
#check TopComb.Separated.weight_pos
#check TopComb.Layered.exists_common_point
#check TopComb.card_and_injOn_mul
#check TopComb.ncard_layered
#check TopComb.Separated.hullsMeet_iff_layered
#check TopComb.separated_of_stretchedBox
#check TopComb.ncard_tverbergPartitions_stretchedBox

/-- info: 'TopComb.injective_of_solutions_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.injective_of_solutions_pos

/-- info: 'TopComb.exists_nonneg_solution_of_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_nonneg_solution_of_path

/-- info: 'TopComb.Separated.card_ge_and_layered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Separated.card_ge_and_layered

/-- info: 'TopComb.Separated.weight_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Separated.weight_pos

/-- info: 'TopComb.Layered.exists_common_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Layered.exists_common_point

/-- info: 'TopComb.card_and_injOn_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.card_and_injOn_mul

/-- info: 'TopComb.ncard_layered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.ncard_layered

/-- info: 'TopComb.Separated.hullsMeet_iff_layered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Separated.hullsMeet_iff_layered

/-- info: 'TopComb.separated_of_stretchedBox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.separated_of_stretchedBox

/-- info: 'TopComb.ncard_tverbergPartitions_stretchedBox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.ncard_tverbergPartitions_stretchedBox
