import ConstrainedBarycenters

/-! Check the public statements and reject any axiom beyond Lean's three standard axioms: the
results of arXiv:1411.4417 in `ConstrainedBarycenters`, and the library theorems they restate. -/

#check ConstrainedBarycenters.theorem_1
#check ConstrainedBarycenters.theorem_2
#check ConstrainedBarycenters.lemma_4_general
#check ConstrainedBarycenters.lemma_4
#check ConstrainedBarycenters.lemma_4_isPrimePow
#check ConstrainedBarycenters.theorem_5
#check ConstrainedBarycenters.theorem_5_isPrimePow
#check TopComb.exists_eq_zero_of_freeRepresentation
#check TopComb.exists_eq_zero_of_cyclic_map
#check TopComb.not_isNConnected_of_cyclic_map_Wne
#check TopComb.Polytope.exists_barycenter_mem_skeleton
#check TopComb.exists_sum_eq_zero_of_constraint

/-- info: 'ConstrainedBarycenters.theorem_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ConstrainedBarycenters.theorem_1

/-- info: 'ConstrainedBarycenters.theorem_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ConstrainedBarycenters.theorem_2

/-- info: 'ConstrainedBarycenters.lemma_4_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ConstrainedBarycenters.lemma_4_general

/-- info: 'ConstrainedBarycenters.lemma_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ConstrainedBarycenters.lemma_4

/-- info: 'ConstrainedBarycenters.lemma_4_isPrimePow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ConstrainedBarycenters.lemma_4_isPrimePow

/-- info: 'ConstrainedBarycenters.theorem_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ConstrainedBarycenters.theorem_5

/-- info: 'ConstrainedBarycenters.theorem_5_isPrimePow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ConstrainedBarycenters.theorem_5_isPrimePow

/-- info: 'TopComb.exists_eq_zero_of_freeRepresentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_eq_zero_of_freeRepresentation

/-- info: 'TopComb.exists_eq_zero_of_cyclic_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_eq_zero_of_cyclic_map

/-- info: 'TopComb.not_isNConnected_of_cyclic_map_Wne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.not_isNConnected_of_cyclic_map_Wne

/-- info: 'TopComb.Polytope.exists_barycenter_mem_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Polytope.exists_barycenter_mem_skeleton

/-- info: 'TopComb.exists_sum_eq_zero_of_constraint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_sum_eq_zero_of_constraint
