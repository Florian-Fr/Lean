import TopComb.GromovHausdorff.EdwardsDistance

/-! # Axiom audit of the library: the space of compact metric spaces

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/GromovHausdorffSpaceTopology.lean`. -/

#check TopComb.GHSpace.dense_finite
/-- info: 'TopComb.GHSpace.dense_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHSpace.dense_finite

#check TopComb.GHSpace.contractibleSpace
/-- info: 'TopComb.GHSpace.contractibleSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHSpace.contractibleSpace

#check TopComb.GHSpace.exists_isometry_ray
/-- info: 'TopComb.GHSpace.exists_isometry_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHSpace.exists_isometry_ray

#check TopComb.GHSpace.not_totallyBounded_of_mem_nhds
/-- info: 'TopComb.GHSpace.not_totallyBounded_of_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHSpace.not_totallyBounded_of_mem_nhds

#check TopComb.GHSpace.not_locallyCompactSpace
/-- info: 'TopComb.GHSpace.not_locallyCompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHSpace.not_locallyCompactSpace

#check TopComb.GHSpace.closure_graphs
/-- info: 'TopComb.GHSpace.closure_graphs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHSpace.closure_graphs

#check TopComb.GHSpace.exists_isEmbedding_cube
/-- info: 'TopComb.GHSpace.exists_isEmbedding_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHSpace.exists_isEmbedding_cube

#check TopComb.edwardsDist_le_iff
/-- info: 'TopComb.edwardsDist_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edwardsDist_le_iff

#check TopComb.edwardsDist_eq_zero_iff
/-- info: 'TopComb.edwardsDist_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edwardsDist_eq_zero_iff

#check TopComb.edwardsDist_le_two_mul_dist
/-- info: 'TopComb.edwardsDist_le_two_mul_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edwardsDist_le_two_mul_dist

#check TopComb.EdwardsSpace.instMetricSpace
/-- info: 'TopComb.EdwardsSpace.instMetricSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EdwardsSpace.instMetricSpace

#check TopComb.EdwardsSpace.dist_mk_mk
/-- info: 'TopComb.EdwardsSpace.dist_mk_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EdwardsSpace.dist_mk_mk

#check TopComb.EdwardsSpace.dense_finite
/-- info: 'TopComb.EdwardsSpace.dense_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EdwardsSpace.dense_finite

#check TopComb.EdwardsSpace.dense_graphs
/-- info: 'TopComb.EdwardsSpace.dense_graphs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EdwardsSpace.dense_graphs

#check TopComb.EdwardsSpace.separableSpace
/-- info: 'TopComb.EdwardsSpace.separableSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EdwardsSpace.separableSpace

#check TopComb.EdwardsSpace.contractibleSpace
/-- info: 'TopComb.EdwardsSpace.contractibleSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EdwardsSpace.contractibleSpace

#check TopComb.EdwardsSpace.exists_isometry_ray
/-- info: 'TopComb.EdwardsSpace.exists_isometry_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EdwardsSpace.exists_isometry_ray

#check TopComb.EdwardsSpace.exists_isEmbedding_cube
/-- info: 'TopComb.EdwardsSpace.exists_isEmbedding_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EdwardsSpace.exists_isEmbedding_cube

#check TopComb.EdwardsSpace.not_totallyBounded_of_mem_nhds
/-- info: 'TopComb.EdwardsSpace.not_totallyBounded_of_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EdwardsSpace.not_totallyBounded_of_mem_nhds

#check TopComb.EdwardsSpace.not_locallyCompactSpace
/-- info: 'TopComb.EdwardsSpace.not_locallyCompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EdwardsSpace.not_locallyCompactSpace
