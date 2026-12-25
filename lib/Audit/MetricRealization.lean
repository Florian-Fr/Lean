import TopComb.Simplicial.MetricRealization

/-! # Axiom audit of the library: simplicial complexes with the metric topology

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/MetricRealization.lean`. -/

#check TopComb.MetricRealization.continuous_iff
/-- info: 'TopComb.MetricRealization.continuous_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricRealization.continuous_iff

#check TopComb.MetricRealization.isEmbedding_coord
/-- info: 'TopComb.MetricRealization.isEmbedding_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricRealization.isEmbedding_coord

#check TopComb.MetricRealization.homotopicRel
/-- info: 'TopComb.MetricRealization.homotopicRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricRealization.homotopicRel

#check TopComb.MetricRealization.starPartition
/-- info: 'TopComb.MetricRealization.starPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricRealization.starPartition

#check TopComb.MetricRealization.isSubordinate_starPartition
/-- info: 'TopComb.MetricRealization.isSubordinate_starPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricRealization.isSubordinate_starPartition

#check TopComb.MetricRealization.continuous_shrink
/-- info: 'TopComb.MetricRealization.continuous_shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricRealization.continuous_shrink

#check TopComb.MetricRealization.homotopyEquiv
/-- info: 'TopComb.MetricRealization.homotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricRealization.homotopyEquiv

#check TopComb.MetricRealization.homotopyEquiv_apply
/-- info: 'TopComb.MetricRealization.homotopyEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricRealization.homotopyEquiv_apply

#check TopComb.Simplicial.homotopic_of_common_face
/-- info: 'TopComb.Simplicial.homotopic_of_common_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.homotopic_of_common_face

#check TopComb.exists_partitionOfUnity_of_pointFinite
/-- info: 'TopComb.exists_partitionOfUnity_of_pointFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_partitionOfUnity_of_pointFinite
