import HeawoodInequalities

/-! # Audit: higher-dimensional Heawood inequalities and ranks of partial matrices -/

#check @TopComb.Heawood.VanKampen.join_bound
/-- info: 'TopComb.Heawood.VanKampen.join_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.join_bound

#check @TopComb.Heawood.VanKampen.join_bound_large
/-- info: 'TopComb.Heawood.VanKampen.join_bound_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.join_bound_large

#check @TopComb.Heawood.VanKampen.exists_join_bound
/-- info: 'TopComb.Heawood.VanKampen.exists_join_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.exists_join_bound

#check @TopComb.Heawood.VanKampen.one_le_of_join
/-- info: 'TopComb.Heawood.VanKampen.one_le_of_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.one_le_of_join

#check @TopComb.Heawood.VanKampen.join_bound_of_boundary
/-- info: 'TopComb.Heawood.VanKampen.join_bound_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.join_bound_of_boundary

#check @TopComb.Heawood.VanKampen.join_bound_of_almostEmbedding
/-- info: 'TopComb.Heawood.VanKampen.join_bound_of_almostEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.join_bound_of_almostEmbedding

#check @TopComb.Heawood.VanKampen.octahedral_of_manifold
/-- info: 'TopComb.Heawood.VanKampen.octahedral_of_manifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.octahedral_of_manifold

#check @TopComb.Heawood.VanKampen.rank_cycleForm_le
/-- info: 'TopComb.Heawood.VanKampen.rank_cycleForm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.rank_cycleForm_le

#check @TopComb.Heawood.VanKampen.cycleForm_parity
/-- info: 'TopComb.Heawood.VanKampen.cycleForm_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.cycleForm_parity

#check @TopComb.Heawood.VanKampen.cycleForm_eq_zero
/-- info: 'TopComb.Heawood.VanKampen.cycleForm_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.cycleForm_eq_zero

#check @TopComb.EquivariantDiagonal.vanKampen_eq_gram
/-- info: 'TopComb.EquivariantDiagonal.vanKampen_eq_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.vanKampen_eq_gram

#check @TopComb.Heawood.rank_conicForm
/-- info: 'TopComb.Heawood.rank_conicForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.rank_conicForm

#check @TopComb.Heawood.subsingleton_redHom_of_weaklyConic
/-- info: 'TopComb.Heawood.subsingleton_redHom_of_weaklyConic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.subsingleton_redHom_of_weaklyConic

#check @TopComb.Heawood.conic_embedding_bound
/-- info: 'TopComb.Heawood.conic_embedding_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.conic_embedding_bound

#check @TopComb.Heawood.exists_conic_embedding_bound
/-- info: 'TopComb.Heawood.exists_conic_embedding_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.exists_conic_embedding_bound

#check @TopComb.Heawood.exists_skeleton_bounds
/-- info: 'TopComb.Heawood.exists_skeleton_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.exists_skeleton_bounds

#check @TopComb.Heawood.exists_radon_bounds
/-- info: 'TopComb.Heawood.exists_radon_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.exists_radon_bounds

#check @TopComb.Heawood.exists_radon_bounds_homology
/-- info: 'TopComb.Heawood.exists_radon_bounds_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.exists_radon_bounds_homology

#check @TopComb.Heawood.random_clique_embedding_bound
/-- info: 'TopComb.Heawood.random_clique_embedding_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.random_clique_embedding_bound

#check @TopComb.Heawood.random_linialMeshulam_embedding_bound
/-- info: 'TopComb.Heawood.random_linialMeshulam_embedding_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.random_linialMeshulam_embedding_bound

#check @TopComb.Heawood.Main.admissible_rank_bound
/-- info: 'TopComb.Heawood.Main.admissible_rank_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Main.admissible_rank_bound

#check @TopComb.Heawood.Main.admissible_rank_large
/-- info: 'TopComb.Heawood.Main.admissible_rank_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Main.admissible_rank_large

#check @TopComb.PartialMatrix.LabeledPartialMatrix.generic_rank_le
/-- info: 'TopComb.PartialMatrix.LabeledPartialMatrix.generic_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.LabeledPartialMatrix.generic_rank_le

#check @TopComb.PartialMatrix.LabeledPartialMatrix.exists_completion_generic
/-- info: 'TopComb.PartialMatrix.LabeledPartialMatrix.exists_completion_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.LabeledPartialMatrix.exists_completion_generic

#check @TopComb.PartialMatrix.LabeledPartialMatrix.rectangle_bounds
/-- info: 'TopComb.PartialMatrix.LabeledPartialMatrix.rectangle_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.LabeledPartialMatrix.rectangle_bounds

#check @TopComb.PartialMatrix.LabeledPartialMatrix.rectangle_bounds_infinite
/-- info: 'TopComb.PartialMatrix.LabeledPartialMatrix.rectangle_bounds_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.LabeledPartialMatrix.rectangle_bounds_infinite

#check @TopComb.PartialMatrix.exists_quotient_four
/-- info: 'TopComb.PartialMatrix.exists_quotient_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.exists_quotient_four

#check @TopComb.DenseBipartite.EulerGenus.radonFree_sqrt_bound_eulerGenus
/-- info: 'TopComb.DenseBipartite.EulerGenus.radonFree_sqrt_bound_eulerGenus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseBipartite.EulerGenus.radonFree_sqrt_bound_eulerGenus

#check @TopComb.SurfaceRadon.radonFree_dense_almostEmbedding_of_le
/-- info: 'TopComb.SurfaceRadon.radonFree_dense_almostEmbedding_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SurfaceRadon.radonFree_dense_almostEmbedding_of_le

#check @TopComb.DenseBipartite.dense_bipartite_extract
/-- info: 'TopComb.DenseBipartite.dense_bipartite_extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseBipartite.dense_bipartite_extract

#check @TopComb.DenseBipartite.Rank.dense_cycle_rank_of_gram
/-- info: 'TopComb.DenseBipartite.Rank.dense_cycle_rank_of_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseBipartite.Rank.dense_cycle_rank_of_gram

#check @TopComb.KuehnelBounds.choose_le_middle_of_skeleton
/-- info: 'TopComb.KuehnelBounds.choose_le_middle_of_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KuehnelBounds.choose_le_middle_of_skeleton
