import TopComb.Tverberg.Constraints.Partition
import TopComb.Tverberg.Constraints.Basic
import TopComb.Tverberg.Constraints.Unavoidable
import TopComb.Tverberg.Constraints.Distance
import TopComb.Tverberg.Constraints.Method
import TopComb.Tverberg.Constraints.Colored
import TopComb.Tverberg.Constraints.Dimensions
import TopComb.Tverberg.Constraints.Affine
import TopComb.Tverberg.Constraints.Projection
import TopComb.Tverberg.Constraints.JWise
import TopComb.Tverberg.Constraints.Sarkaria
import TopComb.Tverberg.Constraints.ColorMass
import TopComb.Tverberg.Constraints.Barycentric
import TopComb.Tverberg.Constraints.Crosspolytope
import TopComb.Tverberg.Constraints.FaceInclusion
import TopComb.Tverberg.Constraints.BMZ
import TopComb.Tverberg.Constraints.BMZMixed
import TopComb.Tverberg.Constraints.BMZDimensions

/-! Shared proof audit. Generic BMZ deduction lemmas retain their interface argument;
the proved BMZ theorem and unconditional public interface are audited in ColoredTverberg.lean. -/

#check TopComb.exists_tvPartition

/-- info: 'TopComb.exists_tvPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_tvPartition

#check TopComb.exists_tvPartition_constraints

/-- info: 'TopComb.exists_tvPartition_constraints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_tvPartition_constraints

#check TopComb.tvUnavoidable_cxAtMost

/-- info: 'TopComb.tvUnavoidable_cxAtMost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.tvUnavoidable_cxAtMost

#check TopComb.tvUnavoidable_cxNonuniform

/-- info: 'TopComb.tvUnavoidable_cxNonuniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.tvUnavoidable_cxNonuniform

#check TopComb.supports_mem_unavoidable_of_equal_infDist

/-- info: 'TopComb.supports_mem_unavoidable_of_equal_infDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.supports_mem_unavoidable_of_equal_infDist

#check TopComb.exists_tvPartition_mem_unavoidable

/-- info: 'TopComb.exists_tvPartition_mem_unavoidable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_tvPartition_mem_unavoidable

#check TopComb.exists_rainbow_tvPartition

/-- info: 'TopComb.exists_rainbow_tvPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_rainbow_tvPartition

#check TopComb.topPrescribableAt_dimension_bound

/-- info: 'TopComb.topPrescribableAt_dimension_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.topPrescribableAt_dimension_bound

#check TopComb.exists_tvPartition_nonuniform

/-- info: 'TopComb.exists_tvPartition_nonuniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_tvPartition_nonuniform

#check TopComb.exists_sharp_radon_faces

/-- info: 'TopComb.exists_sharp_radon_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_sharp_radon_faces

#check TopComb.affine_tverberg

/-- info: 'TopComb.affine_tverberg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.affine_tverberg

#check TopComb.affine_equal_constraints

/-- info: 'TopComb.affine_equal_constraints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.affine_equal_constraints

#check TopComb.jWise_join_image

/-- info: 'TopComb.jWise_join_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.jWise_join_image

#check TopComb.exists_jwise_tverberg

/-- info: 'TopComb.exists_jwise_tverberg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_jwise_tverberg

#check TopComb.exists_jwise_affine_tverberg

/-- info: 'TopComb.exists_jwise_affine_tverberg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_jwise_affine_tverberg

#check TopComb.exists_jwise_dimension_bound

/-- info: 'TopComb.exists_jwise_dimension_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_jwise_dimension_bound

-- Sarkaria's configuration: the bound for j-wise disjoint faces of dimension < d is necessary.
#check TopComb.exists_sarkaria_config

/-- info: 'TopComb.exists_sarkaria_config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_sarkaria_config

#check TopComb.exists_sarkaria_config_two

/-- info: 'TopComb.exists_sarkaria_config_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_sarkaria_config_two

#check TopComb.supports_rainbow_of_equal_colorMass

/-- info: 'TopComb.supports_rainbow_of_equal_colorMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.supports_rainbow_of_equal_colorMass

#check TopComb.exists_equal_barycentric

/-- info: 'TopComb.exists_equal_barycentric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_equal_barycentric

#check TopComb.exists_affine_equal_barycentric

/-- info: 'TopComb.exists_affine_equal_barycentric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_affine_equal_barycentric

#check TopComb.sum_abs_pos

/-- info: 'TopComb.sum_abs_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.sum_abs_pos

#check TopComb.borsuk_ulam_crosspolytope

/-- info: 'TopComb.borsuk_ulam_crosspolytope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.borsuk_ulam_crosspolytope

#check TopComb.BMZStatement.equal_constraints

/-- info: 'TopComb.BMZStatement.equal_constraints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BMZStatement.equal_constraints

#check TopComb.BMZStatement.mixed_of_bounded

/-- info: 'TopComb.BMZStatement.mixed_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BMZStatement.mixed_of_bounded

#check TopComb.BMZStatement.mixed

/-- info: 'TopComb.BMZStatement.mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BMZStatement.mixed

#check TopComb.exists_bmz_dimension_bound

/-- info: 'TopComb.exists_bmz_dimension_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_bmz_dimension_bound
