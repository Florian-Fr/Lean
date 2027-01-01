import TopComb.SimplicialResistance.InverseGram
import TopComb.SimplicialResistance.TreeProbability

/-! # Resistance metrics and weighted trees, arXiv:2511.10749v2, §§8 and 10 -/

#check TopComb.SimplicialResistance.chainDist_eq_sqrt
/-- info: 'TopComb.SimplicialResistance.chainDist_eq_sqrt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.chainDist_eq_sqrt

#check TopComb.SimplicialResistance.chainDist_pseudo
/-- info: 'TopComb.SimplicialResistance.chainDist_pseudo' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.chainDist_pseudo

#check TopComb.SimplicialResistance.chainDist_eq_zero
/-- info: 'TopComb.SimplicialResistance.chainDist_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.chainDist_eq_zero

#check TopComb.SimplicialResistance.chainDist_metric_iff
/-- info: 'TopComb.SimplicialResistance.chainDist_metric_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.chainDist_metric_iff

#check TopComb.SimplicialResistance.boundaryForm_eq
/-- info: 'TopComb.SimplicialResistance.boundaryForm_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.boundaryForm_eq

#check TopComb.SimplicialResistance.extendedDist_of_boundary
/-- info: 'TopComb.SimplicialResistance.extendedDist_of_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.extendedDist_of_boundary

#check TopComb.SimplicialResistance.boundaryDist_sq
/-- info: 'TopComb.SimplicialResistance.boundaryDist_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.boundaryDist_sq

#check TopComb.SimplicialResistance.boundaryDist_metric
/-- info: 'TopComb.SimplicialResistance.boundaryDist_metric' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.boundaryDist_metric

#check TopComb.SimplicialResistance.metrics_chains
/-- info: 'TopComb.SimplicialResistance.metrics_chains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.metrics_chains

#check TopComb.SimplicialResistance.RowConditions.lower_bound
/-- info: 'TopComb.SimplicialResistance.RowConditions.lower_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.RowConditions.lower_bound

#check TopComb.SimplicialResistance.nonobtuse_of_inverse_gram
/-- info: 'TopComb.SimplicialResistance.nonobtuse_of_inverse_gram' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.nonobtuse_of_inverse_gram

#check TopComb.SimplicialResistance.squared_metric
/-- info: 'TopComb.SimplicialResistance.squared_metric' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.squared_metric

#check TopComb.SimplicialResistance.squared_metric_chains
/-- info: 'TopComb.SimplicialResistance.squared_metric_chains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.squared_metric_chains

#check TopComb.SimplicialResistance.treeWeight_pos
/-- info: 'TopComb.SimplicialResistance.treeWeight_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.treeWeight_pos

#check TopComb.SimplicialResistance.weightedTrees_pos
/-- info: 'TopComb.SimplicialResistance.weightedTrees_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.weightedTrees_pos

#check TopComb.SimplicialResistance.Root.det_reduced
/-- info: 'TopComb.SimplicialResistance.Root.det_reduced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.Root.det_reduced

#check TopComb.SimplicialResistance.Root.sum_reduced
/-- info: 'TopComb.SimplicialResistance.Root.sum_reduced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.Root.sum_reduced

#check TopComb.SimplicialResistance.first_coeff
/-- info: 'TopComb.SimplicialResistance.first_coeff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.first_coeff

#check TopComb.SimplicialResistance.Root.rank_le
/-- info: 'TopComb.SimplicialResistance.Root.rank_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.Root.rank_le

#check TopComb.SimplicialResistance.upMatrix_reindex
/-- info: 'TopComb.SimplicialResistance.upMatrix_reindex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.upMatrix_reindex

#check TopComb.SimplicialResistance.det_scaledReduced
/-- info: 'TopComb.SimplicialResistance.det_scaledReduced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.det_scaledReduced

#check TopComb.SimplicialResistance.sum_scaled_minors
/-- info: 'TopComb.SimplicialResistance.sum_scaled_minors' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.sum_scaled_minors

#check TopComb.SimplicialResistance.Root.coeff_tree
/-- info: 'TopComb.SimplicialResistance.Root.coeff_tree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.Root.coeff_tree

#check TopComb.SimplicialResistance.weighted_matrix_tree
/-- info: 'TopComb.SimplicialResistance.weighted_matrix_tree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.weighted_matrix_tree

#check TopComb.SimplicialResistance.resistance_column
/-- info: 'TopComb.SimplicialResistance.resistance_column' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.resistance_column

#check TopComb.SimplicialResistance.Root.ker_cutBoundary
/-- info: 'TopComb.SimplicialResistance.Root.ker_cutBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.Root.ker_cutBoundary

#check TopComb.SimplicialResistance.Root.reduced_resistance
/-- info: 'TopComb.SimplicialResistance.Root.reduced_resistance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.Root.reduced_resistance

#check TopComb.SimplicialResistance.Root.containing_eq
/-- info: 'TopComb.SimplicialResistance.Root.containing_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.Root.containing_eq

#check TopComb.SimplicialResistance.tree_ratio
/-- info: 'TopComb.SimplicialResistance.tree_ratio' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.tree_ratio

#check TopComb.SimplicialResistance.tree_distribution
/-- info: 'TopComb.SimplicialResistance.tree_distribution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.tree_distribution

#check TopComb.SimplicialResistance.inclusion_probability
/-- info: 'TopComb.SimplicialResistance.inclusion_probability' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.inclusion_probability
