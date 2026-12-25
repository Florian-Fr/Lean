module

import TopComb.TransformationGroups.ComparisonLocallyConnected.SliceCover
import TopComb.TransformationGroups.ComparisonLocallyConnected.PartitionedExtension
import TopComb.TransformationGroups.ComparisonLocallyConnected.Degree
import TopComb.TransformationGroups.ComparisonLocallyConnected.FixedSets
import TopComb.TransformationGroups.ComparisonLocallyConnected.AntipodalDegree

/-! Comparison of the degrees of equivariant maps with locally and globally connected fixed sets:
each `#print axioms` is guarded to list only Lean's three standard axioms. -/

#check @TopComb.LocallyConnectedComparison.exists_cover_small_frontier_within
/-- info: 'TopComb.LocallyConnectedComparison.exists_cover_small_frontier_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConnectedComparison.exists_cover_small_frontier_within

#check @TopComb.LocallyConnectedComparison.exists_invariant_function_zero_iff
/-- info: 'TopComb.LocallyConnectedComparison.exists_invariant_function_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConnectedComparison.exists_invariant_function_zero_iff

#check @TopComb.LocallyConnectedComparison.exists_countable_cover_small_frontier
/-- info: 'TopComb.LocallyConnectedComparison.exists_countable_cover_small_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConnectedComparison.exists_countable_cover_small_frontier

#check @TopComb.LocallyConnectedComparison.exists_equivariant_extension_union
/-- info: 'TopComb.LocallyConnectedComparison.exists_equivariant_extension_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConnectedComparison.exists_equivariant_extension_union

#check @TopComb.LocallyConnectedComparison.existsUnique_coset
/-- info: 'TopComb.LocallyConnectedComparison.existsUnique_coset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConnectedComparison.existsUnique_coset

#check @TopComb.LocallyConnectedComparison.exists_translated_map
/-- info: 'TopComb.LocallyConnectedComparison.exists_translated_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConnectedComparison.exists_translated_map

#check @TopComb.LocallyConnectedComparison.exists_map_translated_along_slices
/-- info: 'TopComb.LocallyConnectedComparison.exists_map_translated_along_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConnectedComparison.exists_map_translated_along_slices

#check @TopComb.LocallyConnectedComparison.localDegree_translate
/-- info: 'TopComb.LocallyConnectedComparison.localDegree_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConnectedComparison.localDegree_translate

#check @TopComb.LocallyConnectedComparison.localDegree_eq_sum_card_mul
/-- info: 'TopComb.LocallyConnectedComparison.localDegree_eq_sum_card_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConnectedComparison.localDegree_eq_sum_card_mul

#check @TopComb.LocallyConnectedComparison.exists_degree_sub_eq_sum_index_of_translates
/-- info: 'TopComb.LocallyConnectedComparison.exists_degree_sub_eq_sum_index_of_translates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConnectedComparison.exists_degree_sub_eq_sum_index_of_translates

#check @TopComb.LocallyConnectedComparison.exists_degree_sub_eq_sum_index
/-- info: 'TopComb.LocallyConnectedComparison.exists_degree_sub_eq_sum_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConnectedComparison.exists_degree_sub_eq_sum_index

#check @TopComb.LocallyConnectedComparison.degree_modEq_of_dvd_index
/-- info: 'TopComb.LocallyConnectedComparison.degree_modEq_of_dvd_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConnectedComparison.degree_modEq_of_dvd_index

#check @TopComb.LocallyConnectedComparison.nonempty_homeomorph_fixed
/-- info: 'TopComb.LocallyConnectedComparison.nonempty_homeomorph_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConnectedComparison.nonempty_homeomorph_fixed

#check @TopComb.LocallyConnectedComparison.hasCoveringDimLE_pointsOfType
/-- info: 'TopComb.LocallyConnectedComparison.hasCoveringDimLE_pointsOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConnectedComparison.hasCoveringDimLE_pointsOfType

#check @TopComb.LocallyConnectedComparison.exists_bound_orbitType
/-- info: 'TopComb.LocallyConnectedComparison.exists_bound_orbitType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConnectedComparison.exists_bound_orbitType

#check @TopComb.LocallyConnectedComparison.exists_equivariant_map_of_forall
/-- info: 'TopComb.LocallyConnectedComparison.exists_equivariant_map_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConnectedComparison.exists_equivariant_map_of_forall

#check @TopComb.LocallyConnectedComparison.isLocallyConnBelow_of_isENR
/-- info: 'TopComb.LocallyConnectedComparison.isLocallyConnBelow_of_isENR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConnectedComparison.isLocallyConnBelow_of_isENR

#check @TopComb.LocallyConnectedComparison.exists_degree_sub_eq_sum_index_of_forall
/-- info: 'TopComb.LocallyConnectedComparison.exists_degree_sub_eq_sum_index_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConnectedComparison.exists_degree_sub_eq_sum_index_of_forall

#check @TopComb.LocallyConnectedComparison.degree_modEq_of_forall
/-- info: 'TopComb.LocallyConnectedComparison.degree_modEq_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConnectedComparison.degree_modEq_of_forall

#check @TopComb.LocallyConnectedComparison.isCoprime_degree
/-- info: 'TopComb.LocallyConnectedComparison.isCoprime_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConnectedComparison.isCoprime_degree

#check @TopComb.LocallyConnectedComparison.degree_neg_comp
/-- info: 'TopComb.LocallyConnectedComparison.degree_neg_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConnectedComparison.degree_neg_comp

#check @TopComb.LocallyConnectedComparison.degree_antipode
/-- info: 'TopComb.LocallyConnectedComparison.degree_antipode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConnectedComparison.degree_antipode
