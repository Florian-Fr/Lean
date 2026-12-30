module

import TopComb.Heawood.Rank.Main
import TopComb.PartialMatrix.QuotientFour

/-! The rank bound for admissible forms and octahedral matrices, generic completions of matrices
with disjointness patterns, and the smallest rank of a completion of a partial matrix with labels.
-/

/--
info: 'TopComb.Heawood.GenericCompletion.rank_completion_from_expansion'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.GenericCompletion.rank_completion_from_expansion

/--
info: 'TopComb.Heawood.GenericCompletion.rank_completion_of_swaps'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.GenericCompletion.rank_completion_of_swaps

/--
info: 'TopComb.Heawood.GenericCompletion.generic_rank_completion'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.GenericCompletion.generic_rank_completion

/--
info: 'TopComb.Heawood.GenericCompletion.square_rank_map'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.GenericCompletion.square_rank_map

/--
info: 'TopComb.Heawood.GenericCompletion.genericField_char_two'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.GenericCompletion.genericField_char_two

/--
info: 'TopComb.Heawood.rank_weighted_le'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.rank_weighted_le

/--
info: 'TopComb.Heawood.rank_restriction_codimension'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.rank_restriction_codimension

/--
info: 'TopComb.Heawood.rank_blockDiagonal'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.rank_blockDiagonal

/--
info: 'TopComb.Heawood.power_codimension_le'
depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.power_codimension_le

/--
info: 'TopComb.Heawood.rank_recurrence_bound_exact'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.rank_recurrence_bound_exact

/--
info: 'TopComb.Heawood.rank_recurrence_large'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.rank_recurrence_large

/--
info: 'TopComb.Heawood.rank_block_step'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.rank_block_step

/--
info: 'TopComb.Heawood.rank_inductive_step'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.rank_inductive_step

/--
info: 'TopComb.Heawood.rank_offdiag_lower'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.rank_offdiag_lower

/--
info: 'TopComb.Heawood.Geometric.pairVec_additive'
depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Geometric.pairVec_additive

/--
info: 'TopComb.Heawood.Geometric.local_decomposition'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Geometric.local_decomposition

/--
info: 'TopComb.Heawood.Geometric.independent_hasDecomp'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Geometric.independent_hasDecomp

/--
info: 'TopComb.Heawood.Geometric.independent_deletedDecomp'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Geometric.independent_deletedDecomp

/--
info: 'TopComb.Heawood.Geometric.additive_basis'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Geometric.additive_basis

/--
info: 'TopComb.Heawood.Geometric.based_eval'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Geometric.based_eval

/--
info: 'TopComb.Heawood.Geometric.based_unique'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Geometric.based_unique

/--
info: 'TopComb.Heawood.Geometric.based_rank'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Geometric.based_rank

/--
info: 'TopComb.Heawood.Geometric.gram_rank'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Geometric.gram_rank

/--
info: 'TopComb.Heawood.Geometric.diagForm_localInd'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Geometric.diagForm_localInd

/--
info: 'TopComb.Heawood.Geometric.disjoint_test_annihilates_diag'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Geometric.disjoint_test_annihilates_diag

/--
info: 'TopComb.Heawood.Geometric.symSum_zero_of_eq_mem'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Geometric.symSum_zero_of_eq_mem

/--
info: 'TopComb.Heawood.Geometric.symSum_zero_of_eq_outside'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Geometric.symSum_zero_of_eq_outside

/--
info: 'TopComb.Heawood.Geometric.based_symSum_productC'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Geometric.based_symSum_productC

/--
info: 'TopComb.Heawood.Geometric.deletedDecomp_annihilation'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Geometric.deletedDecomp_annihilation

/--
info: 'TopComb.Heawood.Geometric.deletedDecomp_independent'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Geometric.deletedDecomp_independent

/--
info: 'TopComb.Heawood.Geometric.productIndependentOn_hasDecomp'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Geometric.productIndependentOn_hasDecomp

/--
info: 'TopComb.Heawood.Geometric.octahedron_translation'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Geometric.octahedron_translation

/--
info: 'TopComb.Heawood.Geometric.octahedron_gram_translation'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Geometric.octahedron_gram_translation

/--
info: 'TopComb.Heawood.Geometric.local_overlap_parity'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Geometric.local_overlap_parity

/--
info: 'TopComb.Heawood.Geometric.ds_ordered_pair_parity'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Geometric.ds_ordered_pair_parity

/--
info: 'TopComb.Heawood.LowerExtraction.local_independence'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.LowerExtraction.local_independence

/--
info: 'TopComb.Heawood.LowerExtraction.symSum_kill'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.LowerExtraction.symSum_kill

/--
info: 'TopComb.Heawood.LowerExtraction.lower_full_sym'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.LowerExtraction.lower_full_sym

/--
info: 'TopComb.Heawood.LowerExtraction.lower_half_sym'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.LowerExtraction.lower_half_sym

/--
info: 'TopComb.Heawood.LowerExtraction.lower_independent'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.LowerExtraction.lower_independent

/--
info: 'TopComb.Heawood.LowerExtraction.lower_completed'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.LowerExtraction.lower_completed

/--
info: 'TopComb.Heawood.AmbientLift.tensorT_full_rank'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.AmbientLift.tensorT_full_rank

/--
info: 'TopComb.Heawood.AmbientLift.restrict_liftLower'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.AmbientLift.restrict_liftLower

/--
info: 'TopComb.Heawood.AmbientLift.restrict_ambientAssemble'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.AmbientLift.restrict_ambientAssemble

/--
info: 'TopComb.Heawood.AmbientLift.restrict_ambientLift'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.AmbientLift.restrict_ambientLift

/--
info: 'TopComb.Heawood.AmbientLift.weighted_isolation'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.AmbientLift.weighted_isolation

/--
info: 'TopComb.Heawood.AmbientLift.weighted_blockDiagonal'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.AmbientLift.weighted_blockDiagonal

/--
info: 'TopComb.Heawood.AmbientLift.ambient_supported_decomposition'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.AmbientLift.ambient_supported_decomposition

/--
info: 'TopComb.Heawood.AmbientLift.restrict_supported_decomposition'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.AmbientLift.restrict_supported_decomposition

/--
info: 'TopComb.Heawood.AmbientLift.tensorT_map'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.AmbientLift.tensorT_map

/--
info: 'TopComb.Heawood.AmbientLift.liftLower_map'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.AmbientLift.liftLower_map

/--
info: 'TopComb.Heawood.Main.step_data'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Main.step_data

/--
info: 'TopComb.Heawood.Main.rank_bound_from_step'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Main.rank_bound_from_step

/--
info: 'TopComb.Heawood.Main.admissible_rank_bound'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Main.admissible_rank_bound

/--
info: 'TopComb.Heawood.Main.admissible_rank_large'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Main.admissible_rank_large

/--
info: 'TopComb.Heawood.Main.octahedron_rank_bound'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Main.octahedron_rank_bound

/--
info: 'TopComb.Heawood.Main.octahedron_gram_large'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.Main.octahedron_gram_large

/--
info: 'TopComb.DisjointRank.resultant_expansion'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.resultant_expansion

/--
info: 'TopComb.DisjointRank.feature_card'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.feature_card

/--
info: 'TopComb.DisjointRank.exists_coeff_extract'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.exists_coeff_extract

/--
info: 'TopComb.DisjointRank.exists_top_extract'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.exists_top_extract

/--
info: 'TopComb.DisjointRank.exists_resultant_extract'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.exists_resultant_extract

/--
info: 'TopComb.DisjointRank.rowField_independent'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.rowField_independent

/--
info: 'TopComb.DisjointRank.rank_completion_from_expansion'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.rank_completion_from_expansion

/--
info: 'TopComb.DisjointRank.subset_resultant_completion'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.subset_resultant_completion

/--
info: 'TopComb.DisjointRank.rank_add_le'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.rank_add_le

/--
info: 'TopComb.DisjointRank.rank_sum_le'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.rank_sum_le

/--
info: 'TopComb.DisjointRank.rank_hadamard_expansion'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.rank_hadamard_expansion

/--
info: 'TopComb.DisjointRank.masked_rank_le_of_completion'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.masked_rank_le_of_completion

/--
info: 'TopComb.DisjointRank.genericVar_independent'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.genericVar_independent

/--
info: 'TopComb.DisjointRank.subset_resultant_completion_generic'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.subset_resultant_completion_generic

/--
info: 'TopComb.DisjointRank.square_rank_map'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.square_rank_map

/--
info: 'TopComb.DisjointRank.rank_map'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.rank_map

/--
info: 'TopComb.DisjointRank.generic_mask_rank_map'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.generic_mask_rank_map

/--
info: 'TopComb.DisjointRank.generic_mask_rank_le_of_any_completion'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.generic_mask_rank_le_of_any_completion

/--
info: 'TopComb.DisjointRank.Multiplicity.exists_coeff_mult'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.Multiplicity.exists_coeff_mult

/--
info: 'TopComb.DisjointRank.Multiplicity.shift_finSucc'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.Multiplicity.shift_finSucc

/--
info: 'TopComb.DisjointRank.Multiplicity.tailExtract_taylor'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.Multiplicity.tailExtract_taylor

/--
info: 'TopComb.DisjointRank.Multiplicity.fiber_mult_sum_le'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.Multiplicity.fiber_mult_sum_le

/--
info: 'TopComb.DisjointRank.Multiplicity.grid_mult_sum_le'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.Multiplicity.grid_mult_sum_le

/--
info: 'TopComb.DisjointRank.Multiplicity.vanishesBelow_mul'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.Multiplicity.vanishesBelow_mul

/--
info: 'TopComb.DisjointRank.Multiplicity.det_vanishesBelow'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.Multiplicity.det_vanishesBelow

/--
info: 'TopComb.DisjointRank.Multiplicity.rank_defect_le_mult'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.Multiplicity.rank_defect_le_mult

/--
info: 'TopComb.DisjointRank.Multiplicity.det_totalDegree_le'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.Multiplicity.det_totalDegree_le

/--
info: 'TopComb.DisjointRank.Multiplicity.exists_rank_minor'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.Multiplicity.exists_rank_minor

/--
info: 'TopComb.DisjointRank.Multiplicity.eval_rank_le_generic'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.Multiplicity.eval_rank_le_generic

/--
info: 'TopComb.DisjointRank.Multiplicity.grid_rank_deficiency_sum_le'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.Multiplicity.grid_rank_deficiency_sum_le

/--
info: 'TopComb.DisjointRank.Multiplicity.exists_grid_half_rank'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.Multiplicity.exists_grid_half_rank

/--
info: 'TopComb.DisjointRank.rank_pad_restrict_le'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.rank_pad_restrict_le

/--
info: 'TopComb.DisjointRank.rank_type_blocks_le'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.rank_type_blocks_le

/--
info: 'TopComb.DisjointRank.rectangleBound_of_extension'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.rectangleBound_of_extension

/--
info: 'TopComb.DisjointRank.rectangleBound_arbitrary_index'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.rectangleBound_arbitrary_index

/--
info: 'TopComb.DisjointRank.specialized_mask_rank_le'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.specialized_mask_rank_le

/--
info: 'TopComb.DisjointRank.polynomialMasked_degree'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.polynomialMasked_degree

/--
info: 'TopComb.DisjointRank.bounded_generic_rank_with_grid'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.bounded_generic_rank_with_grid

/--
info: 'TopComb.DisjointRank.bounded_generic_rank_fin'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.bounded_generic_rank_fin

/--
info: 'TopComb.DisjointRank.generic_mask_rank_rename'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.generic_mask_rank_rename

/--
info: 'TopComb.DisjointRank.bounded_generic_rank'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.bounded_generic_rank

/--
info: 'TopComb.DisjointRank.bounded_disjoint_completion'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.bounded_disjoint_completion

/--
info: 'TopComb.DisjointRank.rectangle_lower_of_any_completion'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.rectangle_lower_of_any_completion

/--
info: 'TopComb.DisjointRank.exists_nonzero_eval'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.exists_nonzero_eval

/--
info: 'TopComb.DisjointRank.specialize_rational_completion'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.specialize_rational_completion

/--
info: 'TopComb.DisjointRank.bounded_disjoint_completion_infinite'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.bounded_disjoint_completion_infinite

/--
info: 'TopComb.DisjointRank.symmetrize_completion'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DisjointRank.symmetrize_completion

/--
info: 'TopComb.PartialMatrix.sum_multiplicity_le'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.sum_multiplicity_le

/--
info: 'TopComb.PartialMatrix.prod_resultant_expansion'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.prod_resultant_expansion

/--
info: 'TopComb.PartialMatrix.exists_acyclic_graph'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.exists_acyclic_graph

/--
info: 'TopComb.PartialMatrix.card_le_minRank_edgeMatrix'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.card_le_minRank_edgeMatrix

/--
info: 'TopComb.PartialMatrix.maxRectangleRank_edgeMatrix_le'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.maxRectangleRank_edgeMatrix_le

/--
info: 'TopComb.PartialMatrix.exists_quotient_four'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.exists_quotient_four

/--
info: 'TopComb.PartialMatrix.LabeledPartialMatrix.minRank_le_rank'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.LabeledPartialMatrix.minRank_le_rank

/--
info: 'TopComb.PartialMatrix.LabeledPartialMatrix.exists_minRank'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.LabeledPartialMatrix.exists_minRank

/--
info: 'TopComb.PartialMatrix.LabeledPartialMatrix.maxRectangleRank_eq_zero'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.LabeledPartialMatrix.maxRectangleRank_eq_zero

/--
info: 'TopComb.PartialMatrix.LabeledPartialMatrix.generic_rank_le_rank'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.LabeledPartialMatrix.generic_rank_le_rank

/--
info: 'TopComb.PartialMatrix.LabeledPartialMatrix.generic_rank_le'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.LabeledPartialMatrix.generic_rank_le

/--
info: 'TopComb.PartialMatrix.LabeledPartialMatrix.exists_completion_generic'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.LabeledPartialMatrix.exists_completion_generic

/--
info: 'TopComb.PartialMatrix.LabeledPartialMatrix.exists_completion_of_independent'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.LabeledPartialMatrix.exists_completion_of_independent

/--
info: 'TopComb.PartialMatrix.LabeledPartialMatrix.exists_completion_rectangle'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.LabeledPartialMatrix.exists_completion_rectangle

/--
info: 'TopComb.PartialMatrix.LabeledPartialMatrix.rectangle_bounds'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.LabeledPartialMatrix.rectangle_bounds

/--
info: 'TopComb.PartialMatrix.LabeledPartialMatrix.rectangle_bounds_infinite'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.LabeledPartialMatrix.rectangle_bounds_infinite

/--
info: 'TopComb.PartialMatrix.LabeledPartialMatrix.random_specialization'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.LabeledPartialMatrix.random_specialization

/--
info: 'TopComb.PartialMatrix.LabeledPartialMatrix.random_estimate'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.LabeledPartialMatrix.random_estimate

/--
info: 'TopComb.PartialMatrix.LabeledPartialMatrix.expected_rank'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialMatrix.LabeledPartialMatrix.expected_rank
