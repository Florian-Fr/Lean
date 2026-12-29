import TopComb.Discrepancy.Defs
import TopComb.Discrepancy.HalfSpaceGrid
import TopComb.Discrepancy.Multicolor
import TopComb.Discrepancy.PartialColoring
import TopComb.Discrepancy.Chaining
import TopComb.Discrepancy.Rounding
import TopComb.Discrepancy.Layers
import TopComb.VCDimension.CleanTracesDefs
import TopComb.VCDimension.CleanTraces
import TopComb.VCDimension.ComplementClosed
import TopComb.VCDimension.Natarajan
import TopComb.VCDimension.Profiles
import TopComb.TolerantTverberg.Hyperplanes.Defs
import TopComb.TolerantTverberg.Hyperplanes.Retraction
import TopComb.TolerantTverberg.Hyperplanes.Map
import TopComb.TolerantTverberg.Hyperplanes.Main
import TopComb.TolerantTverberg.Sharp.Defs
import TopComb.TolerantTverberg.Sharp.LineCase
import TopComb.TolerantTverberg.Sharp.LowerBound
import TopComb.TolerantTverberg.Sharp.Coincidence
import TopComb.TolerantTverberg.Sharp.Clean
import TopComb.TolerantTverberg.Sharp.Corners
import TopComb.TolerantTverberg.Sharp.Grid
import TopComb.TolerantTverberg.Sharp.Packets
import TopComb.TolerantTverberg.Sharp.Replication
import TopComb.TolerantTverberg.Sharp.Profiles
import TopComb.TolerantTverberg.Sharp.ProfileBound
import TopComb.TolerantTverberg.Sharp.PacketScales
import TopComb.TolerantTverberg.Sharp.GoodPackets
import TopComb.TolerantTverberg.Sharp.FullPacking
import TopComb.TolerantTverberg.Sharp.WitnessFamilies
import TopComb.TolerantTverberg.Sharp.Main
import TopComb.TolerantTverberg.Sharp.MarkedNets
import TopComb.TolerantTverberg.Sharp.ColorShifts
import TopComb.TolerantTverberg.Sharp.PermutationLists
import TopComb.TolerantTverberg.Sharp.ColorColumns

/-! # Axiom audit: sharp bounds for Tverberg partitions with tolerance

Theorem 1.3, Corollary 1.4, Lemmas 3.2 and 3.3, Section 4.3, Section 5, Section 6 and Appendix C of
M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206.
-/

#check @TopComb.TolerantTverberg.exists_topNumber_bounds
/--
info: 'TopComb.TolerantTverberg.exists_topNumber_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_topNumber_bounds

#check @TopComb.TolerantTverberg.exists_forall_isTolerant_of_lt_sub_rpow
/--
info: 'TopComb.TolerantTverberg.exists_forall_isTolerant_of_lt_sub_rpow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_forall_isTolerant_of_lt_sub_rpow

#check @TopComb.TolerantTverberg.exists_topNumber_le_mul_add_rpow
/--
info: 'TopComb.TolerantTverberg.exists_topNumber_le_mul_add_rpow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_topNumber_le_mul_add_rpow

#check @TopComb.TolerantTverberg.exists_mul_add_rpow_le_topNumber
/--
info: 'TopComb.TolerantTverberg.exists_mul_add_rpow_le_topNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_mul_add_rpow_le_topNumber

#check @TopComb.TolerantTverberg.exists_linear_forall_not_isTolerant
/--
info: 'TopComb.TolerantTverberg.exists_linear_forall_not_isTolerant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_linear_forall_not_isTolerant

#check @TopComb.TolerantTverberg.topNumber_line_le
/--
info: 'TopComb.TolerantTverberg.topNumber_line_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.topNumber_line_le

#check @TopComb.TolerantTverberg.exists_forall_isTolerant_line
/--
info: 'TopComb.TolerantTverberg.exists_forall_isTolerant_line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_forall_isTolerant_line

#check @TopComb.TolerantTverberg.hypNumber_le_topNumber
/--
info: 'TopComb.TolerantTverberg.hypNumber_le_topNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.hypNumber_le_topNumber

#check @TopComb.TolerantTverberg.exists_hypNumber_le
/--
info: 'TopComb.TolerantTverberg.exists_hypNumber_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_hypNumber_le

#check @TopComb.TolerantTverberg.exists_partition_hyperplanes_iff
/--
info: 'TopComb.TolerantTverberg.exists_partition_hyperplanes_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_partition_hyperplanes_iff

#check @TopComb.TolerantTverberg.mul_le_hypNumber
/--
info: 'TopComb.TolerantTverberg.mul_le_hypNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.mul_le_hypNumber

#check @TopComb.TolerantTverberg.exists_continuous_retraction_regressionHull
/--
info: 'TopComb.TolerantTverberg.exists_continuous_retraction_regressionHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_continuous_retraction_regressionHull

#check @TopComb.TolerantTverberg.exists_continuous_forall_image_face_subset_regressionHull
/--
info: 'TopComb.TolerantTverberg.exists_continuous_forall_image_face_subset_regressionHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_continuous_forall_image_face_subset_regressionHull

#check @TopComb.TolerantTverberg.exists_packingCond_color_fibers
/--
info: 'TopComb.TolerantTverberg.exists_packingCond_color_fibers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_packingCond_color_fibers

#check @TopComb.TolerantTverberg.exists_maximal_witnesses
/--
info: 'TopComb.TolerantTverberg.exists_maximal_witnesses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_maximal_witnesses

#check @TopComb.TolerantTverberg.exists_forall_isTolerant_of_finitely_many_maps
/--
info: 'TopComb.TolerantTverberg.exists_forall_isTolerant_of_finitely_many_maps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_forall_isTolerant_of_finitely_many_maps

#check @TopComb.TolerantTverberg.exists_coincidence_shared_coordinates
/--
info: 'TopComb.TolerantTverberg.exists_coincidence_shared_coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_coincidence_shared_coordinates

#check @TopComb.TolerantTverberg.not_isClean_of_disjoint_faces
/--
info: 'TopComb.TolerantTverberg.not_isClean_of_disjoint_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.not_isClean_of_disjoint_faces

#check @TopComb.TolerantTverberg.not_isClean_of_faces
/--
info: 'TopComb.TolerantTverberg.not_isClean_of_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.not_isClean_of_faces

#check @TopComb.TolerantTverberg.card_packet_traces_le
/--
info: 'TopComb.TolerantTverberg.card_packet_traces_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.card_packet_traces_le

#check @TopComb.TolerantTverberg.card_cleanTraces_packets_le
/--
info: 'TopComb.TolerantTverberg.card_cleanTraces_packets_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.card_cleanTraces_packets_le

#check @TopComb.TolerantTverberg.partialVC_packets
/--
info: 'TopComb.TolerantTverberg.partialVC_packets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.partialVC_packets

#check @TopComb.TolerantTverberg.card_restrictions_le
/--
info: 'TopComb.TolerantTverberg.card_restrictions_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.card_restrictions_le

#check @TopComb.TolerantTverberg.card_site_traces_le
/--
info: 'TopComb.TolerantTverberg.card_site_traces_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.card_site_traces_le

#check @TopComb.TolerantTverberg.exists_two_small_corners
/--
info: 'TopComb.TolerantTverberg.exists_two_small_corners' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_two_small_corners

#check @TopComb.TolerantTverberg.exists_not_isClean_grid
/--
info: 'TopComb.TolerantTverberg.exists_not_isClean_grid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_not_isClean_grid

#check @TopComb.TolerantTverberg.pow_sum_deviating_le
/--
info: 'TopComb.TolerantTverberg.pow_sum_deviating_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.pow_sum_deviating_le

#check @TopComb.TolerantTverberg.exists_sum_card_profiles_le
/--
info: 'TopComb.TolerantTverberg.exists_sum_card_profiles_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_sum_card_profiles_le

#check @TopComb.TolerantTverberg.exists_partialVC_vertices
/--
info: 'TopComb.TolerantTverberg.exists_partialVC_vertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_partialVC_vertices

#check @TopComb.TolerantTverberg.exists_disjoint_packets
/--
info: 'TopComb.TolerantTverberg.exists_disjoint_packets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_disjoint_packets

#check @TopComb.TolerantTverberg.exists_packets
/--
info: 'TopComb.TolerantTverberg.exists_packets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_packets

#check @TopComb.TolerantTverberg.exists_layered_of_card_cleanTraces_le
/--
info: 'TopComb.TolerantTverberg.exists_layered_of_card_cleanTraces_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_layered_of_card_cleanTraces_le

#check @TopComb.TolerantTverberg.exists_forall_deleteLabels_notMem_of_card_cleanTraces_le
/--
info: 'TopComb.TolerantTverberg.exists_forall_deleteLabels_notMem_of_card_cleanTraces_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_forall_deleteLabels_notMem_of_card_cleanTraces_le

#check @TopComb.TolerantTverberg.exists_forall_colorNumber_bounds
/--
info: 'TopComb.TolerantTverberg.exists_forall_colorNumber_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_forall_colorNumber_bounds

#check @TopComb.TolerantTverberg.exists_forall_exists_perm_colorPoint_eq_rpow
/--
info: 'TopComb.TolerantTverberg.exists_forall_exists_perm_colorPoint_eq_rpow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_forall_exists_perm_colorPoint_eq_rpow

#check @TopComb.TolerantTverberg.exists_forall_exists_perm_class_deletion_rpow
/--
info: 'TopComb.TolerantTverberg.exists_forall_exists_perm_class_deletion_rpow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_forall_exists_perm_class_deletion_rpow

#check @TopComb.Discrepancy.exists_partialColoring
/--
info: 'TopComb.Discrepancy.exists_partialColoring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discrepancy.exists_partialColoring

#check @TopComb.Discrepancy.exists_partialColoring_of_packing
/--
info: 'TopComb.Discrepancy.exists_partialColoring_of_packing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discrepancy.exists_partialColoring_of_packing

#check @TopComb.Discrepancy.exists_const_coloring_abs_sum_sub_le
/--
info: 'TopComb.Discrepancy.exists_const_coloring_abs_sum_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discrepancy.exists_const_coloring_abs_sum_sub_le

#check @TopComb.Discrepancy.exists_rounding_of_packingCond
/--
info: 'TopComb.Discrepancy.exists_rounding_of_packingCond' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discrepancy.exists_rounding_of_packingCond

#check @TopComb.Discrepancy.exists_layers
/--
info: 'TopComb.Discrepancy.exists_layers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discrepancy.exists_layers

#check @TopComb.Discrepancy.exists_forall_le_card_hits_add_card_realizes
/--
info: 'TopComb.Discrepancy.exists_forall_le_card_hits_add_card_realizes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discrepancy.exists_forall_le_card_hits_add_card_realizes

#check @TopComb.Discrepancy.exists_halfSpace_sum_sq_le
/--
info: 'TopComb.Discrepancy.exists_halfSpace_sum_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Discrepancy.exists_halfSpace_sum_sq_le

#check @TopComb.VCDimension.half_card_le_sum_card_cleanTraces
/--
info: 'TopComb.VCDimension.half_card_le_sum_card_cleanTraces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.half_card_le_sum_card_cleanTraces

#check @TopComb.VCDimension.card_cleanTraces_le_pow
/--
info: 'TopComb.VCDimension.card_cleanTraces_le_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.card_cleanTraces_le_pow

#check @TopComb.VCDimension.exists_partialVC
/--
info: 'TopComb.VCDimension.exists_partialVC' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.exists_partialVC

#check @TopComb.VCDimension.exists_card_le_mul_inv_pow
/--
info: 'TopComb.VCDimension.exists_card_le_mul_inv_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.exists_card_le_mul_inv_pow

#check @TopComb.VCDimension.exists_card_le_mul_div_pow
/--
info: 'TopComb.VCDimension.exists_card_le_mul_div_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.exists_card_le_mul_div_pow

#check @TopComb.VCDimension.card_le_of_two_small_corners
/--
info: 'TopComb.VCDimension.card_le_of_two_small_corners' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.card_le_of_two_small_corners

#check @TopComb.VCDimension.card_le_two_mul_sum_choose_of_vcDim_union_compls
/--
info: 'TopComb.VCDimension.card_le_two_mul_sum_choose_of_vcDim_union_compls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.card_le_two_mul_sum_choose_of_vcDim_union_compls

#check @TopComb.VCDimension.card_le_sum_choose_mul_choose_two_pow
/--
info: 'TopComb.VCDimension.card_le_sum_choose_mul_choose_two_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.card_le_sum_choose_mul_choose_two_pow
