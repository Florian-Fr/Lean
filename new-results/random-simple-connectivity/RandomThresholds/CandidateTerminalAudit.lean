import RandomThresholds.LocalAtlasCode
import RandomThresholds.ActualSeamLabels
import RandomThresholds.FlagSeamAtlas
import RandomThresholds.ModelLiteralAtlases
import RandomThresholds.ActualInternalCounts
import RandomThresholds.ActualCandidateAtlas
import RandomThresholds.GlobalCandidateBins
import RandomThresholds.ActualCandidateBins
import RandomThresholds.CandidateBinProbability
import RandomThresholds.CandidateCoverage
import RandomThresholds.ActualCandidateTerminal

set_option autoImplicit false

/-- info: 'RandomThresholds.ExactLabeling.decode_distinctLabels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.ExactLabeling.decode_distinctLabels

/-- info: 'RandomThresholds.ExactLabeling.distinctLabels_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.ExactLabeling.distinctLabels_image

/-- info: 'RandomThresholds.MarkedSheetAtlas.localCode_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.MarkedSheetAtlas.localCode_decode

/-- info: 'RandomThresholds.OrdinarySheetAtlas.localCode_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.OrdinarySheetAtlas.localCode_decode

/-- info: 'RandomThresholds.localMarkedAtlas_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.localMarkedAtlas_count

/-- info: 'RandomThresholds.localOrdinaryAtlas_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.localOrdinaryAtlas_count

/-- info: 'RandomThresholds.TriComplex.normalizedActualLabel_face_corner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.TriComplex.normalizedActualLabel_face_corner

/-- info: 'RandomThresholds.TriComplex.normalizedActualLabel_face_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.TriComplex.normalizedActualLabel_face_set

/-- info: 'RandomThresholds.TriComplex.normalizedActualLabel_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.TriComplex.normalizedActualLabel_range

/-- info: 'RandomThresholds.lm_seam_face_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lm_seam_face_test

/-- info: 'RandomThresholds.lm_crossing_endpoint_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lm_crossing_endpoint_pair

/-- info: 'RandomThresholds.lm_crossing_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lm_crossing_simple

/-- info: 'RandomThresholds.lm_seam_nonboundary_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lm_seam_nonboundary_simple

/-- info: 'RandomThresholds.flagMismatchSeams_coherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.flagMismatchSeams_coherent

/-- info: 'RandomThresholds.flagMismatchSeams_uncut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.flagMismatchSeams_uncut

/-- info: 'RandomThresholds.flagLiftFaceTest_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.flagLiftFaceTest_inj

/-- info: 'RandomThresholds.flag_seam_face_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.flag_seam_face_test

/-- info: 'RandomThresholds.flagRoleEndpoint_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.flagRoleEndpoint_pair

/-- info: 'RandomThresholds.flagRole_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.flagRole_simple

/-- info: 'RandomThresholds.flag_seam_rep_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.flag_seam_rep_proj

/-- info: 'RandomThresholds.flag_seam_nonboundary_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.flag_seam_nonboundary_simple

/-- info: 'RandomThresholds.flag_seam_mismatch_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.flag_seam_mismatch_charge

/-- info: 'RandomThresholds.flag_seam_label_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.flag_seam_label_range

/-- info: 'RandomThresholds.flag_literal_atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.flag_literal_atlas

/-- info: 'RandomThresholds.lm_seam_label_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lm_seam_label_range

/-- info: 'RandomThresholds.lm_literal_atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lm_literal_atlas

/-- info: 'RandomThresholds.flag_internal_test_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.flag_internal_test_count

/-- info: 'RandomThresholds.lm_internal_test_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lm_internal_test_count

/-- info: 'RandomThresholds.child_card_le_of_touched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.child_card_le_of_touched

/-- info: 'RandomThresholds.flagTopEligible_arity_le_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.flagTopEligible_arity_le_labels

/-- info: 'RandomThresholds.lmTopEligible_arity_le_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lmTopEligible_arity_le_labels

/-- info: 'RandomThresholds.allocatedGlobalAtlasLabels_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.allocatedGlobalAtlasLabels_card

/-- info: 'RandomThresholds.allocatedGlobalAtlas_reconstruction_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.allocatedGlobalAtlas_reconstruction_exact

/-- info: 'RandomThresholds.flag_candidate_allocated_atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.flag_candidate_allocated_atlas

/-- info: 'RandomThresholds.lm_candidate_allocated_atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lm_candidate_allocated_atlas

/-- info: 'RandomThresholds.flag_candidate_allocated_atlas_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.flag_candidate_allocated_atlas_bounded

/-- info: 'RandomThresholds.lm_candidate_allocated_atlas_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lm_candidate_allocated_atlas_bounded

/-- info: 'RandomThresholds.globalCandidateBin_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.globalCandidateBin_count

/-- info: 'RandomThresholds.mem_globalCandidateFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.mem_globalCandidateFamily

/-- info: 'RandomThresholds.globalCandidateFamily_properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.globalCandidateFamily_properties

/-- info: 'RandomThresholds.globalCandidateFamily_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.globalCandidateFamily_count

/-- info: 'RandomThresholds.flag_candidate_mem_actual_bin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.flag_candidate_mem_actual_bin

/-- info: 'RandomThresholds.lm_candidate_mem_actual_bin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lm_candidate_mem_actual_bin

/-- info: 'RandomThresholds.flag_candidate_mem_actual_bin_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.flag_candidate_mem_actual_bin_bounded

/-- info: 'RandomThresholds.lm_candidate_mem_actual_bin_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lm_candidate_mem_actual_bin_bounded

/-- info: 'RandomThresholds.globalCandidateFamily_count_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.globalCandidateFamily_count_uniform

/-- info: 'RandomThresholds.lmDecodedCandidate_tests_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lmDecodedCandidate_tests_card

/-- info: 'RandomThresholds.lmDecodedCandidate_tests_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lmDecodedCandidate_tests_valid

/-- info: 'RandomThresholds.actual_candidate_bin_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.actual_candidate_bin_mass

/-- info: 'RandomThresholds.actual_candidate_bin_oversized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.actual_candidate_bin_oversized

/-- info: 'RandomThresholds.mem_taggedCandidateFamily_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.mem_taggedCandidateFamily_iff

/-- info: 'RandomThresholds.mergeUnion_card_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.mergeUnion_card_le_mul

/-- info: 'RandomThresholds.flagMergerObstruction_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.flagMergerObstruction_card_le

/-- info: 'RandomThresholds.lmMergerObstruction_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lmMergerObstruction_card_le

/-- info: 'RandomThresholds.flag_small_bin_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.flag_small_bin_coverage

/-- info: 'RandomThresholds.lm_small_bin_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lm_small_bin_coverage

/-- info: 'RandomThresholds.combinedCandidate_card_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.combinedCandidate_card_ge_two

/-- info: 'RandomThresholds.flag_large_bin_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.flag_large_bin_coverage

/-- info: 'RandomThresholds.lm_large_bin_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lm_large_bin_coverage

/-- info: 'RandomThresholds.tagged_test_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.tagged_test_union

/-- info: 'RandomThresholds.flag_terminal_of_bounded_atlases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.flag_terminal_of_bounded_atlases

/-- info: 'RandomThresholds.lm_terminal_of_bounded_atlases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RandomThresholds.lm_terminal_of_bounded_atlases

