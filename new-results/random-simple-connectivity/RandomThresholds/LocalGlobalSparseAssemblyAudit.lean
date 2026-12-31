import RandomThresholds.LocalGlobalEntropyCutoff
import RandomThresholds.LocalGlobalLocalDensityCompression
import RandomThresholds.LocalGlobalSparseRootFill
import RandomThresholds.LocalGlobalSparseWitness
import RandomThresholds.LocalGlobalSparseAssembly
import RandomThresholds.LocalGlobalPolylogBudgets

namespace RandomThresholds

/-- info: 'RandomThresholds.smallBoundaryCut_of_size_violation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smallBoundaryCut_of_size_violation

/-- info: 'RandomThresholds.Pruning.ambientPureLabelBound_of_no_bad_bin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.ambientPureLabelBound_of_no_bad_bin

/-- info: 'RandomThresholds.Pruning.localMinimumLabelBound_lm_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.localMinimumLabelBound_lm_local

/-- info: 'RandomThresholds.Pruning.localMinimumLabelBound_flag_whole_word_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.localMinimumLabelBound_flag_whole_word_local

/-- info: 'RandomThresholds.Pruning.localShortWordCompression_lm_of_local_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.localShortWordCompression_lm_of_local_ambient

/-- info: 'RandomThresholds.Pruning.localShortWordCompression_flag_of_local_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.localShortWordCompression_flag_of_local_ambient

/-- info: 'RandomThresholds.TriComplex.minimum_supported_fill_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TriComplex.minimum_supported_fill_kernel

/-- info: 'RandomThresholds.TriComplex.minimum_supported_fill_card_le_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TriComplex.minimum_supported_fill_card_le_edges

/-- info: 'RandomThresholds.TriComplex.CellMap.smallFill_of_chart_word_edge_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TriComplex.CellMap.smallFill_of_chart_word_edge_count

/-- info: 'RandomThresholds.LocalGlobal.witnessed_null_root_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LocalGlobal.witnessed_null_root_chart

/-- info: 'RandomThresholds.LocalGlobal.witnessed_null_root_smallFill_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LocalGlobal.witnessed_null_root_smallFill_edges

/-- info: 'RandomThresholds.LocalGlobal.witnessed_root_word_nonnull_sparse_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LocalGlobal.witnessed_root_word_nonnull_sparse_edges

/-- info: 'RandomThresholds.LocalGlobal.rootSupportBound_le_coarseRangeSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LocalGlobal.rootSupportBound_le_coarseRangeSupport

/-- info: 'RandomThresholds.LocalGlobal.lm_rootSmallFill_of_local_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LocalGlobal.lm_rootSmallFill_of_local_events

/-- info: 'RandomThresholds.LocalGlobal.flag_rootSmallFill_of_local_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LocalGlobal.flag_rootSmallFill_of_local_events

/-- info: 'RandomThresholds.LocalGlobal.capRadius_cubic_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LocalGlobal.capRadius_cubic_budget

/-- info: 'RandomThresholds.LocalGlobal.flag_compression_quartic_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LocalGlobal.flag_compression_quartic_budget

/-- info: 'RandomThresholds.LocalGlobal.coarseRangeSupport_poly_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LocalGlobal.coarseRangeSupport_poly_bound

/-- info: 'RandomThresholds.LocalGlobal.eventually_actual_root_and_chart_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LocalGlobal.eventually_actual_root_and_chart_budget

end RandomThresholds
