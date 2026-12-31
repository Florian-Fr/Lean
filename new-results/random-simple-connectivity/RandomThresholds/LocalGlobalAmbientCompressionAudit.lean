import RandomThresholds.LocalGlobalMinimumBridge
import RandomThresholds.LocalGlobalPureComponentLabels
import RandomThresholds.LocalGlobalCompressionAssembly
import RandomThresholds.LocalGlobalAmbientPureSupport
import RandomThresholds.LocalGlobalAmbientCompression

namespace RandomThresholds

/-- info: 'RandomThresholds.Pruning.MinimalNullState.toMinimumNullState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.MinimalNullState.toMinimumNullState

/-- info: 'RandomThresholds.Pruning.pureSupportLabels_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.pureSupportLabels_card

/-- info: 'RandomThresholds.Pruning.pureSupportEdges_le_flag_sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.pureSupportEdges_le_flag_sparse

/-- info: 'RandomThresholds.Pruning.pureSupportEdges_le_lm_sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.pureSupportEdges_le_lm_sparse

/-- info: 'RandomThresholds.Pruning.pureSupportEdges_of_label_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.pureSupportEdges_of_label_bound

/-- info: 'RandomThresholds.Pruning.localShortWordCompression_flag_of_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.localShortWordCompression_flag_of_labels

/-- info: 'RandomThresholds.Pruning.localShortWordCompression_lm_of_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.localShortWordCompression_lm_of_labels

/-- info: 'RandomThresholds.TriComplex.chartSupportRelabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TriComplex.chartSupportRelabel

/-- info: 'RandomThresholds.TriComplex.chart_selective_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TriComplex.chart_selective_density

/-- info: 'RandomThresholds.Pruning.ambientPureSupport_chi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.ambientPureSupport_chi

/-- info: 'RandomThresholds.Pruning.ambientPureSupport_free_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.ambientPureSupport_free_count

/-- info: 'RandomThresholds.Pruning.localMinimumLabelBound_lm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.localMinimumLabelBound_lm

/-- info: 'RandomThresholds.Pruning.localMinimumLabelBound_flag_whole_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.localMinimumLabelBound_flag_whole_word

/-- info: 'RandomThresholds.Pruning.localShortWordCompression_lm_of_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.localShortWordCompression_lm_of_ambient

/-- info: 'RandomThresholds.Pruning.localShortWordCompression_flag_of_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.localShortWordCompression_flag_of_ambient

end RandomThresholds
