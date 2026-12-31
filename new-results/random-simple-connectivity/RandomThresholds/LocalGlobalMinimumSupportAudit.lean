import RandomThresholds.LocalGlobalMinimalSupport
import RandomThresholds.LocalGlobalProtectedFreeEdge
import RandomThresholds.LocalGlobalSeparatedSupport
import RandomThresholds.LocalGlobalMinimumComponents
import RandomThresholds.LocalGlobalCompressState
import RandomThresholds.LocalGlobalComponentCount

import RandomThresholds.LocalGlobalPureComponentGeometry

namespace RandomThresholds

/-- info: 'RandomThresholds.Pruning.exists_minimalNullState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.exists_minimalNullState

/-- info: 'RandomThresholds.Pruning.NullSupportingState.erase_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.NullSupportingState.erase_face

/-- info: 'RandomThresholds.Pruning.MinimalNullState.rational_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.MinimalNullState.rational_free

/-- info: 'RandomThresholds.TriComplex.FreePair.lift_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TriComplex.FreePair.lift_null

/-- info: 'RandomThresholds.Pruning.MinimalNullState.freePair_used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.MinimalNullState.freePair_used

/-- info: 'RandomThresholds.Pruning.separatedMorphism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.separatedMorphism

/-- info: 'RandomThresholds.Pruning.separated_null_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.separated_null_support

/-- info: 'RandomThresholds.Pruning.MinimalNullState.separated_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.MinimalNullState.separated_full

/-- info: 'RandomThresholds.Pruning.MinimalNullState.graphEdge_used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.MinimalNullState.graphEdge_used

/-- info: 'RandomThresholds.Pruning.MinimalNullState.pureComponent_used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.MinimalNullState.pureComponent_used

/-- info: 'RandomThresholds.Pruning.NullSupportingState.compress_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.NullSupportingState.compress_card

/-- info: 'RandomThresholds.Pruning.flattenCompressedWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.flattenCompressedWord

/-- info: 'RandomThresholds.Pruning.localShortWordCompression_of_minimum_edge_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.localShortWordCompression_of_minimum_edge_bound

/-- info: 'RandomThresholds.Pruning.localShortWordCompression_of_component_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.localShortWordCompression_of_component_bounds

/-- info: 'RandomThresholds.Pruning.MinimalNullState.graphOnly_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.MinimalNullState.graphOnly_count

/-- info: 'RandomThresholds.Pruning.MinimalNullState.componentUsed_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.MinimalNullState.componentUsed_pos

/-- info: 'RandomThresholds.Pruning.MinimalNullState.degree_le_one_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.MinimalNullState.degree_le_one_count

/-- info: 'RandomThresholds.Pruning.MinimalNullState.edge_card_of_component_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.MinimalNullState.edge_card_of_component_bounds

/-- info: 'RandomThresholds.Pruning.pureSupport_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.pureSupport_dual

/-- info: 'RandomThresholds.Pruning.pureSupport_normalizedChi_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.pureSupport_normalizedChi_le_one

/-- info: 'RandomThresholds.Pruning.pureSupport_edge_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.pureSupport_edge_card

/-- info: 'RandomThresholds.Pruning.MinimalNullState.pureSupport_freeEdges_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruning.MinimalNullState.pureSupport_freeEdges_count

end RandomThresholds
