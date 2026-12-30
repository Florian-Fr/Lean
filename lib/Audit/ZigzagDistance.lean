import TopComb.ZigzagDistance.LevelSets
import TopComb.ZigzagDistance.Slices
import TopComb.ZigzagDistance.Canonical

/-! # Local and global distances for zigzag persistence -/

#check TopComb.ZigzagDistance.Point.diagonal_midpoint
/-- info: 'TopComb.ZigzagDistance.Point.diagonal_midpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Point.diagonal_midpoint

#check TopComb.ZigzagDistance.Point.short_iff
/-- info: 'TopComb.ZigzagDistance.Point.short_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Point.short_iff

#check TopComb.ZigzagDistance.Point.close_iff
/-- info: 'TopComb.ZigzagDistance.Point.close_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Point.close_iff

#check TopComb.ZigzagDistance.Point.project_cost
/-- info: 'TopComb.ZigzagDistance.Point.project_cost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Point.project_cost

#check TopComb.ZigzagDistance.Point.project_diagonal
/-- info: 'TopComb.ZigzagDistance.Point.project_diagonal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Point.project_diagonal

#check TopComb.ZigzagDistance.Point.bar_project
/-- info: 'TopComb.ZigzagDistance.Point.bar_project' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Point.bar_project

#check TopComb.ZigzagDistance.close_cut
/-- info: 'TopComb.ZigzagDistance.close_cut' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.close_cut

#check TopComb.ZigzagDistance.survives
/-- info: 'TopComb.ZigzagDistance.survives' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.survives

#check TopComb.ZigzagDistance.matching_cut
/-- info: 'TopComb.ZigzagDistance.matching_cut' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.matching_cut

#check TopComb.ZigzagDistance.bottleneck_cut
/-- info: 'TopComb.ZigzagDistance.bottleneck_cut' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.bottleneck_cut

#check TopComb.ZigzagDistance.distance_project
/-- info: 'TopComb.ZigzagDistance.distance_project' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.distance_project

#check TopComb.ZigzagDistance.Route.summand
/-- info: 'TopComb.ZigzagDistance.Route.summand' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Route.summand

#check TopComb.ZigzagDistance.Axis.decomposition
/-- info: 'TopComb.ZigzagDistance.Axis.decomposition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Axis.decomposition

#check TopComb.ZigzagDistance.Axis.exists_barcode
/-- info: 'TopComb.ZigzagDistance.Axis.exists_barcode' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Axis.exists_barcode

#check TopComb.ZigzagDistance.trace_project
/-- info: 'TopComb.ZigzagDistance.trace_project' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.trace_project

#check TopComb.ZigzagDistance.pullback
/-- info: 'TopComb.ZigzagDistance.pullback' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.pullback

#check TopComb.ZigzagDistance.restricted
/-- info: 'TopComb.ZigzagDistance.restricted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.restricted

#check TopComb.ZigzagDistance.restrict_diagrams
/-- info: 'TopComb.ZigzagDistance.restrict_diagrams' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.restrict_diagrams

#check TopComb.ZigzagDistance.zigzag_distance
/-- info: 'TopComb.ZigzagDistance.zigzag_distance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.zigzag_distance

#check TopComb.ZigzagDistance.topological_restriction
/-- info: 'TopComb.ZigzagDistance.topological_restriction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.topological_restriction

#check TopComb.ZigzagDistance.topological_distance
/-- info: 'TopComb.ZigzagDistance.topological_distance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.topological_distance

#check TopComb.ZigzagDistance.Band.axis
/-- info: 'TopComb.ZigzagDistance.Band.axis' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Band.axis

#check TopComb.ZigzagDistance.Band.slab_even
/-- info: 'TopComb.ZigzagDistance.Band.slab_even' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Band.slab_even

#check TopComb.ZigzagDistance.Band.slab_odd
/-- info: 'TopComb.ZigzagDistance.Band.slab_odd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Band.slab_odd

#check TopComb.ZigzagDistance.level_distance
/-- info: 'TopComb.ZigzagDistance.level_distance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.level_distance

#check TopComb.ZigzagDistance.nested
/-- info: 'TopComb.ZigzagDistance.nested' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.nested

#check TopComb.ZigzagDistance.distortion_le_global
/-- info: 'TopComb.ZigzagDistance.distortion_le_global' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.distortion_le_global

#check TopComb.ZigzagDistance.distortion_mono
/-- info: 'TopComb.ZigzagDistance.distortion_mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.distortion_mono

#check TopComb.ZigzagDistance.Height.interleaving
/-- info: 'TopComb.ZigzagDistance.Height.interleaving' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Height.interleaving

#check TopComb.ZigzagDistance.Extended.matching
/-- info: 'TopComb.ZigzagDistance.Extended.matching' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Extended.matching

#check TopComb.ZigzagDistance.Point.fold_cost
/-- info: 'TopComb.ZigzagDistance.Point.fold_cost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Point.fold_cost

#check TopComb.ZigzagDistance.Point.fold_diagonal
/-- info: 'TopComb.ZigzagDistance.Point.fold_diagonal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Point.fold_diagonal

#check TopComb.ZigzagDistance.matching_of_cost
/-- info: 'TopComb.ZigzagDistance.matching_of_cost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.matching_of_cost

#check TopComb.ZigzagDistance.distance_fold_le
/-- info: 'TopComb.ZigzagDistance.distance_fold_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.distance_fold_le

#check TopComb.ZigzagDistance.Extended.stable_local
/-- info: 'TopComb.ZigzagDistance.Extended.stable_local' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Extended.stable_local

#check TopComb.ZigzagDistance.basepoint_distance
/-- info: 'TopComb.ZigzagDistance.basepoint_distance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.basepoint_distance

#check TopComb.ZigzagDistance.local_distortion
/-- info: 'TopComb.ZigzagDistance.local_distortion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.local_distortion

#check TopComb.ZigzagDistance.Slice.section_connected
/-- info: 'TopComb.ZigzagDistance.Slice.section_connected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Slice.section_connected

#check TopComb.ZigzagDistance.Slice.localDecomposition
/-- info: 'TopComb.ZigzagDistance.Slice.localDecomposition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Slice.localDecomposition

#check TopComb.ZigzagDistance.Slice.line_distance
/-- info: 'TopComb.ZigzagDistance.Slice.line_distance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Slice.line_distance

#check TopComb.ZigzagDistance.localMatching_le
/-- info: 'TopComb.ZigzagDistance.localMatching_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.localMatching_le

#check TopComb.ZigzagDistance.Point.ends_cost
/-- info: 'TopComb.ZigzagDistance.Point.ends_cost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Point.ends_cost

#check TopComb.ZigzagDistance.Point.ends_diagonal
/-- info: 'TopComb.ZigzagDistance.Point.ends_diagonal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Point.ends_diagonal

#check TopComb.ZigzagDistance.Height.outside
/-- info: 'TopComb.ZigzagDistance.Height.outside' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Height.outside

#check TopComb.ZigzagDistance.Height.support
/-- info: 'TopComb.ZigzagDistance.Height.support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Height.support

#check TopComb.ZigzagDistance.Height.stable
/-- info: 'TopComb.ZigzagDistance.Height.stable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.Height.stable

#check TopComb.ZigzagDistance.canonical_basepoint_distance
/-- info: 'TopComb.ZigzagDistance.canonical_basepoint_distance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.canonical_basepoint_distance

#check TopComb.ZigzagDistance.canonical_distortion
/-- info: 'TopComb.ZigzagDistance.canonical_distortion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.canonical_distortion

#check TopComb.ZigzagDistance.localMatching_given
/-- info: 'TopComb.ZigzagDistance.localMatching_given' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.localMatching_given

#check TopComb.ZigzagDistance.canonical_distance
/-- info: 'TopComb.ZigzagDistance.canonical_distance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZigzagDistance.canonical_distance
