module

import TopComb.Expansion.Overview

/-! Coboundary expansion and topological overlap: the comparison with cohomology and edge expansion,
the examples of expanders, Gromov's overlap theorem for maps to `ℝ^d`, and the threshold for the
cohomology of the random complexes of Linial and Meshulam.
Each `#print axioms` is guarded to list at most Lean's three standard axioms. -/

#check @TopComb.Expansion.isExpanding_iff
/--
info: 'TopComb.Expansion.isExpanding_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.isExpanding_iff

#check @TopComb.Expansion.exists_isExpanding_iff
/--
info: 'TopComb.Expansion.exists_isExpanding_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.exists_isExpanding_iff

#check @TopComb.Expansion.expansionConst_pos_iff
/--
info: 'TopComb.Expansion.expansionConst_pos_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.expansionConst_pos_iff

#check @TopComb.Expansion.cohomologyVanishes_iff_hZero
/--
info: 'TopComb.Expansion.cohomologyVanishes_iff_hZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.cohomologyVanishes_iff_hZero

#check @TopComb.Expansion.isExpanding_one_iff
/--
info: 'TopComb.Expansion.isExpanding_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.isExpanding_one_iff

#check @TopComb.Expansion.expansionConst_one
/--
info: 'TopComb.Expansion.expansionConst_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.expansionConst_one

#check @TopComb.Expansion.isExpanding_of_contractions
/--
info: 'TopComb.Expansion.isExpanding_of_contractions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.isExpanding_of_contractions

#check @TopComb.Expansion.isExpanding_complete
/--
info: 'TopComb.Expansion.isExpanding_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.isExpanding_complete

#check @TopComb.Expansion.isExpanding_complete_normalized
/--
info: 'TopComb.Expansion.isExpanding_complete_normalized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.isExpanding_complete_normalized

#check @TopComb.Expansion.isCofilling_complete_normalized
/--
info: 'TopComb.Expansion.isCofilling_complete_normalized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.isCofilling_complete_normalized

#check @TopComb.Expansion.isExpanding_skeleton
/--
info: 'TopComb.Expansion.isExpanding_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.isExpanding_skeleton

#check @TopComb.Expansion.isExpanding_of_acyclicCarriers
/--
info: 'TopComb.Expansion.isExpanding_of_acyclicCarriers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.isExpanding_of_acyclicCarriers

#check @TopComb.Expansion.isExpanding_matroid
/--
info: 'TopComb.Expansion.isExpanding_matroid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.isExpanding_matroid

#check @TopComb.Expansion.isExpanding_linearIndepOn
/--
info: 'TopComb.Expansion.isExpanding_linearIndepOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.isExpanding_linearIndepOn

#check @TopComb.Expansion.isExpanding_of_transitive
/--
info: 'TopComb.Expansion.isExpanding_of_transitive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.isExpanding_of_transitive

#check @TopComb.Expansion.isExpanding_multipartite
/--
info: 'TopComb.Expansion.isExpanding_multipartite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.isExpanding_multipartite

#check @TopComb.Expansion.isExpanding_octahedral
/--
info: 'TopComb.Expansion.isExpanding_octahedral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.isExpanding_octahedral

#check @TopComb.Expansion.isExpanding_building
/--
info: 'TopComb.Expansion.isExpanding_building' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.isExpanding_building

#check @TopComb.Expansion.isExpanding_bruhatDecomposition
/--
info: 'TopComb.Expansion.isExpanding_bruhatDecomposition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.isExpanding_bruhatDecomposition

#check @TopComb.Expansion.IsExpanding.of_equiv
/--
info: 'TopComb.Expansion.IsExpanding.of_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.IsExpanding.of_equiv

#check @TopComb.Expansion.isExpanding_glBuilding
/--
info: 'TopComb.Expansion.isExpanding_glBuilding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.isExpanding_glBuilding

#check @TopComb.Expansion.exists_fine_chainMap
/--
info: 'TopComb.Expansion.exists_fine_chainMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.exists_fine_chainMap

#check @TopComb.Expansion.exists_point_norm_gt
/--
info: 'TopComb.Expansion.exists_point_norm_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.exists_point_norm_gt

#check @TopComb.Expansion.topological_overlap
/--
info: 'TopComb.Expansion.topological_overlap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.topological_overlap

#check @TopComb.Expansion.exists_point_fraction_gt
/--
info: 'TopComb.Expansion.exists_point_fraction_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.exists_point_fraction_gt

#check @TopComb.Expansion.topological_first_selection
/--
info: 'TopComb.Expansion.topological_first_selection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.topological_first_selection

#check @TopComb.Expansion.overlap_of_isExpanding_cx
/--
info: 'TopComb.Expansion.overlap_of_isExpanding_cx' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.overlap_of_isExpanding_cx

#check @TopComb.Expansion.overlap_of_isExpanding
/--
info: 'TopComb.Expansion.overlap_of_isExpanding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.overlap_of_isExpanding

#check @TopComb.Expansion.overlap_of_acyclicCarriers
/--
info: 'TopComb.Expansion.overlap_of_acyclicCarriers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.overlap_of_acyclicCarriers

#check @TopComb.Expansion.overlap_building
/--
info: 'TopComb.Expansion.overlap_building' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.overlap_building

#check @TopComb.Expansion.overlap_flags
/--
info: 'TopComb.Expansion.overlap_flags' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.overlap_flags

#check @TopComb.Expansion.exists_real_not_vanishes_le
/--
info: 'TopComb.Expansion.exists_real_not_vanishes_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.exists_real_not_vanishes_le

#check @TopComb.Expansion.tendsto_real_vanishes
/--
info: 'TopComb.Expansion.tendsto_real_vanishes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.tendsto_real_vanishes

#check @TopComb.Expansion.tendsto_real_vanishes_zero
/--
info: 'TopComb.Expansion.tendsto_real_vanishes_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.tendsto_real_vanishes_zero

#check @TopComb.Expansion.homological_connectivity_threshold
/--
info: 'TopComb.Expansion.homological_connectivity_threshold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.homological_connectivity_threshold

#check @TopComb.Expansion.homological_connectivity_threshold_homology
/--
info: 'TopComb.Expansion.homological_connectivity_threshold_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.homological_connectivity_threshold_homology

#check @TopComb.Expansion.isExpanding_octahedron
/--
info: 'TopComb.Expansion.isExpanding_octahedron' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.isExpanding_octahedron

#check @TopComb.Expansion.isExpanding_projectivePlane
/--
info: 'TopComb.Expansion.isExpanding_projectivePlane' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.isExpanding_projectivePlane

#check @TopComb.Expansion.exists_point_in_many_triangles
/--
info: 'TopComb.Expansion.exists_point_in_many_triangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.exists_point_in_many_triangles
