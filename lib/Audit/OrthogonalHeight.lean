import TopComb.OddMaps.SimplexHullsExamples

/-! # Axiom audit of the library: heights of the orthogonal groups and convex hulls
of images of simplices under odd maps

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/OrthogonalHeight.lean`. -/

#check TopComb.ProjectionBundle.HasRank.pullRing_sphere_injective
/-- info: 'TopComb.ProjectionBundle.HasRank.pullRing_sphere_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.pullRing_sphere_injective

#check TopComb.ProjectionBundle.HasRank.sw_diff_span
/-- info: 'TopComb.ProjectionBundle.HasRank.sw_diff_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.sw_diff_span

#check TopComb.ProjectionBundle.HasRank.exists_orthonormal_sections
/-- info: 'TopComb.ProjectionBundle.HasRank.exists_orthonormal_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.exists_orthonormal_sections

#check TopComb.ht_antipodalO
/-- info: 'TopComb.ht_antipodalO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ht_antipodalO

#check TopComb.ht_antipodalSO
/-- info: 'TopComb.ht_antipodalSO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ht_antipodalSO

#check TopComb.Z2.heightGE_antipodalO
/-- info: 'TopComb.Z2.heightGE_antipodalO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.heightGE_antipodalO

#check TopComb.Z2.heightLE_antipodalO
/-- info: 'TopComb.Z2.heightLE_antipodalO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.heightLE_antipodalO

#check TopComb.Z2.heightGE_antipodalSO
/-- info: 'TopComb.Z2.heightGE_antipodalSO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.heightGE_antipodalSO

#check TopComb.OddMaps.exists_zero_of_involution
/-- info: 'TopComb.OddMaps.exists_zero_of_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_zero_of_involution

#check TopComb.OddMaps.exists_zero_mem_convexHull_of_involution
/-- info: 'TopComb.OddMaps.exists_zero_mem_convexHull_of_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_zero_mem_convexHull_of_involution

#check TopComb.OddMaps.exists_zero_hull_of_le_two_pow
/-- info: 'TopComb.OddMaps.exists_zero_hull_of_le_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_zero_hull_of_le_two_pow

#check TopComb.OddMaps.exists_rotation_zero_mem_convexHull
/-- info: 'TopComb.OddMaps.exists_rotation_zero_mem_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_rotation_zero_mem_convexHull

#check TopComb.OddMaps.exists_odd_map_avoiding_zero_of_diam_lt
/-- info: 'TopComb.OddMaps.exists_odd_map_avoiding_zero_of_diam_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_odd_map_avoiding_zero_of_diam_lt

#check TopComb.OddMaps.exists_signs_of_finrank_lt
/-- info: 'TopComb.OddMaps.exists_signs_of_finrank_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_signs_of_finrank_lt

#check TopComb.OddMaps.exists_points_zero_mem_convexHull
/-- info: 'TopComb.OddMaps.exists_points_zero_mem_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_points_zero_mem_convexHull

#check TopComb.OddMaps.exists_diagonal_rotation_zero_mem_convexHull
/-- info: 'TopComb.OddMaps.exists_diagonal_rotation_zero_mem_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_diagonal_rotation_zero_mem_convexHull

#check TopComb.OddMaps.inner_eq_of_neg_inv_le_inner
/-- info: 'TopComb.OddMaps.inner_eq_of_neg_inv_le_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.inner_eq_of_neg_inv_le_inner

#check TopComb.OddMaps.exists_odd_map_avoiding_zero_of_diam_le
/-- info: 'TopComb.OddMaps.exists_odd_map_avoiding_zero_of_diam_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_odd_map_avoiding_zero_of_diam_le
