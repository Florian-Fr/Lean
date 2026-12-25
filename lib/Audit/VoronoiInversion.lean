import TopComb.Arrangement.VoronoiInversion

/-! # Axiom audit: Voronoi diagrams from convex hulls

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/VoronoiInversion.lean`.

Source: K. Q. Brown, *Voronoi diagrams from convex hulls*, Inform. Process. Lett. 9 (1979). -/

#check TopComb.inner_inversionNormal_sub_one
#check TopComb.one_lt_inner_iff
#check TopComb.inner_eq_one_iff
#check TopComb.exists_inversionNormal_eq
#check TopComb.inversionNormal_injective
#check TopComb.nearestSites_iff_exists_supporting
#check TopComb.farthestSites_iff_exists_supporting
#check TopComb.isExposed_convexHull_inversion_nearest
#check TopComb.isExposed_convexHull_inversion_farthest
#check TopComb.existsUnique_center_iff_existsUnique_normal

/-- info: 'TopComb.inner_inversionNormal_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.inner_inversionNormal_sub_one

/-- info: 'TopComb.one_lt_inner_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.one_lt_inner_iff

/-- info: 'TopComb.inner_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.inner_eq_one_iff

/-- info: 'TopComb.exists_inversionNormal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_inversionNormal_eq

/-- info: 'TopComb.inversionNormal_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.inversionNormal_injective

/-- info: 'TopComb.nearestSites_iff_exists_supporting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.nearestSites_iff_exists_supporting

/-- info: 'TopComb.farthestSites_iff_exists_supporting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.farthestSites_iff_exists_supporting

/-- info: 'TopComb.isExposed_convexHull_inversion_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isExposed_convexHull_inversion_nearest

/-- info: 'TopComb.isExposed_convexHull_inversion_farthest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isExposed_convexHull_inversion_farthest

/-- info: 'TopComb.existsUnique_center_iff_existsUnique_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.existsUnique_center_iff_existsUnique_normal
