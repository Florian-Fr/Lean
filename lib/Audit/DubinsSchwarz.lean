import TopComb.Discontinuity.DubinsSchwarz

/-! # Axiom audit of the library: the theorem of Dubins and Schwarz

Checks that the results listed here depend on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. Run with `lake env lean -DwarningAsError=true Audit/DubinsSchwarz.lean`. -/

-- Lemma 1: small subsets of the sphere have the origin outside their convex hull.
#check TopComb.zero_notMem_convexHull_image_sphere

/--
info: 'TopComb.zero_notMem_convexHull_image_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zero_notMem_convexHull_image_sphere

-- Theorem 1, lower bound.
#check TopComb.simplexChord_le_modDisc_ball

/--
info: 'TopComb.simplexChord_le_modDisc_ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexChord_le_modDisc_ball

-- Theorem 1, attainment, by a function that is the identity on the boundary.
#check TopComb.exists_ball_fixing_boundary_modDisc_eq

/--
info: 'TopComb.exists_ball_fixing_boundary_modDisc_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_ball_fixing_boundary_modDisc_eq

-- Corollary 3 and Scholium 1: odd functions between consecutive spheres.
#check TopComb.simplexChord_le_modDisc_sphere

/--
info: 'TopComb.simplexChord_le_modDisc_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexChord_le_modDisc_sphere

#check TopComb.exists_odd_sphere_modDisc_eq

/--
info: 'TopComb.exists_odd_sphere_modDisc_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_odd_sphere_modDisc_eq

-- Corollary 7: extensions of maps without continuous extension; lower bound and attainment.
#check TopComb.simplexChord_le_modDisc_of_not_extendable

/--
info: 'TopComb.simplexChord_le_modDisc_of_not_extendable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexChord_le_modDisc_of_not_extendable

#check TopComb.exists_extension_modDisc_le

/--
info: 'TopComb.exists_extension_modDisc_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_modDisc_le

-- The topological part of Corollary 4.
#check TopComb.exists_pos_le_modDisc_of_fixing

/--
info: 'TopComb.exists_pos_le_modDisc_of_fixing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pos_le_modDisc_of_fixing
