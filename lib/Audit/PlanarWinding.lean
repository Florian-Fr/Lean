import TopComb.Planar.JordanIndex

/-! # Axiom audit for winding numbers of continuous planar paths -/

#check TopComb.Planar.angleIncrement_square
/--
info: 'TopComb.Planar.angleIncrement_square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.angleIncrement_square

#check TopComb.Planar.angleIncrement_of_disjoint_paths
/--
info: 'TopComb.Planar.angleIncrement_of_disjoint_paths' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.angleIncrement_of_disjoint_paths

#check TopComb.Planar.IsSimpleLoop.isJordanCurve
/--
info: 'TopComb.Planar.IsSimpleLoop.isJordanCurve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsSimpleLoop.isJordanCurve

#check TopComb.Planar.IsSimpleLoop.isUnit_winding_of_mem_filledHull
/--
info: 'TopComb.Planar.IsSimpleLoop.isUnit_winding_of_mem_filledHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsSimpleLoop.isUnit_winding_of_mem_filledHull

#check TopComb.Planar.IsSimpleLoop.winding_eq_zero_of_notMem_filledHull
/--
info: 'TopComb.Planar.IsSimpleLoop.winding_eq_zero_of_notMem_filledHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsSimpleLoop.winding_eq_zero_of_notMem_filledHull

#check TopComb.Planar.IsSimpleLoop.winding_odd_iff
/--
info: 'TopComb.Planar.IsSimpleLoop.winding_odd_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsSimpleLoop.winding_odd_iff
