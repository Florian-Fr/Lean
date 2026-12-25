import TopComb.Convex.OppositePoints

/-! Check the public statements and reject any axiom beyond Lean's three standard axioms. -/

#check TopComb.exists_opposite_points_setValued
#check TopComb.exists_opposite_points
#check TopComb.disjoint_toExposed_neg
#check TopComb.exists_disjoint_exposed_faces
#check TopComb.exists_mem_image_facets

/-- info: 'TopComb.exists_opposite_points_setValued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_opposite_points_setValued

/-- info: 'TopComb.exists_opposite_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_opposite_points

/-- info: 'TopComb.disjoint_toExposed_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.disjoint_toExposed_neg

/-- info: 'TopComb.exists_disjoint_exposed_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_disjoint_exposed_faces

/-- info: 'TopComb.exists_mem_image_facets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_mem_image_facets
