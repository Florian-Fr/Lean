import TopComb.Convex.CATZero

/-! # Axiom audit for CAT(0) metric and contraction estimates -/

#check TopComb.catZero_quadrilateral_inequality
#check TopComb.catZero_dist_geodesicSegments_le
#check TopComb.contractibleSpace_of_catZero

/-- info: 'TopComb.catZero_quadrilateral_inequality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.catZero_quadrilateral_inequality

/-- info: 'TopComb.catZero_dist_geodesicSegments_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.catZero_dist_geodesicSegments_le

/-- info: 'TopComb.contractibleSpace_of_catZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_of_catZero
