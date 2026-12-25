import TopComb.Tverberg.TwelvePoints

/-! Check the public statements and reject any axiom beyond Lean's three standard axioms. -/

#check TopComb.TwelvePoints.exists_direction_triangles
#check TopComb.TwelvePoints.exists_direction_segment
#check TopComb.TwelvePoints.CommonPoint.hasTetrahedra
#check TopComb.exists_three_tetrahedra

/-- info: 'TopComb.TwelvePoints.exists_direction_triangles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.TwelvePoints.exists_direction_triangles

/-- info: 'TopComb.TwelvePoints.exists_direction_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.TwelvePoints.exists_direction_segment

/-- info: 'TopComb.TwelvePoints.CommonPoint.hasTetrahedra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.TwelvePoints.CommonPoint.hasTetrahedra

/-- info: 'TopComb.exists_three_tetrahedra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_three_tetrahedra
