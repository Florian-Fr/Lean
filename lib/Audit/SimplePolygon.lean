module

import TopComb.Planar.SimplePolygon

/-! # Axiom audit of the library: simple polygons and the Jordan curve theorem

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/SimplePolygon.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

From the formalization of arXiv:1602.04131 (Lemma 6.1). -/

#check TopComb.Planar.IsSimplePolygon.isOArc
/-- info: 'TopComb.Planar.IsSimplePolygon.isOArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsSimplePolygon.isOArc

#check TopComb.Planar.IsSimplePolygon.jordan
/-- info: 'TopComb.Planar.IsSimplePolygon.jordan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsSimplePolygon.jordan

#check TopComb.Planar.IsSimplePolygon.exists_isBounded_connectedComponentIn
/-- info: 'TopComb.Planar.IsSimplePolygon.exists_isBounded_connectedComponentIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsSimplePolygon.exists_isBounded_connectedComponentIn

#check TopComb.Planar.IsSimplePolygon.injOn_polygonPath
/-- info: 'TopComb.Planar.IsSimplePolygon.injOn_polygonPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsSimplePolygon.injOn_polygonPath

#check TopComb.Planar.isConnected_polygon
/-- info: 'TopComb.Planar.isConnected_polygon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.isConnected_polygon

#check TopComb.Planar.exists_ball_inter_polygon_subset
/-- info: 'TopComb.Planar.exists_ball_inter_polygon_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.exists_ball_inter_polygon_subset
