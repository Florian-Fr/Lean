import TopComb.Polytopes.StraightLineRealizations
import TopComb.Polytopes.UpperBoundEquality

/-! # Axiom audit: straight drawings of planar graphs, equality in the upper bound theorem

Prints the statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/PolytopeRealizations.lean`. -/

#check @TopComb.Polytopes.isNeighborly_of_ncard_isKFace_eq
#check @TopComb.IsPlanarGraph.exists_isStraightDrawing
#check @TopComb.isPlanarGraph_iff_exists_isStraightDrawing

/-- info: 'TopComb.Polytopes.isNeighborly_of_ncard_isKFace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Polytopes.isNeighborly_of_ncard_isKFace_eq

/-- info: 'TopComb.IsPlanarGraph.exists_isStraightDrawing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsPlanarGraph.exists_isStraightDrawing

/-- info: 'TopComb.isPlanarGraph_iff_exists_isStraightDrawing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isPlanarGraph_iff_exists_isStraightDrawing
