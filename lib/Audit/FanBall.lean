import TopComb.Simplicial.FanBall

/-! # Axiom audit: Ky Fan's combinatorial lemma for triangulated balls

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/FanBall.lean`.

Source: K. Fan, *A generalization of Tucker's combinatorial lemma with topological applications*,
Ann. of Math. 56 (1952), 431–437. -/

#check TopComb.BallTriangulation.odd_ncard_alternating
#check TopComb.BallTriangulation.odd_ncard_add_ncard
#check TopComb.BallTriangulation.succ_le_of_labels
#check TopComb.BallTriangulation.boundarySphere
#check TopComb.Fan.count_bd_eq_add

/-- info: 'TopComb.BallTriangulation.odd_ncard_alternating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BallTriangulation.odd_ncard_alternating

/-- info: 'TopComb.BallTriangulation.odd_ncard_add_ncard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BallTriangulation.odd_ncard_add_ncard

/-- info: 'TopComb.BallTriangulation.succ_le_of_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BallTriangulation.succ_le_of_labels

/-- info: 'TopComb.BallTriangulation.boundarySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BallTriangulation.boundarySphere

/-- info: 'TopComb.Fan.count_bd_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Fan.count_bd_eq_add
