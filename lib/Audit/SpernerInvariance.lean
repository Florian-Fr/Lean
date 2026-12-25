import TopComb.Dimension.SpernerInvariance

/-! # Axiom audit of the library: invariance of dimension and of domain from Sperner's lemma

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/SpernerInvariance.lean`. -/

#check TopComb.SpernerInvariance.exists_labelled_points
/-- info: 'TopComb.SpernerInvariance.exists_labelled_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpernerInvariance.exists_labelled_points

#check TopComb.SpernerInvariance.exists_mem_iInter
/-- info: 'TopComb.SpernerInvariance.exists_mem_iInter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpernerInvariance.exists_mem_iInter

#check TopComb.SpernerInvariance.exists_fixedPoint_simplex
/-- info: 'TopComb.SpernerInvariance.exists_fixedPoint_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpernerInvariance.exists_fixedPoint_simplex

#check TopComb.SpernerInvariance.exists_fixedPoint_closedBall
/-- info: 'TopComb.SpernerInvariance.exists_fixedPoint_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpernerInvariance.exists_fixedPoint_closedBall

#check TopComb.SpernerInvariance.isOpen_image
/-- info: 'TopComb.SpernerInvariance.isOpen_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpernerInvariance.isOpen_image

#check TopComb.SpernerInvariance.finrank_le_of_injOn
/-- info: 'TopComb.SpernerInvariance.finrank_le_of_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpernerInvariance.finrank_le_of_injOn

#check TopComb.SpernerInvariance.finrank_eq_of_homeomorph
/-- info: 'TopComb.SpernerInvariance.finrank_eq_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpernerInvariance.finrank_eq_of_homeomorph
