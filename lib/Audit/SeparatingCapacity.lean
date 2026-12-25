import TopComb.Combinatorics.SeparatingCapacity

/-! # Axiom audit: the separating capacity of a hyperplane

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/SeparatingCapacity.lean`.

Source: T. M. Cover, *Geometrical and statistical properties of systems of linear inequalities with
applications in pattern recognition* (1965). -/

#check TopComb.two_mul_separableCount_two_mul
#check TopComb.tendsto_separableCount_div_of_lt_two
#check TopComb.tendsto_separableCount_div_of_two_lt
#check TopComb.tendsto_separableCount_pred_div_of_le_two
#check TopComb.tendsto_separableCount_pred_div_of_two_lt

/-- info: 'TopComb.two_mul_separableCount_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.two_mul_separableCount_two_mul

/-- info: 'TopComb.tendsto_separableCount_div_of_lt_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.tendsto_separableCount_div_of_lt_two

/-- info: 'TopComb.tendsto_separableCount_div_of_two_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.tendsto_separableCount_div_of_two_lt

/-- info: 'TopComb.tendsto_separableCount_pred_div_of_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.tendsto_separableCount_pred_div_of_le_two

/-- info: 'TopComb.tendsto_separableCount_pred_div_of_two_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.tendsto_separableCount_pred_div_of_two_lt
