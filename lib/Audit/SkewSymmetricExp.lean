import TopComb.LinAlg.SkewSymmetricExp

/-! # Axiom audit of the library: exponentials of skew-symmetric matrices and logarithms of
orthogonal matrices

Prints the main results and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/SkewSymmetricExp.lean`.

From J. Gallier and D. Xu, *Computing exponentials of skew-symmetric matrices and logarithms of
orthogonal matrices*, Internat. J. Robot. Autom. 17 (2002), no. 4. -/

#check TopComb.exists_rodrigues_decomposition
#check TopComb.exists_skew_mul_self_eq_neg

/-- info: 'TopComb.exists_rodrigues_decomposition' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rodrigues_decomposition

#check TopComb.IsRodriguesDecomposition.unique

/-- info: 'TopComb.IsRodriguesDecomposition.unique' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRodriguesDecomposition.unique

#check TopComb.IsRodriguesDecomposition.exp_eq

/-- info: 'TopComb.IsRodriguesDecomposition.exp_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRodriguesDecomposition.exp_eq

#check TopComb.IsRodriguesDecomposition.transpose_eq

/-- info: 'TopComb.IsRodriguesDecomposition.transpose_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRodriguesDecomposition.transpose_eq

#check TopComb.exp_rodrigues

/-- info: 'TopComb.exp_rodrigues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exp_rodrigues

#check TopComb.matrix_exp_rodrigues

/-- info: 'TopComb.matrix_exp_rodrigues' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.matrix_exp_rodrigues

#check TopComb.exp_fromBlocks_rodrigues

/-- info: 'TopComb.exp_fromBlocks_rodrigues' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exp_fromBlocks_rodrigues

#check TopComb.rodriguesV_mul_inv

/-- info: 'TopComb.rodriguesV_mul_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rodriguesV_mul_inv

#check TopComb.exists_rodrigues_log

/-- info: 'TopComb.exists_rodrigues_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rodrigues_log

#check TopComb.exists_skew_exp_eq

/-- info: 'TopComb.exists_skew_exp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_skew_exp_eq

#check TopComb.exists_exp_fromBlocks_eq

/-- info: 'TopComb.exists_exp_fromBlocks_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_exp_fromBlocks_eq

/-- info: 'TopComb.exists_skew_mul_self_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_skew_mul_self_eq_neg
