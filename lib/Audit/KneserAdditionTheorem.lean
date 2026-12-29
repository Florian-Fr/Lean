import TopComb.AdditiveCombinatorics.KneserAdditionTheorem

/-! # Axiom audit of the library: Kneser's addition theorem

Source: M. DeVos, *A short proof of Kneser's addition theorem for abelian groups*, arXiv:1303.3539.
Each result is checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`
(in particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/KneserAdditionTheorem.lean`. The file imports only the modules of the results it checks, not
the root `TopComb`. -/

-- Theorem 1.
#check TopComb.kneser_addition_theorem

/-- info: 'TopComb.kneser_addition_theorem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kneser_addition_theorem

-- Theorem 1, with the stabilizer as a subgroup.
#check TopComb.ncard_add_stabilizer_add_ncard_add_stabilizer_le

/-- info: 'TopComb.ncard_add_stabilizer_add_ncard_add_stabilizer_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ncard_add_stabilizer_add_ncard_add_stabilizer_le

-- A consequence for the sizes of the two sets.
#check TopComb.ncard_add_ncard_le_ncard_add_add_card_stabilizer

/-- info: 'TopComb.ncard_add_ncard_le_ncard_add_add_card_stabilizer' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ncard_add_ncard_le_ncard_add_add_card_stabilizer

-- The stabilizer is finite.
#check TopComb.finite_stabilizer_add

/-- info: 'TopComb.finite_stabilizer_add' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_stabilizer_add
