import TopComb.Arrangement.ChirotopeCovectors
import TopComb.Arrangement.HyperplaneRealizationCount
import TopComb.Arrangement.HyperplaneSeparationCount

/-! # Axiom audit: realization of set systems by points and hyperplanes

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/HyperplaneRealizations.lean`.

Sources: N. Alon, P. Frankl, V. Rödl, *Geometrical realization of set systems and probabilistic
communication complexity*, 26th Annual Symposium on Foundations of Computer Science (1985). -/

#check TopComb.IsHyperplaneRealizable.strict
#check TopComb.isHyperplaneRealizable_of_signChanges_le
#check TopComb.card_perm_signChanges_le
#check TopComb.exists_perm_signChanges_le
#check TopComb.isHyperplaneRealizable_half_add
#check TopComb.card_realizableMatrices_le
#check TopComb.two_pow_le_realizationDim
#check TopComb.card_realizableMatrices_square_le
#check TopComb.le_realizationDim_square
#check TopComb.realizationDim_le_half_add
#check TopComb.realizationDim_square_le
#check TopComb.card_separations_le
#check TopComb.sum_choose_le_exp_binEntropy
#check TopComb.exists_det_functional
#check TopComb.exists_functional_of_chirotope_eq
#check TopComb.IsCovector.of_chirotope_eq
#check TopComb.chirotope_eq_of_enumSubset

/-- info: 'TopComb.IsHyperplaneRealizable.strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsHyperplaneRealizable.strict

/-- info: 'TopComb.isHyperplaneRealizable_of_signChanges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isHyperplaneRealizable_of_signChanges_le

/-- info: 'TopComb.card_perm_signChanges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.card_perm_signChanges_le

/-- info: 'TopComb.exists_perm_signChanges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_perm_signChanges_le

/-- info: 'TopComb.isHyperplaneRealizable_half_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isHyperplaneRealizable_half_add

/-- info: 'TopComb.card_realizableMatrices_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.card_realizableMatrices_le

/-- info: 'TopComb.two_pow_le_realizationDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.two_pow_le_realizationDim

/-- info: 'TopComb.card_realizableMatrices_square_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.card_realizableMatrices_square_le

/-- info: 'TopComb.le_realizationDim_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.le_realizationDim_square

/-- info: 'TopComb.realizationDim_le_half_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.realizationDim_le_half_add

/-- info: 'TopComb.realizationDim_square_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.realizationDim_square_le

/-- info: 'TopComb.card_separations_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.card_separations_le

/-- info: 'TopComb.sum_choose_le_exp_binEntropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.sum_choose_le_exp_binEntropy

/-- info: 'TopComb.exists_det_functional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_det_functional

/-- info: 'TopComb.exists_functional_of_chirotope_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_functional_of_chirotope_eq

/-- info: 'TopComb.IsCovector.of_chirotope_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsCovector.of_chirotope_eq

/-- info: 'TopComb.chirotope_eq_of_enumSubset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.chirotope_eq_of_enumSubset
