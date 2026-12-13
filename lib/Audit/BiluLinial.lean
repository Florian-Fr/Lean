import TopComb.LinAlg.BiluLinial

/-!
# Axiom audit for the Bilu–Linial discrepancy lemma

The declarations below give Lemma 3.3 of Bilu–Linial (discrepancy bounds the spectral radius),
Theorem 22 of arXiv:2210.11316, with an explicit absolute constant.
-/

#check TopComb.BiluLinial.abs_bilin_le_of_disjoint
#check TopComb.BiluLinial.abs_offDiag_le
#check TopComb.BiluLinial.abs_quadForm_le
#check TopComb.BiluLinial.abs_quadForm_le_log
#check TopComb.BiluLinial.abs_eigenvalues_le_of_quadForm
#check TopComb.BiluLinial.abs_eigenvalues_le

/--
info: 'TopComb.BiluLinial.abs_bilin_le_of_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BiluLinial.abs_bilin_le_of_disjoint

/--
info: 'TopComb.BiluLinial.abs_offDiag_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BiluLinial.abs_offDiag_le

/--
info: 'TopComb.BiluLinial.abs_quadForm_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BiluLinial.abs_quadForm_le

/--
info: 'TopComb.BiluLinial.abs_quadForm_le_log' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BiluLinial.abs_quadForm_le_log

/--
info: 'TopComb.BiluLinial.abs_eigenvalues_le_of_quadForm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BiluLinial.abs_eigenvalues_le_of_quadForm

/--
info: 'TopComb.BiluLinial.abs_eigenvalues_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BiluLinial.abs_eigenvalues_le
