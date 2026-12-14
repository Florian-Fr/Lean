import TopComb.Combinatorics.SignedMatching

/-!
# Axiom audit for signed matchings

The probability-matrix matching results used for the colorful Borsuk–Ulam theorem of
arXiv:2309.14539.
-/

#check TopComb.exists_perm_pos_of_row_sum_eq_one_col_sum_le_one
#check TopComb.exists_perm_pos_of_signed_row_col_sums

/--
info: 'TopComb.exists_perm_pos_of_row_sum_eq_one_col_sum_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.exists_perm_pos_of_row_sum_eq_one_col_sum_le_one

/--
info: 'TopComb.exists_perm_pos_of_signed_row_col_sums' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.exists_perm_pos_of_signed_row_col_sums
