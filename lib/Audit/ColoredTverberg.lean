import TopComb.ColoredTverberg.Bertrand

/-!
# Optimal colored Tverberg: statement and transitive axiom audit

The public theorems have no unproved mathematical inputs. `BMZStatement` is retained as an
interface definition and is discharged by `exists_colored_tverberg_partition`. The internal
`_of_core` reductions are implications, and the public results instantiate them with the proved
`bmz_core`.
-/

#check TopComb.bmz_core

/-- info: 'TopComb.bmz_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.bmz_core

#check TopComb.optimal_colored_tverberg

/-- info: 'TopComb.optimal_colored_tverberg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.optimal_colored_tverberg

#check TopComb.optimal_colored_tverberg_simplex

/-- info: 'TopComb.optimal_colored_tverberg_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.optimal_colored_tverberg_simplex

#check TopComb.exists_row_missing_color

/-- info: 'TopComb.exists_row_missing_color' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_row_missing_color

#check TopComb.BMZStatement
#check TopComb.exists_colored_tverberg_partition

/-- info: 'TopComb.exists_colored_tverberg_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_colored_tverberg_partition

#check TopComb.not_isEqCoboundary_bmz

/-- info: 'TopComb.not_isEqCoboundary_bmz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.not_isEqCoboundary_bmz

#check TopComb.not_exists_srMap_bmz

/-- info: 'TopComb.not_exists_srMap_bmz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.not_exists_srMap_bmz

#check TopComb.colored_tverberg_of_succ_prime

/-- info: 'TopComb.colored_tverberg_of_succ_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.colored_tverberg_of_succ_prime

#check TopComb.colored_tverberg_two_mul

/-- info: 'TopComb.colored_tverberg_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.colored_tverberg_two_mul

#check TopComb.isGP_bmzMap

/-- info: 'TopComb.isGP_bmzMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isGP_bmzMap

#check TopComb.bmzEval_phi

/-- info: 'TopComb.bmzEval_phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.bmzEval_phi

#check TopComb.dvd_bmzEval_cobdry

/-- info: 'TopComb.dvd_bmzEval_cobdry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.dvd_bmzEval_cobdry

#check TopComb.card_bmzSpecial
#check TopComb.bmzEval_cobdry_reindex
#check TopComb.bmzSign_tupAct
#check TopComb.sum_bmzSign_insert
#check TopComb.bmzSign_mul_phi_of_special
#check TopComb.ColoredTverberg.rainbow_partition_of_extension

