import TopComb.Circle.ZeroMeanMeasure

/-! # Axiom audit of the library: functions with zero mean over a finite group

Prints the main results and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/ZeroMeanMeasure.lean`.

From S. Tabachnikov, *On functions with zero mean over a finite group*, Funct. Anal. Appl. 31 (1997),
73–74, and A. G. Babenko, *An extremal problem for polynomials*, Math. Notes 35 (1984), 181–186. -/

#check TopComb.measure_univ_le_card_mul_measure_nonneg_of_sum

/-- info: 'TopComb.measure_univ_le_card_mul_measure_nonneg_of_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.measure_univ_le_card_mul_measure_nonneg_of_sum

#check TopComb.measure_univ_le_card_mul_measure_nonneg

/-- info: 'TopComb.measure_univ_le_card_mul_measure_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.measure_univ_le_card_mul_measure_nonneg

#check TopComb.measure_univ_le_card_mul_measure_nonpos

/-- info: 'TopComb.measure_univ_le_card_mul_measure_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.measure_univ_le_card_mul_measure_nonpos

#check TopComb.measureReal_neg_le

/-- info: 'TopComb.measureReal_neg_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.measureReal_neg_le

#check TopComb.exists_sum_smul_eq_zero_card_nonneg

/-- info: 'TopComb.exists_sum_smul_eq_zero_card_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sum_smul_eq_zero_card_nonneg

#check TopComb.le_measure_nonneg_trigPoly

/-- info: 'TopComb.le_measure_nonneg_trigPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_measure_nonneg_trigPoly

#check TopComb.isLeast_measure_nonneg_trigPoly

/-- info: 'TopComb.isLeast_measure_nonneg_trigPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLeast_measure_nonneg_trigPoly

#check TopComb.le_measure_nonneg_of_chebyshev

/-- info: 'TopComb.le_measure_nonneg_of_chebyshev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_measure_nonneg_of_chebyshev
