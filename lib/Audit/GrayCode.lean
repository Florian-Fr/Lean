module

import TopComb.Combinatorics.GrayCodeValues
import TopComb.Combinatorics.GrayCodeFour

/-! # Axiom audit of the library: Gray codes and equiparting matrices

Prints the principal statements of `TopComb/Combinatorics/GrayCode.lean`, `GrayCodeCount.lean`,
`GrayCodeEnum.lean`, `GrayCodeTable.lean`, `GrayCodeValues.lean`, `GrayCodeCanonical.lean` and
`GrayCodeFour.lean` (arXiv:1509.02959, Definition 1.1 and Section 4) and checks that each depends
on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/GrayCode.lean`. The file imports
only the modules of the results it checks, not the root `TopComb`. -/

#check TopComb.GrayCode.transitionCount_smul
/-- info: 'TopComb.GrayCode.transitionCount_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.transitionCount_smul

#check TopComb.GrayCode.IsEquipartingMatrix.smul
/-- info: 'TopComb.GrayCode.IsEquipartingMatrix.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.IsEquipartingMatrix.smul

#check TopComb.GrayCode.transitions_add_left
/-- info: 'TopComb.GrayCode.transitions_add_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.transitions_add_left

#check TopComb.GrayCode.IsGrayCode.add_left
/-- info: 'TopComb.GrayCode.IsGrayCode.add_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.IsGrayCode.add_left

#check TopComb.GrayCode.transitionCount_eq_sum
/-- info: 'TopComb.GrayCode.transitionCount_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.transitionCount_eq_sum

#check TopComb.GrayCode.stabilizer_eq_bot_of_surjective
/-- info: 'TopComb.GrayCode.stabilizer_eq_bot_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.stabilizer_eq_bot_of_surjective

#check TopComb.GrayCode.card_quotient_mul_factorial
/-- info: 'TopComb.GrayCode.card_quotient_mul_factorial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.card_quotient_mul_factorial

#check TopComb.GrayCode.numEquiparting_mul_factorial
/-- info: 'TopComb.GrayCode.numEquiparting_mul_factorial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.numEquiparting_mul_factorial

#check TopComb.GrayCode.card_grayCodes_quotient_mul_factorial
/-- info: 'TopComb.GrayCode.card_grayCodes_quotient_mul_factorial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.card_grayCodes_quotient_mul_factorial

#check TopComb.GrayCode.mem_grayPaths_iff
/-- info: 'TopComb.GrayCode.mem_grayPaths_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.mem_grayPaths_iff

#check TopComb.GrayCode.nodup_grayPaths
/-- info: 'TopComb.GrayCode.nodup_grayPaths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.nodup_grayPaths

#check TopComb.GrayCode.sum_grayCodeFromZero
/-- info: 'TopComb.GrayCode.sum_grayCodeFromZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.sum_grayCodeFromZero

#check TopComb.GrayCode.card_grayCodeFromZero
/-- info: 'TopComb.GrayCode.card_grayCodeFromZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.card_grayCodeFromZero

#check TopComb.GrayCode.transitions_codeOfPath
/-- info: 'TopComb.GrayCode.transitions_codeOfPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.transitions_codeOfPath

#check TopComb.GrayCode.tableSum_powT
/-- info: 'TopComb.GrayCode.tableSum_powT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.tableSum_powT

#check TopComb.GrayCode.tableSum_grayHistogram
/-- info: 'TopComb.GrayCode.tableSum_grayHistogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.tableSum_grayHistogram

#check TopComb.GrayCode.numEquiparting_mul_factorial_eq_tableSum
/-- info: 'TopComb.GrayCode.numEquiparting_mul_factorial_eq_tableSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.numEquiparting_mul_factorial_eq_tableSum

#check TopComb.GrayCode.numEquiparting_eq_of_tableSum
/-- info: 'TopComb.GrayCode.numEquiparting_eq_of_tableSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.numEquiparting_eq_of_tableSum

#check TopComb.GrayCode.isGrayCode_two_iff
/-- info: 'TopComb.GrayCode.isGrayCode_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.isGrayCode_two_iff

#check TopComb.GrayCode.card_grayCodes_three_from
/-- info: 'TopComb.GrayCode.card_grayCodes_three_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.card_grayCodes_three_from

#check TopComb.GrayCode.exists_perm_transitions_three
/-- info: 'TopComb.GrayCode.exists_perm_transitions_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.exists_perm_transitions_three

#check TopComb.GrayCode.card_grayCodes_three_class
/-- info: 'TopComb.GrayCode.card_grayCodes_three_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.card_grayCodes_three_class

#check TopComb.GrayCode.card_grayCodes_three_quotient
/-- info: 'TopComb.GrayCode.card_grayCodes_three_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.card_grayCodes_three_quotient

#check TopComb.GrayCode.exists_smul_eq_iff_three
/-- info: 'TopComb.GrayCode.exists_smul_eq_iff_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.exists_smul_eq_iff_three

#check TopComb.GrayCode.numEquiparting_two_zero
/-- info: 'TopComb.GrayCode.numEquiparting_two_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.numEquiparting_two_zero

#check TopComb.GrayCode.numEquiparting_two_one
/-- info: 'TopComb.GrayCode.numEquiparting_two_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.numEquiparting_two_one

#check TopComb.GrayCode.numEquiparting_two_three
/-- info: 'TopComb.GrayCode.numEquiparting_two_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.numEquiparting_two_three

#check TopComb.GrayCode.numEquiparting_four_three
/-- info: 'TopComb.GrayCode.numEquiparting_four_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.numEquiparting_four_three

#check TopComb.GrayCode.sum_grayCodeFromZero_eq_sum_canonical
/-- info: 'TopComb.GrayCode.sum_grayCodeFromZero_eq_sum_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.sum_grayCodeFromZero_eq_sum_canonical

#check TopComb.GrayCode.numEquiparting_eq_card_canonical
/-- info: 'TopComb.GrayCode.numEquiparting_eq_card_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.numEquiparting_eq_card_canonical

#check TopComb.GrayCode.numEquiparting_succ_eq_tableSum
/-- info: 'TopComb.GrayCode.numEquiparting_succ_eq_tableSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.numEquiparting_succ_eq_tableSum

#check TopComb.GrayCode.canonPath_iff_isCanonical
/-- info: 'TopComb.GrayCode.canonPath_iff_isCanonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.canonPath_iff_isCanonical

#check TopComb.GrayCode.mem_canonLeaves
/-- info: 'TopComb.GrayCode.mem_canonLeaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.mem_canonLeaves

#check TopComb.GrayCode.nodup_canonLeaves
/-- info: 'TopComb.GrayCode.nodup_canonLeaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.nodup_canonLeaves

#check TopComb.GrayCode.sum_canonical_eq_sum_canonLeaves
/-- info: 'TopComb.GrayCode.sum_canonical_eq_sum_canonLeaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.sum_canonical_eq_sum_canonLeaves

#check TopComb.GrayCode.tableSum_canonHist
/-- info: 'TopComb.GrayCode.tableSum_canonHist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.tableSum_canonHist

#check TopComb.GrayCode.tableSum_fullHist
/-- info: 'TopComb.GrayCode.tableSum_fullHist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GrayCode.tableSum_fullHist

