module

import TopComb.CliffordClasses.RealClasses

/-! # Axiom audit of the library: classes of Clifford bundles

Prints the theorems of `TopComb.CliffordClasses` and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CliffordClasses.lean`.

The statements concern the classes in K-theory of graded families with an odd operator and their
products, fibre classes on the sphere bundles `S(ν ⊕ ℝ)`, and the Chern character of the class of a
real Clifford bundle, in terms of the multiplicative class for the power series `(eˣ - 1)/x`. -/

/-! ### Bundles -/

#check TopComb.CliffordBundle.gr_mul_pr
/-- info: 'TopComb.CliffordBundle.gr_mul_pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.gr_mul_pr

#check TopComb.CliffordBundle.cl_mul_pr
/-- info: 'TopComb.CliffordBundle.cl_mul_pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.cl_mul_pr

#check TopComb.CliffordBundle.cl_eq_zero
/-- info: 'TopComb.CliffordBundle.cl_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.cl_eq_zero

#check TopComb.CliffordBundle.cl_pr
/-- info: 'TopComb.CliffordBundle.cl_pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.cl_pr

#check TopComb.CliffordBundle.cl_mul_add_cl_mul
/-- info: 'TopComb.CliffordBundle.cl_mul_add_cl_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.cl_mul_add_cl_mul

#check TopComb.CliffordBundle.HasRank.pullback
/-- info: 'TopComb.CliffordBundle.HasRank.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.HasRank.pullback

#check TopComb.CliffordBundle.conjTranspose_map_ofReal
/-- info: 'TopComb.CliffordBundle.conjTranspose_map_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.conjTranspose_map_ofReal

#check TopComb.CliffordBundle.map_ofReal_mul
/-- info: 'TopComb.CliffordBundle.map_ofReal_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.map_ofReal_mul

#check TopComb.CliffordBundle.map_ofReal_smul
/-- info: 'TopComb.CliffordBundle.map_ofReal_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.map_ofReal_smul

#check TopComb.CliffordBundle.complexify_pr
/-- info: 'TopComb.CliffordBundle.complexify_pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.complexify_pr

#check TopComb.CliffordBundle.complexify_gr
/-- info: 'TopComb.CliffordBundle.complexify_gr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.complexify_gr

#check TopComb.CliffordBundle.complexify_cl
/-- info: 'TopComb.CliffordBundle.complexify_cl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.complexify_cl

#check TopComb.CliffordBundle.cl_mul_self_of_mem
/-- info: 'TopComb.CliffordBundle.cl_mul_self_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.cl_mul_self_of_mem

/-! ### OddFamilies -/

#check TopComb.half_mul_half
/-- info: 'TopComb.half_mul_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.half_mul_half

#check TopComb.half_mul_half_neg
/-- info: 'TopComb.half_mul_half_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.half_mul_half_neg

#check TopComb.half_neg_mul_half
/-- info: 'TopComb.half_neg_mul_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.half_neg_mul_half

#check TopComb.half_add_half
/-- info: 'TopComb.half_add_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.half_add_half

#check TopComb.diag_mul_diag
/-- info: 'TopComb.diag_mul_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diag_mul_diag

#check TopComb.neg_kronecker_eq
/-- info: 'TopComb.neg_kronecker_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neg_kronecker_eq

#check TopComb.OddFamily.pr_mul_pr
/-- info: 'TopComb.OddFamily.pr_mul_pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.pr_mul_pr

#check TopComb.OddFamily.len_pos
/-- info: 'TopComb.OddFamily.len_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.len_pos

#check TopComb.OddFamily.len_sq
/-- info: 'TopComb.OddFamily.len_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.len_sq

#check TopComb.OddFamily.continuous_len
/-- info: 'TopComb.OddFamily.continuous_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.continuous_len

#check TopComb.OddFamily.continuous_inv
/-- info: 'TopComb.OddFamily.continuous_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.continuous_inv

#check TopComb.OddFamily.pr_mul_inv
/-- info: 'TopComb.OddFamily.pr_mul_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.pr_mul_inv

#check TopComb.OddFamily.inv_mul_pr
/-- info: 'TopComb.OddFamily.inv_mul_pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.inv_mul_pr

#check TopComb.OddFamily.op_eq
/-- info: 'TopComb.OddFamily.op_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.op_eq

#check TopComb.OddFamily.inv_mul_inv
/-- info: 'TopComb.OddFamily.inv_mul_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.inv_mul_inv

#check TopComb.OddFamily.inv_mul_gr_add
/-- info: 'TopComb.OddFamily.inv_mul_gr_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.inv_mul_gr_add

#check TopComb.OddFamily.inv_neg'
/-- info: 'TopComb.OddFamily.inv_neg'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.inv_neg'

#check TopComb.OddFamily.plus_apply
/-- info: 'TopComb.OddFamily.plus_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.plus_apply

#check TopComb.OddFamily.minus_apply
/-- info: 'TopComb.OddFamily.minus_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.minus_apply

#check TopComb.OddFamily.toK_comp
/-- info: 'TopComb.OddFamily.toK_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.toK_comp

#check TopComb.KTheory.IdemFamily.toK_add_of_mul_eq_zero
/-- info: 'TopComb.KTheory.IdemFamily.toK_add_of_mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IdemFamily.toK_add_of_mul_eq_zero

#check TopComb.OddFamily.plus_add
/-- info: 'TopComb.OddFamily.plus_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.plus_add

#check TopComb.OddFamily.plus_mul
/-- info: 'TopComb.OddFamily.plus_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.plus_mul

#check TopComb.OddFamily.mul_plus
/-- info: 'TopComb.OddFamily.mul_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.mul_plus

#check TopComb.OddFamily.toK_plus_add
/-- info: 'TopComb.OddFamily.toK_plus_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.toK_plus_add

#check TopComb.OddFamily.neg_minus_apply
/-- info: 'TopComb.OddFamily.neg_minus_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.neg_minus_apply

#check TopComb.OddFamily.minus_add
/-- info: 'TopComb.OddFamily.minus_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.minus_add

#check TopComb.OddFamily.minus_mul
/-- info: 'TopComb.OddFamily.minus_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.minus_mul

#check TopComb.OddFamily.mul_minus
/-- info: 'TopComb.OddFamily.mul_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.mul_minus

#check TopComb.OddFamily.toK_minus_add
/-- info: 'TopComb.OddFamily.toK_minus_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.toK_minus_add

#check TopComb.OddFamily.toK_neg
/-- info: 'TopComb.OddFamily.toK_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.toK_neg

#check TopComb.OddFamily.toK_sum
/-- info: 'TopComb.OddFamily.toK_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.toK_sum

#check TopComb.OddFamily.toK_twist
/-- info: 'TopComb.OddFamily.toK_twist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.toK_twist

#check TopComb.OddFamily.toK_congr
/-- info: 'TopComb.OddFamily.toK_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.toK_congr

#check TopComb.OddFamily.toK_vary
/-- info: 'TopComb.OddFamily.toK_vary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.toK_vary

#check TopComb.OddFamily.vary_one_zero
/-- info: 'TopComb.OddFamily.vary_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.vary_one_zero

#check TopComb.OddFamily.toK_eq_toK_vary
/-- info: 'TopComb.OddFamily.toK_eq_toK_vary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.toK_eq_toK_vary

#check TopComb.OddFamily.toK_of_ht_pos
/-- info: 'TopComb.OddFamily.toK_of_ht_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.toK_of_ht_pos

#check TopComb.OddFamily.toK_eq_zero_of_ht_neg
/-- info: 'TopComb.OddFamily.toK_eq_zero_of_ht_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.toK_eq_zero_of_ht_neg

#check TopComb.OddFamily.toK_eq_zero_of_sq_pos
/-- info: 'TopComb.OddFamily.toK_eq_zero_of_sq_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.toK_eq_zero_of_sq_pos

/-! ### Excision -/

#check TopComb.OddFamily.toK_eq_of_intertwine
/-- info: 'TopComb.OddFamily.toK_eq_of_intertwine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.toK_eq_of_intertwine

#check TopComb.OddFamily.exists_cutoff
/-- info: 'TopComb.OddFamily.exists_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.exists_cutoff

#check TopComb.OddFamily.toK_eq_toK_cutoff
/-- info: 'TopComb.OddFamily.toK_eq_toK_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.toK_eq_toK_cutoff

#check TopComb.OddFamily.toK_eq_of_isOpen
/-- info: 'TopComb.OddFamily.toK_eq_of_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.toK_eq_of_isOpen

/-! ### Products -/

#check TopComb.half_mul_half_mul_half
/-- info: 'TopComb.half_mul_half_mul_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.half_mul_half_mul_half

#check TopComb.self_eq_neg_iff
/-- info: 'TopComb.self_eq_neg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.self_eq_neg_iff

#check TopComb.OddFamily.abs_ht_le_len
/-- info: 'TopComb.OddFamily.abs_ht_le_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.abs_ht_le_len

#check TopComb.OddFamily.wt_eq
/-- info: 'TopComb.OddFamily.wt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.wt_eq

#check TopComb.OddFamily.one_sub_wt_eq
/-- info: 'TopComb.OddFamily.one_sub_wt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.one_sub_wt_eq

#check TopComb.OddFamily.wt_nonneg
/-- info: 'TopComb.OddFamily.wt_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.wt_nonneg

#check TopComb.OddFamily.one_sub_wt_nonneg
/-- info: 'TopComb.OddFamily.one_sub_wt_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.one_sub_wt_nonneg

#check TopComb.OddFamily.wt_pos
/-- info: 'TopComb.OddFamily.wt_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.wt_pos

#check TopComb.OddFamily.one_sub_wt_pos
/-- info: 'TopComb.OddFamily.one_sub_wt_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.one_sub_wt_pos

#check TopComb.OddFamily.four_mul_wt
/-- info: 'TopComb.OddFamily.four_mul_wt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.four_mul_wt

#check TopComb.OddFamily.continuous_wt
/-- info: 'TopComb.OddFamily.continuous_wt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.continuous_wt

#check TopComb.OddFamily.even_apply
/-- info: 'TopComb.OddFamily.even_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.even_apply

#check TopComb.OddFamily.even_add_minus
/-- info: 'TopComb.OddFamily.even_add_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.even_add_minus

#check TopComb.OddFamily.gr_mul_even
/-- info: 'TopComb.OddFamily.gr_mul_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.gr_mul_even

#check TopComb.OddFamily.even_mul_gr
/-- info: 'TopComb.OddFamily.even_mul_gr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.even_mul_gr

#check TopComb.OddFamily.gr_mul_minus
/-- info: 'TopComb.OddFamily.gr_mul_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.gr_mul_minus

#check TopComb.OddFamily.minus_mul_gr
/-- info: 'TopComb.OddFamily.minus_mul_gr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.minus_mul_gr

#check TopComb.OddFamily.pr_mul_even
/-- info: 'TopComb.OddFamily.pr_mul_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.pr_mul_even

#check TopComb.OddFamily.even_mul_pr
/-- info: 'TopComb.OddFamily.even_mul_pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.even_mul_pr

#check TopComb.OddFamily.pr_mul_minus
/-- info: 'TopComb.OddFamily.pr_mul_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.pr_mul_minus

#check TopComb.OddFamily.minus_mul_pr
/-- info: 'TopComb.OddFamily.minus_mul_pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.minus_mul_pr

#check TopComb.OddFamily.plus_mul_pr
/-- info: 'TopComb.OddFamily.plus_mul_pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.plus_mul_pr

#check TopComb.OddFamily.inv_mul_plus
/-- info: 'TopComb.OddFamily.inv_mul_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.inv_mul_plus

#check TopComb.OddFamily.plus_mul_inv
/-- info: 'TopComb.OddFamily.plus_mul_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.plus_mul_inv

#check TopComb.OddFamily.even_mul_minus
/-- info: 'TopComb.OddFamily.even_mul_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.even_mul_minus

#check TopComb.OddFamily.minus_mul_even
/-- info: 'TopComb.OddFamily.minus_mul_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.minus_mul_even

#check TopComb.OddFamily.op_mul_minus
/-- info: 'TopComb.OddFamily.op_mul_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.op_mul_minus

#check TopComb.OddFamily.minus_mul_op
/-- info: 'TopComb.OddFamily.minus_mul_op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.minus_mul_op

#check TopComb.OddFamily.plus_even_plus
/-- info: 'TopComb.OddFamily.plus_even_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.plus_even_plus

#check TopComb.OddFamily.even_plus_even
/-- info: 'TopComb.OddFamily.even_plus_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.even_plus_even

#check TopComb.OddFamily.plus_minus_plus
/-- info: 'TopComb.OddFamily.plus_minus_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.plus_minus_plus

#check TopComb.OddFamily.minus_plus_minus
/-- info: 'TopComb.OddFamily.minus_plus_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.minus_plus_minus

#check TopComb.OddFamily.two_len_wt
/-- info: 'TopComb.OddFamily.two_len_wt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.two_len_wt

#check TopComb.OddFamily.op_mul_even_mul_plus
/-- info: 'TopComb.OddFamily.op_mul_even_mul_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.op_mul_even_mul_plus

#check TopComb.OddFamily.plus_mul_even_mul_op
/-- info: 'TopComb.OddFamily.plus_mul_even_mul_op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.plus_mul_even_mul_op

#check TopComb.OddFamily.op_mul_minus_eq
/-- info: 'TopComb.OddFamily.op_mul_minus_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.op_mul_minus_eq

#check TopComb.OddFamily.minus_mul_op_eq
/-- info: 'TopComb.OddFamily.minus_mul_op_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.minus_mul_op_eq

#check TopComb.OddFamily.kronecker_neg_eq
/-- info: 'TopComb.OddFamily.kronecker_neg_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.kronecker_neg_eq

#check TopComb.OddFamily.smul_fromCols'
/-- info: 'TopComb.OddFamily.smul_fromCols'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.smul_fromCols'

#check TopComb.OddFamily.smul_fromRows'
/-- info: 'TopComb.OddFamily.smul_fromRows'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.smul_fromRows'

#check TopComb.OddFamily.fromCols_add'
/-- info: 'TopComb.OddFamily.fromCols_add'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.fromCols_add'

#check TopComb.OddFamily.fromRows_add'
/-- info: 'TopComb.OddFamily.fromRows_add'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.fromRows_add'

#check TopComb.OddFamily.toK_prod
/-- info: 'TopComb.OddFamily.toK_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.toK_prod

/-! ### SphereBundles -/

#check TopComb.ProjectionBundle.inv_norm_smul_smul
/-- info: 'TopComb.ProjectionBundle.inv_norm_smul_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.inv_norm_smul_smul

#check TopComb.ProjectionBundle.HasRank.exists_pairChart
/-- info: 'TopComb.ProjectionBundle.HasRank.exists_pairChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.exists_pairChart

#check TopComb.ProjectionBundle.Cap.continuous_fst
/-- info: 'TopComb.ProjectionBundle.Cap.continuous_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.continuous_fst

#check TopComb.ProjectionBundle.Cap.continuous_ht
/-- info: 'TopComb.ProjectionBundle.Cap.continuous_ht' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.continuous_ht

#check TopComb.ProjectionBundle.Cap.pr_fst
/-- info: 'TopComb.ProjectionBundle.Cap.pr_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.pr_fst

#check TopComb.ProjectionBundle.Cap.norm_sq
/-- info: 'TopComb.ProjectionBundle.Cap.norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.norm_sq

#check TopComb.ProjectionBundle.Cap.ext
/-- info: 'TopComb.ProjectionBundle.Cap.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.ext

#check TopComb.ProjectionBundle.Cap.toBase_apply
/-- info: 'TopComb.ProjectionBundle.Cap.toBase_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.toBase_apply

#check TopComb.ProjectionBundle.Cap.pt_lift
/-- info: 'TopComb.ProjectionBundle.Cap.pt_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.pt_lift

#check TopComb.ProjectionBundle.Cap.fst_lift
/-- info: 'TopComb.ProjectionBundle.Cap.fst_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.fst_lift

#check TopComb.ProjectionBundle.Cap.ht_lift
/-- info: 'TopComb.ProjectionBundle.Cap.ht_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.ht_lift

#check TopComb.ProjectionBundle.Cap.len_eq_one
/-- info: 'TopComb.ProjectionBundle.Cap.len_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.len_eq_one

#check TopComb.ProjectionBundle.Cap.lift_eq
/-- info: 'TopComb.ProjectionBundle.Cap.lift_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.lift_eq

#check TopComb.ProjectionBundle.Cap.pt_south
/-- info: 'TopComb.ProjectionBundle.Cap.pt_south' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.pt_south

#check TopComb.ProjectionBundle.Cap.fst_south
/-- info: 'TopComb.ProjectionBundle.Cap.fst_south' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.fst_south

#check TopComb.ProjectionBundle.Cap.ht_south
/-- info: 'TopComb.ProjectionBundle.Cap.ht_south' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.ht_south

#check TopComb.ProjectionBundle.Cap.toBase_comp_south
/-- info: 'TopComb.ProjectionBundle.Cap.toBase_comp_south' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.toBase_comp_south

#check TopComb.ProjectionBundle.Cap.pt_pullMap
/-- info: 'TopComb.ProjectionBundle.Cap.pt_pullMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.pt_pullMap

#check TopComb.ProjectionBundle.Cap.fst_pullMap
/-- info: 'TopComb.ProjectionBundle.Cap.fst_pullMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.fst_pullMap

#check TopComb.ProjectionBundle.Cap.ht_pullMap
/-- info: 'TopComb.ProjectionBundle.Cap.ht_pullMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.ht_pullMap

#check TopComb.ProjectionBundle.Cap.toBase_comp_pullMap
/-- info: 'TopComb.ProjectionBundle.Cap.toBase_comp_pullMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.toBase_comp_pullMap

#check TopComb.ProjectionBundle.Cap.pullMap_comp_south
/-- info: 'TopComb.ProjectionBundle.Cap.pullMap_comp_south' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.pullMap_comp_south

#check TopComb.ProjectionBundle.HasRank.sum_line
/-- info: 'TopComb.ProjectionBundle.HasRank.sum_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.sum_line

#check TopComb.ProjectionBundle.Cap.joined_south
/-- info: 'TopComb.ProjectionBundle.Cap.joined_south' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Cap.joined_south

#check TopComb.ProjectionBundle.HasRank.connectedSpace_cap
/-- info: 'TopComb.ProjectionBundle.HasRank.connectedSpace_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.connectedSpace_cap

/-! ### FibreClasses -/

#check TopComb.ProjectionBundle.cohomologyMap_capClasses
/-- info: 'TopComb.ProjectionBundle.cohomologyMap_capClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.cohomologyMap_capClasses

#check TopComb.ProjectionBundle.basis_sph
/-- info: 'TopComb.ProjectionBundle.basis_sph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.basis_sph

#check TopComb.ProjectionBundle.HasRank.bijective_classSum_sph
/-- info: 'TopComb.ProjectionBundle.HasRank.bijective_classSum_sph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.bijective_classSum_sph

#check TopComb.ProjectionBundle.evenPull_evenPull
/-- info: 'TopComb.ProjectionBundle.evenPull_evenPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.evenPull_evenPull

#check TopComb.ProjectionBundle.IsFibreClass.pullback
/-- info: 'TopComb.ProjectionBundle.IsFibreClass.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.IsFibreClass.pullback

#check TopComb.ProjectionBundle.IsFibreClass.existsUnique
/-- info: 'TopComb.ProjectionBundle.IsFibreClass.existsUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.IsFibreClass.existsUnique

#check TopComb.ProjectionBundle.IsFibreClass.mul_injective
/-- info: 'TopComb.ProjectionBundle.IsFibreClass.mul_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.IsFibreClass.mul_injective

/-! ### Symbols -/

#check TopComb.OddFamily.toK_eq_of_pos
/-- info: 'TopComb.OddFamily.toK_eq_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFamily.toK_eq_of_pos

#check TopComb.CliffordBundle.cap_pos
/-- info: 'TopComb.CliffordBundle.cap_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.cap_pos

#check TopComb.CliffordBundle.toK_oddFamily
/-- info: 'TopComb.CliffordBundle.toK_oddFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.toK_oddFamily

#check TopComb.CliffordBundle.pull_south_symbol
/-- info: 'TopComb.CliffordBundle.pull_south_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.pull_south_symbol

#check TopComb.CliffordBundle.symbol_pullback
/-- info: 'TopComb.CliffordBundle.symbol_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.symbol_pullback

#check TopComb.CliffordBundle.TensorIso.toK_mul_toK
/-- info: 'TopComb.CliffordBundle.TensorIso.toK_mul_toK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.TensorIso.toK_mul_toK

#check TopComb.CliffordBundle.tensorCl_apply
/-- info: 'TopComb.CliffordBundle.tensorCl_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.tensorCl_apply

#check TopComb.CliffordBundle.sumInl_add_sumInr
/-- info: 'TopComb.CliffordBundle.sumInl_add_sumInr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.sumInl_add_sumInr

#check TopComb.CliffordBundle.isSum_sum
/-- info: 'TopComb.CliffordBundle.isSum_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.isSum_sum

/-! ### CharacterClasses -/

#check TopComb.evenPull_evenComp
/-- info: 'TopComb.evenPull_evenComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.evenPull_evenComp

#check TopComb.val_evenComp_self
/-- info: 'TopComb.val_evenComp_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.val_evenComp_self

#check TopComb.val_evenComp_of_ne
/-- info: 'TopComb.val_evenComp_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.val_evenComp_of_ne

#check TopComb.evenComp_evenClass
/-- info: 'TopComb.evenComp_evenClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.evenComp_evenClass

#check TopComb.evenComp_evenClass_of_ne
/-- info: 'TopComb.evenComp_evenClass_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.evenComp_evenClass_of_ne

#check TopComb.eq_evenComp
/-- info: 'TopComb.eq_evenComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_evenComp

#check TopComb.eq_zero_of_evenComp
/-- info: 'TopComb.eq_zero_of_evenComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_evenComp

#check TopComb.ProjectionBundle.IsFibreClass.evenComp_mul
/-- info: 'TopComb.ProjectionBundle.IsFibreClass.evenComp_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.IsFibreClass.evenComp_mul

#check TopComb.evenComp_mul
/-- info: 'TopComb.evenComp_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.evenComp_mul

#check TopComb.coeff_seriesPull
/-- info: 'TopComb.coeff_seriesPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coeff_seriesPull

#check TopComb.seriesPull_seriesPull
/-- info: 'TopComb.seriesPull_seriesPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.seriesPull_seriesPull

#check TopComb.ProjectionBundle.IsFibreClass.evenComp_eq
/-- info: 'TopComb.ProjectionBundle.IsFibreClass.evenComp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.IsFibreClass.evenComp_eq

#check TopComb.CliffordBundle.coeff_classProduct
/-- info: 'TopComb.CliffordBundle.coeff_classProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.coeff_classProduct

#check TopComb.CliffordBundle.coeff_classProduct_self
/-- info: 'TopComb.CliffordBundle.coeff_classProduct_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.coeff_classProduct_self

#check TopComb.CliffordBundle.IsClass.isFibreClass
/-- info: 'TopComb.CliffordBundle.IsClass.isFibreClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.IsClass.isFibreClass

#check TopComb.CliffordBundle.IsClass.unique
/-- info: 'TopComb.CliffordBundle.IsClass.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.IsClass.unique

#check TopComb.CliffordBundle.IsClass.homogeneous
/-- info: 'TopComb.CliffordBundle.IsClass.homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.IsClass.homogeneous

#check TopComb.CliffordBundle.IsClass.pullback
/-- info: 'TopComb.CliffordBundle.IsClass.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.IsClass.pullback

#check TopComb.CliffordBundle.IsClass.nondeg
/-- info: 'TopComb.CliffordBundle.IsClass.nondeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.IsClass.nondeg

#check TopComb.CliffordBundle.evenPull_south_chernCharacter
/-- info: 'TopComb.CliffordBundle.evenPull_south_chernCharacter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.evenPull_south_chernCharacter

#check TopComb.CliffordBundle.Nondeg.exists_isClass
/-- info: 'TopComb.CliffordBundle.Nondeg.exists_isClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.Nondeg.exists_isClass

/-! ### ClassProducts -/

#check TopComb.CliffordBundle.IsSum.pr_joinVec
/-- info: 'TopComb.CliffordBundle.IsSum.pr_joinVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.IsSum.pr_joinVec

#check TopComb.CliffordBundle.IsSum.join_pos
/-- info: 'TopComb.CliffordBundle.IsSum.join_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.IsSum.join_pos

#check TopComb.CliffordBundle.IsSum.toBase_comp_join
/-- info: 'TopComb.CliffordBundle.IsSum.toBase_comp_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.IsSum.toBase_comp_join

#check TopComb.CliffordBundle.TensorIso.pull_join_symbol
/-- info: 'TopComb.CliffordBundle.TensorIso.pull_join_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.TensorIso.pull_join_symbol

#check TopComb.CliffordBundle.coeff_double
/-- info: 'TopComb.CliffordBundle.coeff_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.coeff_double

#check TopComb.CliffordBundle.double_mul_injective
/-- info: 'TopComb.CliffordBundle.double_mul_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.double_mul_injective

#check TopComb.CliffordBundle.TensorIso.seriesPull_join
/-- info: 'TopComb.CliffordBundle.TensorIso.seriesPull_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.TensorIso.seriesPull_join

#check TopComb.CliffordBundle.TensorIso.evenPull_join
/-- info: 'TopComb.CliffordBundle.TensorIso.evenPull_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.TensorIso.evenPull_join

#check TopComb.CliffordBundle.double_ne_zero
/-- info: 'TopComb.CliffordBundle.double_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.double_ne_zero

#check TopComb.CliffordBundle.TensorIso.coeff_ne_zero
/-- info: 'TopComb.CliffordBundle.TensorIso.coeff_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.TensorIso.coeff_ne_zero

#check TopComb.CliffordBundle.TensorIso.isClass
/-- info: 'TopComb.CliffordBundle.TensorIso.isClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.TensorIso.isClass

#check TopComb.CliffordBundle.evenComp_point
/-- info: 'TopComb.CliffordBundle.evenComp_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.evenComp_point

#check TopComb.CliffordBundle.TensorIso.nondeg_left
/-- info: 'TopComb.CliffordBundle.TensorIso.nondeg_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.TensorIso.nondeg_left

/-! ### MatrixBundles -/

#check TopComb.KTheory.IdemFamily.toBundle_pr
/-- info: 'TopComb.KTheory.IdemFamily.toBundle_pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IdemFamily.toBundle_pr

#check TopComb.KTheory.IdemFamily.hasRank_toBundle
/-- info: 'TopComb.KTheory.IdemFamily.hasRank_toBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IdemFamily.hasRank_toBundle

#check TopComb.KTheory.IdemFamily.chernCharacter_toK
/-- info: 'TopComb.KTheory.IdemFamily.chernCharacter_toK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IdemFamily.chernCharacter_toK

#check TopComb.KTheory.IdemFamily.toK_eq_one
/-- info: 'TopComb.KTheory.IdemFamily.toK_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IdemFamily.toK_eq_one

#check TopComb.KTheory.IdemFamily.chernPoly_eq_mul
/-- info: 'TopComb.KTheory.IdemFamily.chernPoly_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IdemFamily.chernPoly_eq_mul

/-! ### LineModules -/

#check TopComb.ComplexProjectionBundle.realify_pr
/-- info: 'TopComb.ComplexProjectionBundle.realify_pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.realify_pr

#check TopComb.ComplexProjectionBundle.realify_pullback
/-- info: 'TopComb.ComplexProjectionBundle.realify_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.realify_pullback

#check TopComb.ComplexProjectionBundle.HasRank.realify
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.realify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.realify

#check TopComb.ComplexProjectionBundle.HasRank.exists_unit
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.exists_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.exists_unit

#check TopComb.CliffordBundle.continuous_colMat
/-- info: 'TopComb.CliffordBundle.continuous_colMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.continuous_colMat

#check TopComb.CliffordBundle.conjTranspose_colMat_mul
/-- info: 'TopComb.CliffordBundle.conjTranspose_colMat_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.conjTranspose_colMat_mul

#check TopComb.CliffordBundle.continuous_prMat
/-- info: 'TopComb.CliffordBundle.continuous_prMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.continuous_prMat

#check TopComb.CliffordBundle.prMat_conjTranspose
/-- info: 'TopComb.CliffordBundle.prMat_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.prMat_conjTranspose

#check TopComb.CliffordBundle.prMat_mul_colMat
/-- info: 'TopComb.CliffordBundle.prMat_mul_colMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.prMat_mul_colMat

#check TopComb.CliffordBundle.conjTranspose_colMat_mul_prMat
/-- info: 'TopComb.CliffordBundle.conjTranspose_colMat_mul_prMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.conjTranspose_colMat_mul_prMat

#check TopComb.CliffordBundle.prMat_eq_of_unit
/-- info: 'TopComb.CliffordBundle.prMat_eq_of_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.prMat_eq_of_unit

#check TopComb.CliffordBundle.prMat_mul_prMat
/-- info: 'TopComb.CliffordBundle.prMat_mul_prMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.prMat_mul_prMat

#check TopComb.CliffordBundle.colMat_mul_conjTranspose
/-- info: 'TopComb.CliffordBundle.colMat_mul_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.colMat_mul_conjTranspose

#check TopComb.CliffordBundle.lineCl_apply
/-- info: 'TopComb.CliffordBundle.lineCl_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.lineCl_apply

/-! ### LineClasses -/

#check TopComb.coeff_expSeries
/-- info: 'TopComb.coeff_expSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coeff_expSeries

#check TopComb.constantCoeff_expSeries
/-- info: 'TopComb.constantCoeff_expSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.constantCoeff_expSeries

#check TopComb.X_mul_expSeries
/-- info: 'TopComb.X_mul_expSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.X_mul_expSeries

#check TopComb.CliffordBundle.inv_conjTranspose
/-- info: 'TopComb.CliffordBundle.inv_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.inv_conjTranspose

#check TopComb.CliffordBundle.half_conjTranspose
/-- info: 'TopComb.CliffordBundle.half_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.half_conjTranspose

#check TopComb.CliffordBundle.plus_conjTranspose
/-- info: 'TopComb.CliffordBundle.plus_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.plus_conjTranspose

#check TopComb.CliffordBundle.neg_plus_conjTranspose
/-- info: 'TopComb.CliffordBundle.neg_plus_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.neg_plus_conjTranspose

#check TopComb.CliffordBundle.minus_conjTranspose
/-- info: 'TopComb.CliffordBundle.minus_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.minus_conjTranspose

#check TopComb.CliffordBundle.neg_minus_conjTranspose
/-- info: 'TopComb.CliffordBundle.neg_minus_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.neg_minus_conjTranspose

#check TopComb.CliffordBundle.trace_blocks
/-- info: 'TopComb.CliffordBundle.trace_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.trace_blocks

#check TopComb.CliffordBundle.trace_prMat
/-- info: 'TopComb.CliffordBundle.trace_prMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.trace_prMat

#check TopComb.CliffordBundle.trace_lineModule_pr
/-- info: 'TopComb.CliffordBundle.trace_lineModule_pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.trace_lineModule_pr

#check TopComb.CliffordBundle.trace_lineModule_gr
/-- info: 'TopComb.CliffordBundle.trace_lineModule_gr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.trace_lineModule_gr

#check TopComb.CliffordBundle.trace_lineModule_cl
/-- info: 'TopComb.CliffordBundle.trace_lineModule_cl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.trace_lineModule_cl

#check TopComb.CliffordBundle.trace_inv
/-- info: 'TopComb.CliffordBundle.trace_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.trace_inv

#check TopComb.CliffordBundle.trace_half
/-- info: 'TopComb.CliffordBundle.trace_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.trace_half

#check TopComb.CliffordBundle.hasRank_plusBundle
/-- info: 'TopComb.CliffordBundle.hasRank_plusBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.hasRank_plusBundle

#check TopComb.CliffordBundle.hasRank_minusBundle
/-- info: 'TopComb.CliffordBundle.hasRank_minusBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.hasRank_minusBundle

#check TopComb.CliffordBundle.chernCharacter_lineFamily
/-- info: 'TopComb.CliffordBundle.chernCharacter_lineFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.chernCharacter_lineFamily

#check TopComb.CliffordBundle.hasRank_evenBundle
/-- info: 'TopComb.CliffordBundle.hasRank_evenBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.hasRank_evenBundle

#check TopComb.CliffordBundle.minus_eq
/-- info: 'TopComb.CliffordBundle.minus_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.minus_eq

#check TopComb.CliffordBundle.evenBundle_eq
/-- info: 'TopComb.CliffordBundle.evenBundle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.evenBundle_eq

#check TopComb.CliffordBundle.evenChern_evenBundle
/-- info: 'TopComb.CliffordBundle.evenChern_evenBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.evenChern_evenBundle

#check TopComb.CliffordBundle.sndOp_apply
/-- info: 'TopComb.CliffordBundle.sndOp_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.sndOp_apply

#check TopComb.CliffordBundle.inner_sndOp
/-- info: 'TopComb.CliffordBundle.inner_sndOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.inner_sndOp

#check TopComb.CliffordBundle.evenChern_minusBundle
/-- info: 'TopComb.CliffordBundle.evenChern_minusBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.evenChern_minusBundle

#check TopComb.CliffordBundle.evenChern_mul_sub
/-- info: 'TopComb.CliffordBundle.evenChern_mul_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.evenChern_mul_sub

#check TopComb.CliffordBundle.pow_succ_sub_pow
/-- info: 'TopComb.CliffordBundle.pow_succ_sub_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.pow_succ_sub_pow

#check TopComb.CliffordBundle.coeff_lineSeries
/-- info: 'TopComb.CliffordBundle.coeff_lineSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.coeff_lineSeries

#check TopComb.CliffordBundle.coeff_succ_chernCharacter
/-- info: 'TopComb.CliffordBundle.coeff_succ_chernCharacter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.coeff_succ_chernCharacter

#check TopComb.ComplexProjectionBundle.HasRank.connectedSpace_cap
/-- info: 'TopComb.ComplexProjectionBundle.HasRank.connectedSpace_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexProjectionBundle.HasRank.connectedSpace_cap

#check TopComb.CliffordBundle.conjTranspose_unitMat_mul
/-- info: 'TopComb.CliffordBundle.conjTranspose_unitMat_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.conjTranspose_unitMat_mul

#check TopComb.CliffordBundle.half_mul_unitMat
/-- info: 'TopComb.CliffordBundle.half_mul_unitMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.half_mul_unitMat

#check TopComb.CliffordBundle.nondeg_lineModule
/-- info: 'TopComb.CliffordBundle.nondeg_lineModule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.nondeg_lineModule

#check TopComb.CliffordBundle.isClass_lineModule
/-- info: 'TopComb.CliffordBundle.isClass_lineModule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.isClass_lineModule

/-! ### CreationOperators -/

#check TopComb.CliffordBundle.cre_apply
/-- info: 'TopComb.CliffordBundle.cre_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.cre_apply

#check TopComb.CliffordBundle.conjTranspose_cre
/-- info: 'TopComb.CliffordBundle.conjTranspose_cre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.conjTranspose_cre

#check TopComb.CliffordBundle.ann_add_cre
/-- info: 'TopComb.CliffordBundle.ann_add_cre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.ann_add_cre

#check TopComb.CliffordBundle.cl_mul_cl_add
/-- info: 'TopComb.CliffordBundle.cl_mul_cl_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.cl_mul_cl_add

#check TopComb.CliffordBundle.cl_relations
/-- info: 'TopComb.CliffordBundle.cl_relations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.cl_relations

#check TopComb.CliffordBundle.ann_mul_cre_add
/-- info: 'TopComb.CliffordBundle.ann_mul_cre_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.ann_mul_cre_add

#check TopComb.CliffordBundle.cre_mul_cre_add
/-- info: 'TopComb.CliffordBundle.cre_mul_cre_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.cre_mul_cre_add

/-! ### LineSplitting -/

#check TopComb.mul_blockRow
/-- info: 'TopComb.mul_blockRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_blockRow

#check TopComb.blockRow_mul_kronecker
/-- info: 'TopComb.blockRow_mul_kronecker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockRow_mul_kronecker

#check TopComb.conjTranspose_blockRow_mul
/-- info: 'TopComb.conjTranspose_blockRow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjTranspose_blockRow_mul

#check TopComb.blockRow_mul_conjTranspose
/-- info: 'TopComb.blockRow_mul_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockRow_mul_conjTranspose

#check TopComb.blockRow_add
/-- info: 'TopComb.blockRow_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockRow_add

#check TopComb.sum_unit_sum
/-- info: 'TopComb.sum_unit_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_unit_sum

#check TopComb.CliffordBundle.pr_mul_cre
/-- info: 'TopComb.CliffordBundle.pr_mul_cre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.pr_mul_cre

#check TopComb.CliffordBundle.cre_mul_pr
/-- info: 'TopComb.CliffordBundle.cre_mul_pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.cre_mul_pr

#check TopComb.CliffordBundle.gr_mul_cre
/-- info: 'TopComb.CliffordBundle.gr_mul_cre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.gr_mul_cre

#check TopComb.CliffordBundle.exists_operators
/-- info: 'TopComb.CliffordBundle.exists_operators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.exists_operators

#check TopComb.CliffordBundle.cre_mul_cre_of_mem
/-- info: 'TopComb.CliffordBundle.cre_mul_cre_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.cre_mul_cre_of_mem

#check TopComb.CliffordBundle.ann_mul_cre_of_mem
/-- info: 'TopComb.CliffordBundle.ann_mul_cre_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.ann_mul_cre_of_mem

#check TopComb.CliffordBundle.ann_mul_vacuum
/-- info: 'TopComb.CliffordBundle.ann_mul_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.ann_mul_vacuum

#check TopComb.CliffordBundle.vacuum_conjTranspose
/-- info: 'TopComb.CliffordBundle.vacuum_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.vacuum_conjTranspose

#check TopComb.CliffordBundle.vacuum_mul_cre
/-- info: 'TopComb.CliffordBundle.vacuum_mul_cre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.vacuum_mul_cre

#check TopComb.CliffordBundle.cre_mul_vacuum
/-- info: 'TopComb.CliffordBundle.cre_mul_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.cre_mul_vacuum

#check TopComb.CliffordBundle.pr_mul_vacuum
/-- info: 'TopComb.CliffordBundle.pr_mul_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.pr_mul_vacuum

#check TopComb.CliffordBundle.vacuum_mul_vacuum
/-- info: 'TopComb.CliffordBundle.vacuum_mul_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.vacuum_mul_vacuum

#check TopComb.CliffordBundle.gr_mul_vacuum
/-- info: 'TopComb.CliffordBundle.gr_mul_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.gr_mul_vacuum

#check TopComb.CliffordBundle.cl_mul_cre
/-- info: 'TopComb.CliffordBundle.cl_mul_cre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.cl_mul_cre

#check TopComb.CliffordBundle.cl_mul_vacuum
/-- info: 'TopComb.CliffordBundle.cl_mul_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.cl_mul_vacuum

#check TopComb.CliffordBundle.continuous_cre
/-- info: 'TopComb.CliffordBundle.continuous_cre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.continuous_cre

#check TopComb.CliffordBundle.continuous_cre_pr
/-- info: 'TopComb.CliffordBundle.continuous_cre_pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.continuous_cre_pr

#check TopComb.CliffordBundle.continuous_vacuum
/-- info: 'TopComb.CliffordBundle.continuous_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.continuous_vacuum

#check TopComb.CliffordBundle.splitCl_apply
/-- info: 'TopComb.CliffordBundle.splitCl_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.splitCl_apply

#check TopComb.CliffordBundle.splitOff_cl
/-- info: 'TopComb.CliffordBundle.splitOff_cl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.splitOff_cl

#check TopComb.CliffordBundle.sum_smul_cre
/-- info: 'TopComb.CliffordBundle.sum_smul_cre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.sum_smul_cre

#check TopComb.CliffordBundle.continuous_splitOp
/-- info: 'TopComb.CliffordBundle.continuous_splitOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.continuous_splitOp

#check TopComb.CliffordBundle.isSum_diff
/-- info: 'TopComb.CliffordBundle.isSum_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.isSum_diff

#check TopComb.CliffordBundle.trace_splitOff
/-- info: 'TopComb.CliffordBundle.trace_splitOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.trace_splitOff

/-! ### SplitClasses -/

#check TopComb.CliffordBundle.IsVacuum.pr
/-- info: 'TopComb.CliffordBundle.IsVacuum.pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.IsVacuum.pr

#check TopComb.CliffordBundle.IsVacuum.vacuum
/-- info: 'TopComb.CliffordBundle.IsVacuum.vacuum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.IsVacuum.vacuum

#check TopComb.CliffordBundle.IsVacuum.splitOff
/-- info: 'TopComb.CliffordBundle.IsVacuum.splitOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.IsVacuum.splitOff

#check TopComb.CliffordBundle.IsVacuum.pr_eq
/-- info: 'TopComb.CliffordBundle.IsVacuum.pr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.IsVacuum.pr_eq

#check TopComb.CliffordBundle.IsVacuum.toK_eq_one
/-- info: 'TopComb.CliffordBundle.IsVacuum.toK_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.IsVacuum.toK_eq_one

#check TopComb.CliffordBundle.IsVacuum.symbol_eq
/-- info: 'TopComb.CliffordBundle.IsVacuum.symbol_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.IsVacuum.symbol_eq

#check TopComb.CliffordBundle.IsVacuum.isClass
/-- info: 'TopComb.CliffordBundle.IsVacuum.isClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.IsVacuum.isClass

/-! ### PointModules -/

#check TopComb.CliffordBundle.comap_pos
/-- info: 'TopComb.CliffordBundle.comap_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.comap_pos

#check TopComb.CliffordBundle.capMap_len
/-- info: 'TopComb.CliffordBundle.capMap_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.capMap_len

#check TopComb.CliffordBundle.fst_capMap
/-- info: 'TopComb.CliffordBundle.fst_capMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.fst_capMap

#check TopComb.CliffordBundle.ht_capMap
/-- info: 'TopComb.CliffordBundle.ht_capMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.ht_capMap

#check TopComb.CliffordBundle.symbol_comap
/-- info: 'TopComb.CliffordBundle.symbol_comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.symbol_comap

#check TopComb.CliffordBundle.eq_zero_of_evenPull_pullMap
/-- info: 'TopComb.CliffordBundle.eq_zero_of_evenPull_pullMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.eq_zero_of_evenPull_pullMap

#check TopComb.CliffordBundle.IsClass.comap
/-- info: 'TopComb.CliffordBundle.IsClass.comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.IsClass.comap

#check TopComb.CliffordBundle.exists_isClass_model
/-- info: 'TopComb.CliffordBundle.exists_isClass_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.exists_isClass_model

#check TopComb.CliffordBundle.exists_isClass_point
/-- info: 'TopComb.CliffordBundle.exists_isClass_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.exists_isClass_point

/-! ### RealSquares -/

#check TopComb.CliffordBundle.IsRealForm.ext
/-- info: 'TopComb.CliffordBundle.IsRealForm.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.IsRealForm.ext

#check TopComb.CliffordBundle.inclI_apply
/-- info: 'TopComb.CliffordBundle.inclI_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.inclI_apply

#check TopComb.CliffordBundle.pair_cl
/-- info: 'TopComb.CliffordBundle.pair_cl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.pair_cl

#check TopComb.CliffordBundle.IsRealForm.pullback
/-- info: 'TopComb.CliffordBundle.IsRealForm.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.IsRealForm.pullback

#check TopComb.CliffordBundle.vecCol_add
/-- info: 'TopComb.CliffordBundle.vecCol_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.vecCol_add

#check TopComb.CliffordBundle.vecCol_smul
/-- info: 'TopComb.CliffordBundle.vecCol_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.vecCol_smul

#check TopComb.CliffordBundle.vecCol_neg
/-- info: 'TopComb.CliffordBundle.vecCol_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.vecCol_neg

#check TopComb.CliffordBundle.kronecker_mul_vecCol
/-- info: 'TopComb.CliffordBundle.kronecker_mul_vecCol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.kronecker_mul_vecCol

#check TopComb.CliffordBundle.conjTranspose_vecCol_mul
/-- info: 'TopComb.CliffordBundle.conjTranspose_vecCol_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.conjTranspose_vecCol_mul

#check TopComb.CliffordBundle.transpose_complexify_gr
/-- info: 'TopComb.CliffordBundle.transpose_complexify_gr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.transpose_complexify_gr

#check TopComb.CliffordBundle.transpose_complexify_cl
/-- info: 'TopComb.CliffordBundle.transpose_complexify_cl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.transpose_complexify_cl

#check TopComb.CliffordBundle.trace_complexify_pr
/-- info: 'TopComb.CliffordBundle.trace_complexify_pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.trace_complexify_pr

#check TopComb.CliffordBundle.isVacuum_squareVacuum
/-- info: 'TopComb.CliffordBundle.isVacuum_squareVacuum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.isVacuum_squareVacuum

/-! ### RealClasses -/

#check TopComb.CliffordBundle.nondeg_of_pullback
/-- info: 'TopComb.CliffordBundle.nondeg_of_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.nondeg_of_pullback

#check TopComb.CliffordBundle.IsVacuum.pullback
/-- info: 'TopComb.CliffordBundle.IsVacuum.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.IsVacuum.pullback

#check TopComb.CliffordBundle.IsVacuum.isClass_classSeries
/-- info: 'TopComb.CliffordBundle.IsVacuum.isClass_classSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.IsVacuum.isClass_classSeries

#check TopComb.CliffordBundle.isClass_square
/-- info: 'TopComb.CliffordBundle.isClass_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.isClass_square

#check TopComb.CliffordBundle.nondeg_complexify
/-- info: 'TopComb.CliffordBundle.nondeg_complexify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.nondeg_complexify

#check TopComb.CliffordBundle.exists_isClass_complexify_of_isRealForm
/-- info: 'TopComb.CliffordBundle.exists_isClass_complexify_of_isRealForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.exists_isClass_complexify_of_isRealForm

#check TopComb.CliffordBundle.isRealForm_complexify
/-- info: 'TopComb.CliffordBundle.isRealForm_complexify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.isRealForm_complexify

#check TopComb.CliffordBundle.exists_isClass_complexify
/-- info: 'TopComb.CliffordBundle.exists_isClass_complexify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordBundle.exists_isClass_complexify
