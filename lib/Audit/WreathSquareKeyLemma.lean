module

import TopComb.WreathSquare.TowerClasses

/-! # Axiom audit of the library: the bundles over the iterated spaces `(X × X × S^k)/±`

Prints the statements on the bundles of rank `2^m` over the iterated spaces `WreathTower k m`: their
total Stiefel–Whitney classes, the Key Lemma on the classes of top degree, and the dual classes of
large degree that are not zero. Checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/WreathSquareKeyLemma.lean`. -/

#check TopComb.ProjectionBundle.HasRank.totalSW_congr
/-- info: 'TopComb.ProjectionBundle.HasRank.totalSW_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.totalSW_congr

#check TopComb.ProjectionBundle.HasRank.totalSW_wreath_copies
/-- info: 'TopComb.ProjectionBundle.HasRank.totalSW_wreath_copies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.totalSW_wreath_copies

#check TopComb.WreathTower.bundle_succ
/-- info: 'TopComb.WreathTower.bundle_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.bundle_succ

#check TopComb.WreathTower.hasRank_bundle
/-- info: 'TopComb.WreathTower.hasRank_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.hasRank_bundle

#check TopComb.WreathTower.lineBundle_succ_zero
/-- info: 'TopComb.WreathTower.lineBundle_succ_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.lineBundle_succ_zero

#check TopComb.WreathTower.lineBundle_succ_succ
/-- info: 'TopComb.WreathTower.lineBundle_succ_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.lineBundle_succ_succ

#check TopComb.WreathTower.hasRank_lineBundle
/-- info: 'TopComb.WreathTower.hasRank_lineBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.hasRank_lineBundle

#check TopComb.WreathTower.totalSW_bundle_succ
/-- info: 'TopComb.WreathTower.totalSW_bundle_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.totalSW_bundle_succ

#check TopComb.WreathTower.totalSW_lineBundle_zero
/-- info: 'TopComb.WreathTower.totalSW_lineBundle_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.totalSW_lineBundle_zero

#check TopComb.WreathTower.totalSW_lineBundle_succ
/-- info: 'TopComb.WreathTower.totalSW_lineBundle_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.totalSW_lineBundle_succ

#check TopComb.odd_intChoose_add_two_pow_mul_iff
/-- info: 'TopComb.odd_intChoose_add_two_pow_mul_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.odd_intChoose_add_two_pow_mul_iff

#check TopComb.odd_intChoose_natCast_add_two_pow_mul
/-- info: 'TopComb.odd_intChoose_natCast_add_two_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.odd_intChoose_natCast_add_two_pow_mul

#check TopComb.odd_intChoose_neg_one
/-- info: 'TopComb.odd_intChoose_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.odd_intChoose_neg_one

#check TopComb.Height.pow_succ_eq_zero
/-- info: 'TopComb.Height.pow_succ_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.pow_succ_eq_zero

#check TopComb.Height.one_add_pow_two_pow
/-- info: 'TopComb.Height.one_add_pow_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.one_add_pow_two_pow

#check TopComb.Height.exists_apply_ne_zero_of_mul
/-- info: 'TopComb.Height.exists_apply_ne_zero_of_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.exists_apply_ne_zero_of_mul

#check TopComb.ProjectionBundle.HasRank.totalSW_pow_two_pow
/-- info: 'TopComb.ProjectionBundle.HasRank.totalSW_pow_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.totalSW_pow_two_pow

#check TopComb.ProjectionBundle.HasRank.coe_totalSWUnit
/-- info: 'TopComb.ProjectionBundle.HasRank.coe_totalSWUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.coe_totalSWUnit

#check TopComb.ProjectionBundle.HasRank.dualSW_copies_eq
/-- info: 'TopComb.ProjectionBundle.HasRank.dualSW_copies_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.dualSW_copies_eq

#check TopComb.ProjectionBundle.HasRank.dualSW_eq_inv
/-- info: 'TopComb.ProjectionBundle.HasRank.dualSW_eq_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.dualSW_eq_inv

#check TopComb.ProjectionBundle.HasRank.normalizedSW_eq_zero
/-- info: 'TopComb.ProjectionBundle.HasRank.normalizedSW_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.normalizedSW_eq_zero

#check TopComb.ProjectionBundle.HasRank.totalSW_wreath_mul_pow_apply
/-- info: 'TopComb.ProjectionBundle.HasRank.totalSW_wreath_mul_pow_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.totalSW_wreath_mul_pow_apply

#check TopComb.ProjectionBundle.HasRank.totalSW_wreath_mul_pow_apply_ne_zero
/-- info: 'TopComb.ProjectionBundle.HasRank.totalSW_wreath_mul_pow_apply_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.totalSW_wreath_mul_pow_apply_ne_zero

#check TopComb.ProjectionBundle.IsWreathPair.prod
/-- info: 'TopComb.ProjectionBundle.IsWreathPair.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.IsWreathPair.prod

#check TopComb.WreathTower.sumRank_eq
/-- info: 'TopComb.WreathTower.sumRank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.sumRank_eq

#check TopComb.WreathTower.totalSW_pow_mul_prod_apply_ne_zero
/-- info: 'TopComb.WreathTower.totalSW_pow_mul_prod_apply_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.totalSW_pow_mul_prod_apply_ne_zero

#check TopComb.WreathTower.bundlePow_natCast
/-- info: 'TopComb.WreathTower.bundlePow_natCast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.bundlePow_natCast

#check TopComb.WreathTower.bundlePow_mul_lineProduct_apply_ne_zero
/-- info: 'TopComb.WreathTower.bundlePow_mul_lineProduct_apply_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.bundlePow_mul_lineProduct_apply_ne_zero

#check TopComb.WreathTower.odd_choose_neg_one
/-- info: 'TopComb.WreathTower.odd_choose_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.odd_choose_neg_one

#check TopComb.WreathTower.odd_choose_neg
/-- info: 'TopComb.WreathTower.odd_choose_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.odd_choose_neg

#check TopComb.WreathTower.odd_choose_add_mul_two_pow
/-- info: 'TopComb.WreathTower.odd_choose_add_mul_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.odd_choose_add_mul_two_pow

#check TopComb.WreathTower.bundlePow_neg_one_mul_apply_ne_zero
/-- info: 'TopComb.WreathTower.bundlePow_neg_one_mul_apply_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.bundlePow_neg_one_mul_apply_ne_zero

#check TopComb.WreathTower.bundlePow_neg_mul_apply_ne_zero
/-- info: 'TopComb.WreathTower.bundlePow_neg_mul_apply_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.bundlePow_neg_mul_apply_ne_zero

#check TopComb.WreathTower.bundlePow_apply_ne_zero
/-- info: 'TopComb.WreathTower.bundlePow_apply_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.bundlePow_apply_ne_zero

#check TopComb.WreathTower.lineProduct_apply_eq_zero
/-- info: 'TopComb.WreathTower.lineProduct_apply_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.lineProduct_apply_eq_zero

#check TopComb.WreathTower.exists_dualSW_bundle_ne_zero
/-- info: 'TopComb.WreathTower.exists_dualSW_bundle_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.exists_dualSW_bundle_ne_zero

#check TopComb.WreathTower.exists_dualSW_copies_bundle_ne_zero
/-- info: 'TopComb.WreathTower.exists_dualSW_copies_bundle_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.exists_dualSW_copies_bundle_ne_zero
