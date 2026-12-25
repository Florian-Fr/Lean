module

import TopComb.RegularMaps.Complex
import TopComb.WreathSquare.TowerQuotient

/-! # Axiom audit of the library: complex regular and complex skew maps

Prints the statements on the lower bounds for complex `k`-regular and complex `ℓ`-skew maps, on the
dual Stiefel–Whitney classes behind them, and on the iterated spaces as orbit spaces of products of
spheres. Checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`
(in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/RegularMapsComplex.lean`. -/

#check TopComb.WreathTower.odd_choose_neg_two
/-- info: 'TopComb.WreathTower.odd_choose_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.odd_choose_neg_two

#check TopComb.WreathTower.odd_choose_neg_two_mul
/-- info: 'TopComb.WreathTower.odd_choose_neg_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.odd_choose_neg_two_mul

#check TopComb.WreathTower.bundlePow_neg_two_mul_apply_ne_zero
/-- info: 'TopComb.WreathTower.bundlePow_neg_two_mul_apply_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.bundlePow_neg_two_mul_apply_ne_zero

#check TopComb.WreathTower.bundlePow_neg_two_mul_mul_apply_ne_zero
/-- info: 'TopComb.WreathTower.bundlePow_neg_two_mul_mul_apply_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.bundlePow_neg_two_mul_mul_apply_ne_zero

#check TopComb.WreathTower.exists_dualSW_two_copies_bundle_ne_zero
/-- info: 'TopComb.WreathTower.exists_dualSW_two_copies_bundle_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.exists_dualSW_two_copies_bundle_ne_zero

#check TopComb.WreathTower.exists_dualSW_two_mul_copies_bundle_ne_zero
/-- info: 'TopComb.WreathTower.exists_dualSW_two_mul_copies_bundle_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.exists_dualSW_two_mul_copies_bundle_ne_zero

#check TopComb.RegularMaps.affineIndependentOver_mk'_iff
/-- info: 'TopComb.RegularMaps.affineIndependentOver_mk'_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.affineIndependentOver_mk'_iff

#check TopComb.RegularMaps.IsComplexRegular
/-- info: 'TopComb.RegularMaps.IsComplexRegular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.IsComplexRegular

#check TopComb.RegularMaps.IsComplexSkew
/-- info: 'TopComb.RegularMaps.IsComplexSkew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.IsComplexSkew

#check TopComb.RegularMaps.IsComplexRegular.isRegular
/-- info: 'TopComb.RegularMaps.IsComplexRegular.isRegular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.IsComplexRegular.isRegular

#check TopComb.RegularMaps.IsComplexSkew.isSkew
/-- info: 'TopComb.RegularMaps.IsComplexSkew.isSkew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.IsComplexSkew.isSkew

#check TopComb.RegularMaps.isComplexSkew_iff
/-- info: 'TopComb.RegularMaps.isComplexSkew_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.isComplexSkew_iff

#check TopComb.RegularMaps.IsComplexSkewEmbedding
/-- info: 'TopComb.RegularMaps.IsComplexSkewEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.IsComplexSkewEmbedding

#check TopComb.RegularMaps.IsComplexSkewEmbedding.isComplexSkew
/-- info: 'TopComb.RegularMaps.IsComplexSkewEmbedding.isComplexSkew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.IsComplexSkewEmbedding.isComplexSkew

#check TopComb.RegularMaps.HasDualBundle.le_finrank_of_complex
/-- info: 'TopComb.RegularMaps.HasDualBundle.le_finrank_of_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.HasDualBundle.le_finrank_of_complex

#check TopComb.RegularMaps.hasDualBundle_two
/-- info: 'TopComb.RegularMaps.hasDualBundle_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.hasDualBundle_two

#check TopComb.RegularMaps.hasDualBundle_two_mul
/-- info: 'TopComb.RegularMaps.hasDualBundle_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.hasDualBundle_two_mul

#check TopComb.RegularMaps.le_finrank_of_isComplexRegular
/-- info: 'TopComb.RegularMaps.le_finrank_of_isComplexRegular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.le_finrank_of_isComplexRegular

#check TopComb.RegularMaps.le_finrank_of_isComplexSkew
/-- info: 'TopComb.RegularMaps.le_finrank_of_isComplexSkew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.le_finrank_of_isComplexSkew

#check TopComb.RegularMaps.not_isComplexRegular
/-- info: 'TopComb.RegularMaps.not_isComplexRegular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isComplexRegular

#check TopComb.RegularMaps.not_isComplexSkew
/-- info: 'TopComb.RegularMaps.not_isComplexSkew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isComplexSkew

#check TopComb.RegularMaps.not_isComplexSkewEmbedding
/-- info: 'TopComb.RegularMaps.not_isComplexSkewEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isComplexSkewEmbedding

#check TopComb.RegularMaps.isComplexRegular_two
/-- info: 'TopComb.RegularMaps.isComplexRegular_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.isComplexRegular_two

#check TopComb.RegularMaps.exists_isComplexRegular_two_iff
/-- info: 'TopComb.RegularMaps.exists_isComplexRegular_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.exists_isComplexRegular_two_iff

#check TopComb.WreathTower.pair_smul
/-- info: 'TopComb.WreathTower.pair_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.pair_smul

#check TopComb.WreathTower.swap_mul_pair_smul
/-- info: 'TopComb.WreathTower.swap_mul_pair_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.swap_mul_pair_smul

#check TopComb.WreathTower.orbitProj_eq_iff
/-- info: 'TopComb.WreathTower.orbitProj_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.orbitProj_eq_iff

#check TopComb.WreathTower.homeomorphOrbitSpace
/-- info: 'TopComb.WreathTower.homeomorphOrbitSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.homeomorphOrbitSpace

#check TopComb.WreathTower.homeomorphOrbitSpace_mk
/-- info: 'TopComb.WreathTower.homeomorphOrbitSpace_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.homeomorphOrbitSpace_mk
