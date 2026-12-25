module

import TopComb.WreathSquare.TowerIdeals
import TopComb.WreathSquare.TowerSumPairs

/-!
Axiom audit of the library: the polynomial part of the cohomology ring of the iterated spaces
`(X × X × S^k)/±`, its complement, the reduction to the polynomial
part, and nonzero dual Stiefel–Whitney classes of the bundles over these spaces and their products.
-/

#check @TopComb.TruncatedPolynomialRing.mem_span_iff
/-- info: 'TopComb.TruncatedPolynomialRing.mem_span_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TruncatedPolynomialRing.mem_span_iff

#check @TopComb.TruncatedPolynomialRing.basis
/-- info: 'TopComb.TruncatedPolynomialRing.basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TruncatedPolynomialRing.basis

#check @TopComb.TruncatedPolynomialRing.lift
/-- info: 'TopComb.TruncatedPolynomialRing.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TruncatedPolynomialRing.lift

#check @TopComb.TruncatedPolynomialRing.algHom_ext
/-- info: 'TopComb.TruncatedPolynomialRing.algHom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TruncatedPolynomialRing.algHom_ext

#check @TopComb.TruncatedPolynomialRing.finrank_eq
/-- info: 'TopComb.TruncatedPolynomialRing.finrank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TruncatedPolynomialRing.finrank_eq

#check @TopComb.TruncatedPolynomialRing.adjoin_toSubmodule
/-- info: 'TopComb.TruncatedPolynomialRing.adjoin_toSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TruncatedPolynomialRing.adjoin_toSubmodule

#check @TopComb.TruncatedPolynomialRing.equivAdjoin
/-- info: 'TopComb.TruncatedPolynomialRing.equivAdjoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TruncatedPolynomialRing.equivAdjoin

#check @TopComb.WreathSquare.SplitBasis.wreath
/-- info: 'TopComb.WreathSquare.SplitBasis.wreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.SplitBasis.wreath

#check @TopComb.WreathSquare.SplitBasis.le_deg_wreath
/-- info: 'TopComb.WreathSquare.SplitBasis.le_deg_wreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.SplitBasis.le_deg_wreath

#check @TopComb.WreathSquare.SplitBasis.IsMultiplicative.wreath
/-- info: 'TopComb.WreathSquare.SplitBasis.IsMultiplicative.wreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.SplitBasis.IsMultiplicative.wreath

#check @TopComb.WreathSquare.SplitBasis.IsMultiplicative.powerOp_mem_stable
/-- info: 'TopComb.WreathSquare.SplitBasis.IsMultiplicative.powerOp_mem_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.SplitBasis.IsMultiplicative.powerOp_mem_stable

#check @TopComb.WreathSquare.SplitBasis.IsMonomialBasis.wreath
/-- info: 'TopComb.WreathSquare.SplitBasis.IsMonomialBasis.wreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.SplitBasis.IsMonomialBasis.wreath

#check @TopComb.WreathSquare.SplitBasis.IsMonomialBasis.reduction_powerOp
/-- info: 'TopComb.WreathSquare.SplitBasis.IsMonomialBasis.reduction_powerOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.SplitBasis.IsMonomialBasis.reduction_powerOp

#check @TopComb.WreathTower.towerBasis
/-- info: 'TopComb.WreathTower.towerBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.towerBasis

#check @TopComb.WreathTower.generator
/-- info: 'TopComb.WreathTower.generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.generator

#check @TopComb.WreathTower.gen_zero
/-- info: 'TopComb.WreathTower.gen_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.gen_zero

#check @TopComb.WreathTower.gen_succ
/-- info: 'TopComb.WreathTower.gen_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.gen_succ

#check @TopComb.WreathTower.monomialSubalgebra_toSubmodule
/-- info: 'TopComb.WreathTower.monomialSubalgebra_toSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.monomialSubalgebra_toSubmodule

#check @TopComb.WreathTower.monomialSubalgebraEquiv
/-- info: 'TopComb.WreathTower.monomialSubalgebraEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.monomialSubalgebraEquiv

#check @TopComb.WreathTower.monomialSubalgebraEquiv_gen
/-- info: 'TopComb.WreathTower.monomialSubalgebraEquiv_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.monomialSubalgebraEquiv_gen

#check @TopComb.WreathTower.isCompl_complement
/-- info: 'TopComb.WreathTower.isCompl_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.isCompl_complement

#check @TopComb.WreathTower.mul_mem_complement
/-- info: 'TopComb.WreathTower.mul_mem_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.mul_mem_complement

#check @TopComb.WreathTower.component_mem_complement
/-- info: 'TopComb.WreathTower.component_mem_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.component_mem_complement

#check @TopComb.WreathTower.component_mem_monomialSubalgebra
/-- info: 'TopComb.WreathTower.component_mem_monomialSubalgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.component_mem_monomialSubalgebra

#check @TopComb.WreathTower.finrank_monomialSubalgebra
/-- info: 'TopComb.WreathTower.finrank_monomialSubalgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.finrank_monomialSubalgebra

#check @TopComb.WreathTower.stableSubalgebra
/-- info: 'TopComb.WreathTower.stableSubalgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.stableSubalgebra

#check @TopComb.WreathTower.monomialSubalgebra_le_stableSubalgebra
/-- info: 'TopComb.WreathTower.monomialSubalgebra_le_stableSubalgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.monomialSubalgebra_le_stableSubalgebra

#check @TopComb.WreathTower.reduction
/-- info: 'TopComb.WreathTower.reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.reduction

#check @TopComb.WreathTower.reduction_eq_zero_iff
/-- info: 'TopComb.WreathTower.reduction_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.reduction_eq_zero_iff

#check @TopComb.WreathTower.reduction_mul
/-- info: 'TopComb.WreathTower.reduction_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.reduction_mul

#check @TopComb.WreathTower.stableReduction
/-- info: 'TopComb.WreathTower.stableReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.stableReduction

#check @TopComb.WreathTower.mul_mem_complement_of_mem_stable
/-- info: 'TopComb.WreathTower.mul_mem_complement_of_mem_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.mul_mem_complement_of_mem_stable

#check @TopComb.WreathTower.cls_mem_stableSubalgebra
/-- info: 'TopComb.WreathTower.cls_mem_stableSubalgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.cls_mem_stableSubalgebra

#check @TopComb.WreathTower.cls_mul_mem_complement
/-- info: 'TopComb.WreathTower.cls_mul_mem_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.cls_mul_mem_complement

#check @TopComb.WreathTower.existsUnique_polynomial
/-- info: 'TopComb.WreathTower.existsUnique_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.existsUnique_polynomial

#check @TopComb.WreathTower.transferSphere_mul_transferProd_eq_topMonomial
/-- info: 'TopComb.WreathTower.transferSphere_mul_transferProd_eq_topMonomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.transferSphere_mul_transferProd_eq_topMonomial

#check @TopComb.WreathTower.gen_mul_mixedTransfer
/-- info: 'TopComb.WreathTower.gen_mul_mixedTransfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.gen_mul_mixedTransfer

#check @TopComb.WreathTower.not_exists_ideal_isCompl
/-- info: 'TopComb.WreathTower.not_exists_ideal_isCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.not_exists_ideal_isCompl

#check @TopComb.WreathTower.exists_mul_notMem_complement
/-- info: 'TopComb.WreathTower.exists_mul_notMem_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.exists_mul_notMem_complement

#check @TopComb.WreathTower.monomialSubalgebra_eq_top
/-- info: 'TopComb.WreathTower.monomialSubalgebra_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.monomialSubalgebra_eq_top

#check @TopComb.WreathTower.coeff_wreathPoly
/-- info: 'TopComb.WreathTower.coeff_wreathPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.coeff_wreathPoly

#check @TopComb.WreathTower.coeff_powPoly
/-- info: 'TopComb.WreathTower.coeff_powPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.coeff_powPoly

#check @TopComb.WreathTower.reduction_component
/-- info: 'TopComb.WreathTower.reduction_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.reduction_component

#check @TopComb.WreathTower.reduction_totalSW_wreath
/-- info: 'TopComb.WreathTower.reduction_totalSW_wreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.reduction_totalSW_wreath

#check @TopComb.WreathTower.totalSW_pow_mem_stableSubalgebra
/-- info: 'TopComb.WreathTower.totalSW_pow_mem_stableSubalgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.totalSW_pow_mem_stableSubalgebra

#check @TopComb.WreathTower.reduction_totalSW_pow
/-- info: 'TopComb.WreathTower.reduction_totalSW_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.reduction_totalSW_pow

#check @TopComb.WreathTower.totalSW_pow_apply_ne_zero
/-- info: 'TopComb.WreathTower.totalSW_pow_apply_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.totalSW_pow_apply_ne_zero

#check @TopComb.WreathTower.dualSW_copies_bundle_weight_ne_zero
/-- info: 'TopComb.WreathTower.dualSW_copies_bundle_weight_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_copies_bundle_weight_ne_zero

#check @TopComb.WreathTower.dualSW_bundle_topDegree_ne_zero
/-- info: 'TopComb.WreathTower.dualSW_bundle_topDegree_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_bundle_topDegree_ne_zero

#check @TopComb.WreathTower.dualSW_bundle_mul_two_pow_ne_zero
/-- info: 'TopComb.WreathTower.dualSW_bundle_mul_two_pow_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_bundle_mul_two_pow_ne_zero

#check @TopComb.WreathTower.dualSW_bundle_of_even_ne_zero
/-- info: 'TopComb.WreathTower.dualSW_bundle_of_even_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_bundle_of_even_ne_zero

#check @TopComb.WreathTower.dualSW_copies_bundle_topDegree_ne_zero
/-- info: 'TopComb.WreathTower.dualSW_copies_bundle_topDegree_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_copies_bundle_topDegree_ne_zero

#check @TopComb.WreathTower.dualSW_copies_bundle_ne_zero
/-- info: 'TopComb.WreathTower.dualSW_copies_bundle_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_copies_bundle_ne_zero

#check @TopComb.WreathTower.dualSW_copies_bundle_of_two_pow_mul_ne_zero
/-- info: 'TopComb.WreathTower.dualSW_copies_bundle_of_two_pow_mul_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_copies_bundle_of_two_pow_mul_ne_zero

#check @TopComb.WreathTower.dualSW_copies_bundle_of_two_pow_mul_sub_ne_zero
/-- info: 'TopComb.WreathTower.dualSW_copies_bundle_of_two_pow_mul_sub_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_copies_bundle_of_two_pow_mul_sub_ne_zero

#check @TopComb.Height.exists_linearMap_crossRing
/-- info: 'TopComb.Height.exists_linearMap_crossRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.exists_linearMap_crossRing

#check @TopComb.Height.sum_crossRing_ne_zero
/-- info: 'TopComb.Height.sum_crossRing_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.sum_crossRing_ne_zero

#check @TopComb.ProjectionBundle.HasRank.dualSW_prodSum_ne_zero
/-- info: 'TopComb.ProjectionBundle.HasRank.dualSW_prodSum_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.dualSW_prodSum_ne_zero

#check @TopComb.ProjectionBundle.HasRank.dualSW_copies_prodSum_ne_zero
/-- info: 'TopComb.ProjectionBundle.HasRank.dualSW_copies_prodSum_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.dualSW_copies_prodSum_ne_zero

#check @TopComb.WreathTower.digitBundle
/-- info: 'TopComb.WreathTower.digitBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.digitBundle

#check @TopComb.WreathTower.hasRank_digitBundle
/-- info: 'TopComb.WreathTower.hasRank_digitBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.hasRank_digitBundle

#check @TopComb.WreathTower.dualSW_copies_sumBundle_ne_zero
/-- info: 'TopComb.WreathTower.dualSW_copies_sumBundle_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_copies_sumBundle_ne_zero

#check @TopComb.WreathTower.dualSW_digitBundle_of_two_pow_ne_zero
/-- info: 'TopComb.WreathTower.dualSW_digitBundle_of_two_pow_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_digitBundle_of_two_pow_ne_zero

#check @TopComb.WreathTower.dualSW_digitBundle_ne_zero
/-- info: 'TopComb.WreathTower.dualSW_digitBundle_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_digitBundle_ne_zero

#check @TopComb.WreathTower.dualSW_digitBundle_of_even_ne_zero
/-- info: 'TopComb.WreathTower.dualSW_digitBundle_of_even_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_digitBundle_of_even_ne_zero

#check @TopComb.WreathTower.dualSW_copies_digitBundle_of_two_pow_ne_zero
/-- info: 'TopComb.WreathTower.dualSW_copies_digitBundle_of_two_pow_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_copies_digitBundle_of_two_pow_ne_zero

#check @TopComb.WreathTower.totalSW_bundle_pow_eq_one
/-- info: 'TopComb.WreathTower.totalSW_bundle_pow_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.totalSW_bundle_pow_eq_one

#check @TopComb.WreathTower.totalSW_copies_digitBundle_eq_one
/-- info: 'TopComb.WreathTower.totalSW_copies_digitBundle_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.totalSW_copies_digitBundle_eq_one

#check @TopComb.WreathTower.dualSW_copies_digitBundle_ne_zero
/-- info: 'TopComb.WreathTower.dualSW_copies_digitBundle_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_copies_digitBundle_ne_zero

#check @TopComb.WreathTower.dualSW_copies_digitBundle_of_two_pow_mul_ne_zero
/-- info: 'TopComb.WreathTower.dualSW_copies_digitBundle_of_two_pow_mul_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_copies_digitBundle_of_two_pow_mul_ne_zero

#check @TopComb.WreathTower.dualSW_copies_digitBundle_printed_ne_zero
/-- info: 'TopComb.WreathTower.dualSW_copies_digitBundle_printed_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_copies_digitBundle_printed_ne_zero

#check @TopComb.WreathTower.dualSW_regularSkewBundle_ne_zero
/-- info: 'TopComb.WreathTower.dualSW_regularSkewBundle_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_regularSkewBundle_ne_zero

#check @TopComb.WreathTower.dualSW_regularSkewBundle_of_eq_two
/-- info: 'TopComb.WreathTower.dualSW_regularSkewBundle_of_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_regularSkewBundle_of_eq_two

#check @TopComb.WreathTower.dualSW_regularSkewBundle_of_two_pow_two
/-- info: 'TopComb.WreathTower.dualSW_regularSkewBundle_of_two_pow_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_regularSkewBundle_of_two_pow_two

#check @TopComb.WreathTower.dualSW_regularSkewBundle_two
/-- info: 'TopComb.WreathTower.dualSW_regularSkewBundle_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_regularSkewBundle_two

#check @TopComb.WreathTower.dualSW_regularSkewBundle_of_two_pow
/-- info: 'TopComb.WreathTower.dualSW_regularSkewBundle_of_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_regularSkewBundle_of_two_pow

#check @TopComb.WreathTower.dualSW_regularSkewBundle_mul_div_two
/-- info: 'TopComb.WreathTower.dualSW_regularSkewBundle_mul_div_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_regularSkewBundle_mul_div_two

#check @TopComb.WreathTower.dualSW_regularSkewBundle
/-- info: 'TopComb.WreathTower.dualSW_regularSkewBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_regularSkewBundle

#check @TopComb.WreathTower.dualSW_regularSkewBundle_of_even
/-- info: 'TopComb.WreathTower.dualSW_regularSkewBundle_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_regularSkewBundle_of_even

#check @TopComb.WreathTower.dualSW_regularSkewBundle_of_even_printed
/-- info: 'TopComb.WreathTower.dualSW_regularSkewBundle_of_even_printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.dualSW_regularSkewBundle_of_even_printed
