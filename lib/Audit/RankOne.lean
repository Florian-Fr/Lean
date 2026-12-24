module

import TopComb.CompactLie.RankOneClassify
import TopComb.TransformationGroups.FreeActionsSpheresLie

/-! # Axiom audit of the library: compact Lie groups without `ℤ_p ⊕ ℤ_p`

Prints the results on compact Lie groups of rank one and on Theorem III.8.5 of Bredon's
*Introduction to Compact Transformation Groups* and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/RankOne.lean`. -/

#check TopComb.RankOne.pow_apply_of_sq
/-- info: 'TopComb.RankOne.pow_apply_of_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.pow_apply_of_sq

#check TopComb.RankOne.exp_smul_apply_of_sq
/-- info: 'TopComb.RankOne.exp_smul_apply_of_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exp_smul_apply_of_sq

#check TopComb.RankOne.exp_smul_apply_of_eq_zero
/-- info: 'TopComb.RankOne.exp_smul_apply_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exp_smul_apply_of_eq_zero

#check TopComb.RankOne.continuous_lieExp_smul
/-- info: 'TopComb.RankOne.continuous_lieExp_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.continuous_lieExp_smul

#check TopComb.RankOne.lieExp_add_smul'
/-- info: 'TopComb.RankOne.lieExp_add_smul'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.lieExp_add_smul'

#check TopComb.RankOne.commute_lieExp_smul
/-- info: 'TopComb.RankOne.commute_lieExp_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.commute_lieExp_smul

#check TopComb.RankOne.lieExp_smul_pow
/-- info: 'TopComb.RankOne.lieExp_smul_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.lieExp_smul_pow

#check TopComb.RankOne.finrank_le_one_of_noKleinFour
/-- info: 'TopComb.RankOne.finrank_le_one_of_noKleinFour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.finrank_le_one_of_noKleinFour

#check TopComb.RankOne.eq_zero_of_finrank_eq_zero
/-- info: 'TopComb.RankOne.eq_zero_of_finrank_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.eq_zero_of_finrank_eq_zero

#check TopComb.RankOne.exists_generator
/-- info: 'TopComb.RankOne.exists_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exists_generator

#check TopComb.RankOne.exists_eq_smul_of_lie_eq_zero
/-- info: 'TopComb.RankOne.exists_eq_smul_of_lie_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exists_eq_smul_of_lie_eq_zero

#check TopComb.RankOne.exists_sq_eq_neg_smul
/-- info: 'TopComb.RankOne.exists_sq_eq_neg_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exists_sq_eq_neg_smul

#check TopComb.RankOne.finiteDimensional_lieAlgebra
/-- info: 'TopComb.RankOne.finiteDimensional_lieAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.finiteDimensional_lieAlgebra

#check TopComb.RankOne.adL_apply
/-- info: 'TopComb.RankOne.adL_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.adL_apply

#check TopComb.RankOne.Ad_lieExp_smul_apply
/-- info: 'TopComb.RankOne.Ad_lieExp_smul_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.Ad_lieExp_smul_apply

#check TopComb.RankOne.Ad_lieExp_smul_apply_of_lie_lie
/-- info: 'TopComb.RankOne.Ad_lieExp_smul_apply_of_lie_lie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.Ad_lieExp_smul_apply_of_lie_lie

#check TopComb.RankOne.IsCircleGenerator.lieExp_two_pi
/-- info: 'TopComb.RankOne.IsCircleGenerator.lieExp_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.IsCircleGenerator.lieExp_two_pi

#check TopComb.RankOne.IsCircleGenerator.lieExp_pi_ne_one
/-- info: 'TopComb.RankOne.IsCircleGenerator.lieExp_pi_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.IsCircleGenerator.lieExp_pi_ne_one

#check TopComb.RankOne.IsCircleGenerator.ne_zero
/-- info: 'TopComb.RankOne.IsCircleGenerator.ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.IsCircleGenerator.ne_zero

#check TopComb.RankOne.exists_isInvariantInnerProduct
/-- info: 'TopComb.RankOne.exists_isInvariantInnerProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exists_isInvariantInnerProduct

#check TopComb.RankOne.IsInvariantInnerProduct.nonneg
/-- info: 'TopComb.RankOne.IsInvariantInnerProduct.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.IsInvariantInnerProduct.nonneg

#check TopComb.RankOne.IsInvariantInnerProduct.eq_zero_of_self
/-- info: 'TopComb.RankOne.IsInvariantInnerProduct.eq_zero_of_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.IsInvariantInnerProduct.eq_zero_of_self

#check TopComb.RankOne.IsInvariantInnerProduct.self_lie
/-- info: 'TopComb.RankOne.IsInvariantInnerProduct.self_lie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.IsInvariantInnerProduct.self_lie

#check TopComb.RankOne.exists_lie_lie_eq_smul
/-- info: 'TopComb.RankOne.exists_lie_lie_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exists_lie_lie_eq_smul

#check TopComb.RankOne.weight_eq_two
/-- info: 'TopComb.RankOne.weight_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.weight_eq_two

#check TopComb.RankOne.ad_skew
/-- info: 'TopComb.RankOne.ad_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.ad_skew

#check TopComb.RankOne.eq_zero_of_lie_eq_zero_of_orthogonal
/-- info: 'TopComb.RankOne.eq_zero_of_lie_eq_zero_of_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.eq_zero_of_lie_eq_zero_of_orthogonal

#check TopComb.RankOne.exists_triple
/-- info: 'TopComb.RankOne.exists_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exists_triple

#check TopComb.RankOne.hasDerivAt_exp_mul_mul_exp_neg
/-- info: 'TopComb.RankOne.hasDerivAt_exp_mul_mul_exp_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.hasDerivAt_exp_mul_mul_exp_neg

#check TopComb.RankOne.normSq_eq_one_of_mem_unitary
/-- info: 'TopComb.RankOne.normSq_eq_one_of_mem_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.normSq_eq_one_of_mem_unitary

#check TopComb.RankOne.exp_pi_smul_i
/-- info: 'TopComb.RankOne.exp_pi_smul_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exp_pi_smul_i

#check TopComb.RankOne.exists_exp_eq_of_mem_unitary
/-- info: 'TopComb.RankOne.exists_exp_eq_of_mem_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exists_exp_eq_of_mem_unitary

#check TopComb.RankOne.locallyPathConnectedSpace_unitary
/-- info: 'TopComb.RankOne.locallyPathConnectedSpace_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.locallyPathConnectedSpace_unitary

#check TopComb.RankOne.exp_mem_unitary
/-- info: 'TopComb.RankOne.exp_mem_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exp_mem_unitary

#check TopComb.RankOne.IsQuaternionTriple.K_ne_zero
/-- info: 'TopComb.RankOne.IsQuaternionTriple.K_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.IsQuaternionTriple.K_ne_zero

#check TopComb.RankOne.IsQuaternionTriple.eq_zero
/-- info: 'TopComb.RankOne.IsQuaternionTriple.eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.IsQuaternionTriple.eq_zero

#check TopComb.RankOne.IsQuaternionTriple.linearIndependent
/-- info: 'TopComb.RankOne.IsQuaternionTriple.linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.IsQuaternionTriple.linearIndependent

#check TopComb.RankOne.IsQuaternionTriple.basis_apply
/-- info: 'TopComb.RankOne.IsQuaternionTriple.basis_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.IsQuaternionTriple.basis_apply

#check TopComb.RankOne.quatLie_apply
/-- info: 'TopComb.RankOne.quatLie_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.quatLie_apply

#check TopComb.RankOne.re_lieQuat
/-- info: 'TopComb.RankOne.re_lieQuat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.re_lieQuat

#check TopComb.RankOne.quatLie_lieQuat
/-- info: 'TopComb.RankOne.quatLie_lieQuat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.quatLie_lieQuat

#check TopComb.RankOne.eq_of_quatLie_eq
/-- info: 'TopComb.RankOne.eq_of_quatLie_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.eq_of_quatLie_eq

#check TopComb.RankOne.lieQuat_quatLie
/-- info: 'TopComb.RankOne.lieQuat_quatLie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.lieQuat_quatLie

#check TopComb.RankOne.quatLie_commutator
/-- info: 'TopComb.RankOne.quatLie_commutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.quatLie_commutator

#check TopComb.RankOne.conjLie_apply
/-- info: 'TopComb.RankOne.conjLie_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.conjLie_apply

#check TopComb.RankOne.re_mul_mul_star
/-- info: 'TopComb.RankOne.re_mul_mul_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.re_mul_mul_star

#check TopComb.RankOne.conjLie_mul
/-- info: 'TopComb.RankOne.conjLie_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.conjLie_mul

#check TopComb.RankOne.conjLie_one
/-- info: 'TopComb.RankOne.conjLie_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.conjLie_one

#check TopComb.RankOne.continuous_conjLie
/-- info: 'TopComb.RankOne.continuous_conjLie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.continuous_conjLie

#check TopComb.RankOne.conjLie_exp
/-- info: 'TopComb.RankOne.conjLie_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.conjLie_exp

#check TopComb.RankOne.AdUnits_apply
/-- info: 'TopComb.RankOne.AdUnits_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.AdUnits_apply

#check TopComb.RankOne.continuous_AdUnits
/-- info: 'TopComb.RankOne.continuous_AdUnits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.continuous_AdUnits

#check TopComb.RankOne.discreteTopology_ker_AdUnits
/-- info: 'TopComb.RankOne.discreteTopology_ker_AdUnits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.discreteTopology_ker_AdUnits

#check TopComb.RankOne.exists_unitary_hom
/-- info: 'TopComb.RankOne.exists_unitary_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exists_unitary_hom

#check TopComb.RankOne.range_unitary_hom
/-- info: 'TopComb.RankOne.range_unitary_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.range_unitary_hom

#check TopComb.RankOne.NoRankTwo.noKleinFour
/-- info: 'TopComb.RankOne.NoRankTwo.noKleinFour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.NoRankTwo.noKleinFour

#check TopComb.RankOne.lieExp_conj_smul
/-- info: 'TopComb.RankOne.lieExp_conj_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.lieExp_conj_smul

#check TopComb.RankOne.isOpen_connectedComponent_one
/-- info: 'TopComb.RankOne.isOpen_connectedComponent_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.isOpen_connectedComponent_one

#check TopComb.RankOne.mem_connectedComponent_of_commute
/-- info: 'TopComb.RankOne.mem_connectedComponent_of_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.mem_connectedComponent_of_commute

#check TopComb.RankOne.Ad_eq_or_eq_neg_of_mem_normalizer
/-- info: 'TopComb.RankOne.Ad_eq_or_eq_neg_of_mem_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.Ad_eq_or_eq_neg_of_mem_normalizer

#check TopComb.RankOne.exists_mul_mem_normalizer
/-- info: 'TopComb.RankOne.exists_mul_mem_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exists_mul_mem_normalizer

#check TopComb.RankOne.commute_of_Ad_eq
/-- info: 'TopComb.RankOne.commute_of_Ad_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.commute_of_Ad_eq

#check TopComb.RankOne.connectedComponent_eq_of_abelian
/-- info: 'TopComb.RankOne.connectedComponent_eq_of_abelian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.connectedComponent_eq_of_abelian

#check TopComb.RankOne.IsQuaternionTriple.inner_eq
/-- info: 'TopComb.RankOne.IsQuaternionTriple.inner_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.IsQuaternionTriple.inner_eq

#check TopComb.RankOne.exists_cos_sin_eq
/-- info: 'TopComb.RankOne.exists_cos_sin_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exists_cos_sin_eq

#check TopComb.RankOne.exists_Ad_eq_lieExp_of_Ad_eq
/-- info: 'TopComb.RankOne.exists_Ad_eq_lieExp_of_Ad_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exists_Ad_eq_lieExp_of_Ad_eq

#check TopComb.RankOne.exists_Ad_eq_of_triple
/-- info: 'TopComb.RankOne.exists_Ad_eq_of_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exists_Ad_eq_of_triple

#check TopComb.RankOne.eq_connectedComponent_of_triple
/-- info: 'TopComb.RankOne.eq_connectedComponent_of_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.eq_connectedComponent_of_triple

#check TopComb.RankOne.nonempty_continuousMulEquiv_of_param
/-- info: 'TopComb.RankOne.nonempty_continuousMulEquiv_of_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.nonempty_continuousMulEquiv_of_param

#check TopComb.RankOne.exists_mem_Icc_sub_eq
/-- info: 'TopComb.RankOne.exists_mem_Icc_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exists_mem_Icc_sub_eq

#check TopComb.RankOne.dihParam_mul
/-- info: 'TopComb.RankOne.dihParam_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.dihParam_mul

#check TopComb.RankOne.dihParam_eq_iff
/-- info: 'TopComb.RankOne.dihParam_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.dihParam_eq_iff

#check TopComb.RankOne.continuous_dihParam
/-- info: 'TopComb.RankOne.continuous_dihParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.continuous_dihParam

#check TopComb.RankOne.cisQ_mem_unitary
/-- info: 'TopComb.RankOne.cisQ_mem_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.cisQ_mem_unitary

#check TopComb.RankOne.coe_cisU
/-- info: 'TopComb.RankOne.coe_cisU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.coe_cisU

#check TopComb.RankOne.coe_jU
/-- info: 'TopComb.RankOne.coe_jU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.coe_jU

#check TopComb.RankOne.cisU_mul
/-- info: 'TopComb.RankOne.cisU_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.cisU_mul

#check TopComb.RankOne.jU_mul_cisU
/-- info: 'TopComb.RankOne.jU_mul_cisU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.jU_mul_cisU

#check TopComb.RankOne.jU_mul_jU
/-- info: 'TopComb.RankOne.jU_mul_jU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.jU_mul_jU

#check TopComb.RankOne.continuous_cisU
/-- info: 'TopComb.RankOne.continuous_cisU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.continuous_cisU

#check TopComb.RankOne.cisU_eq_cisU_iff
/-- info: 'TopComb.RankOne.cisU_eq_cisU_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.cisU_eq_cisU_iff

#check TopComb.RankOne.cisU_ne_cisU_mul_jU
/-- info: 'TopComb.RankOne.cisU_ne_cisU_mul_jU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.cisU_ne_cisU_mul_jU

#check TopComb.RankOne.mem_circleSubgroup_iff
/-- info: 'TopComb.RankOne.mem_circleSubgroup_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.mem_circleSubgroup_iff

#check TopComb.RankOne.cisU_mem_circleSubgroup
/-- info: 'TopComb.RankOne.cisU_mem_circleSubgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.cisU_mem_circleSubgroup

#check TopComb.RankOne.circleSubgroup_le_normalizerCircle
/-- info: 'TopComb.RankOne.circleSubgroup_le_normalizerCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.circleSubgroup_le_normalizerCircle

#check TopComb.RankOne.jU_mem_normalizerCircle
/-- info: 'TopComb.RankOne.jU_mem_normalizerCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.jU_mem_normalizerCircle

#check TopComb.RankOne.exists_cisU_eq
/-- info: 'TopComb.RankOne.exists_cisU_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exists_cisU_eq

#check TopComb.RankOne.exists_cisU_eq_of_mem_normalizerCircle
/-- info: 'TopComb.RankOne.exists_cisU_eq_of_mem_normalizerCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.exists_cisU_eq_of_mem_normalizerCircle

#check TopComb.RankOne.normalizerCircle_eq_closure
/-- info: 'TopComb.RankOne.normalizerCircle_eq_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.normalizerCircle_eq_closure

#check TopComb.RankOne.IsCircleGenerator.lieExp_eq_lieExp_iff
/-- info: 'TopComb.RankOne.IsCircleGenerator.lieExp_eq_lieExp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.IsCircleGenerator.lieExp_eq_lieExp_iff

#check TopComb.RankOne.nonempty_continuousMulEquiv_circle
/-- info: 'TopComb.RankOne.nonempty_continuousMulEquiv_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.nonempty_continuousMulEquiv_circle

#check TopComb.RankOne.nonempty_continuousMulEquiv_normalizerCircle
/-- info: 'TopComb.RankOne.nonempty_continuousMulEquiv_normalizerCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.nonempty_continuousMulEquiv_normalizerCircle

#check TopComb.RankOne.nonempty_continuousMulEquiv_unitary
/-- info: 'TopComb.RankOne.nonempty_continuousMulEquiv_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.nonempty_continuousMulEquiv_unitary

#check TopComb.RankOne.nonempty_continuousMulEquiv_of_noRankTwo
/-- info: 'TopComb.RankOne.nonempty_continuousMulEquiv_of_noRankTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.nonempty_continuousMulEquiv_of_noRankTwo

#check TopComb.RankOne.NoRankTwo.of_not_injective
/-- info: 'TopComb.RankOne.NoRankTwo.of_not_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.NoRankTwo.of_not_injective

#check TopComb.RankOne.noRankTwo_of_free
/-- info: 'TopComb.RankOne.noRankTwo_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.noRankTwo_of_free

#check TopComb.RankOne.nonempty_continuousMulEquiv_of_free
/-- info: 'TopComb.RankOne.nonempty_continuousMulEquiv_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.nonempty_continuousMulEquiv_of_free

#check TopComb.RankOne.finite_and_card_le_two_of_free_of_even
/-- info: 'TopComb.RankOne.finite_and_card_le_two_of_free_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOne.finite_and_card_le_two_of_free_of_even
