module

import TopComb.Index.OrbitDegreeRelative.ChainModels
import TopComb.Index.OrbitDegreeRelative.ChartPoints
import TopComb.Index.OrbitDegreeRelative.CoefficientCongruence
import TopComb.Index.OrbitDegreeRelative.HomotopyExtension
import TopComb.Index.OrbitDegreeRelative.NilpotentCondition
import TopComb.Index.OrbitDegreeRelative.WeylCongruence

/-! Congruences of the coefficients of normal maps modulo the order of a Weyl group, relative to a
closed invariant set: each `#print axioms` is guarded to list only Lean's three standard axioms. -/

-- TopComb.Index.OrbitDegreeRelative.ChainModels

#check TopComb.OrbitDegree.LinearTube.exists_normalModel_chain_of_vectors
/--
info: 'TopComb.OrbitDegree.LinearTube.exists_normalModel_chain_of_vectors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.exists_normalModel_chain_of_vectors

-- TopComb.Index.OrbitDegreeRelative.ChartPoints

#check TopComb.OrbitDegreeCompact.exists_notMem_stabilizer_iff
/--
info: 'TopComb.OrbitDegreeCompact.exists_notMem_stabilizer_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_notMem_stabilizer_iff

#check TopComb.OrbitDegreeCompact.exists_notMem_stabilizer_inter
/--
info: 'TopComb.OrbitDegreeCompact.exists_notMem_stabilizer_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_notMem_stabilizer_inter

-- TopComb.Index.OrbitDegreeRelative.CoefficientCongruence

#check TopComb.OrbitDegree.NormalModel.total
/--
info: 'TopComb.OrbitDegree.NormalModel.total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.NormalModel.total

#check TopComb.OrbitDegree.NormalModel.total_apply
/--
info: 'TopComb.OrbitDegree.NormalModel.total_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.NormalModel.total_apply

#check TopComb.OrbitDegree.NormalModel.total_rep
/--
info: 'TopComb.OrbitDegree.NormalModel.total_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.NormalModel.total_rep

#check TopComb.OrbitDegree.NormalModel.eq_zero_of_total
/--
info: 'TopComb.OrbitDegree.NormalModel.eq_zero_of_total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.NormalModel.eq_zero_of_total

#check TopComb.OrbitDegree.coeff_mul_coeff_modEq_relIndex_normalizer
/--
info: 'TopComb.OrbitDegree.coeff_mul_coeff_modEq_relIndex_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.coeff_mul_coeff_modEq_relIndex_normalizer

#check TopComb.OrbitDegree.coeff_mul_coeff_modEq_of_isotropy_off
/--
info: 'TopComb.OrbitDegree.coeff_mul_coeff_modEq_of_isotropy_off' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.coeff_mul_coeff_modEq_of_isotropy_off

-- TopComb.Index.OrbitDegreeRelative.HomotopyExtension

#check TopComb.OrbitDegree.continuousSMul_sphereAction
/--
info: 'TopComb.OrbitDegree.continuousSMul_sphereAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.continuousSMul_sphereAction

#check TopComb.OrbitDegree.isLocallySmooth_sphereAction
/--
info: 'TopComb.OrbitDegree.isLocallySmooth_sphereAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.isLocallySmooth_sphereAction

#check TopComb.OrbitDegree.exists_equivariant_homotopy_of_finrank_lt_compact
/--
info: 'TopComb.OrbitDegree.exists_equivariant_homotopy_of_finrank_lt_compact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_equivariant_homotopy_of_finrank_lt_compact

-- TopComb.Index.OrbitDegreeRelative.NilpotentCondition

#check TopComb.OrbitDegree.lieTopDegreeCondition_of_codimensionOne
/--
info: 'TopComb.OrbitDegree.lieTopDegreeCondition_of_codimensionOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.lieTopDegreeCondition_of_codimensionOne

#check TopComb.OrbitDegree.lieTopDegreeCondition_of_isNilpotent
/--
info: 'TopComb.OrbitDegree.lieTopDegreeCondition_of_isNilpotent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.lieTopDegreeCondition_of_isNilpotent

-- TopComb.Index.OrbitDegreeRelative.WeylCongruence

#check TopComb.OrbitDegree.conjRep
/--
info: 'TopComb.OrbitDegree.conjRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.conjRep

#check TopComb.OrbitDegree.apply_conjRep
/--
info: 'TopComb.OrbitDegree.apply_conjRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.apply_conjRep

#check TopComb.OrbitDegree.localDegree_modEq_card_weyl
/--
info: 'TopComb.OrbitDegree.localDegree_modEq_card_weyl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.localDegree_modEq_card_weyl
