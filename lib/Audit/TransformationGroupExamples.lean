module

import TopComb.TransformationGroups.BasicExamples.BurnsideProducts
import TopComb.TransformationGroups.BasicExamples.IntegerCharacterTopologies
import TopComb.TransformationGroups.BasicExamples.IntervalActions
import TopComb.TransformationGroups.BasicExamples.OrbitSpaceModels
import TopComb.TransformationGroups.BasicExamples.OrbitSpaceProperties
import TopComb.TransformationGroups.BasicExamples.SymmetricProductCircle
import TopComb.TransformationGroups.BasicExamples.SymmetricProducts

/-!
# Axiom audit: examples of transformation groups, orbit spaces and symmetric products

Run with `lake env lean Audit/TransformationGroupExamples.lean`.
-/

/-! ### `TopComb.TransformationGroups.BasicExamples.BurnsideProducts` -/

#check TopComb.BurnsideRing.mark_classOf_quotient_of_comm
/-- info: 'TopComb.BurnsideRing.mark_classOf_quotient_of_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BurnsideRing.mark_classOf_quotient_of_comm

#check TopComb.BurnsideRing.index_mul_index_of_comm
/-- info: 'TopComb.BurnsideRing.index_mul_index_of_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BurnsideRing.index_mul_index_of_comm

#check TopComb.BurnsideRing.classOf_mul_classOf_of_comm
/-- info: 'TopComb.BurnsideRing.classOf_mul_classOf_of_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BurnsideRing.classOf_mul_classOf_of_comm

#check TopComb.BurnsideRing.index_range_ghostHom
/-- info: 'TopComb.BurnsideRing.index_range_ghostHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BurnsideRing.index_range_ghostHom

#check TopComb.BurnsideRing.prodQuotientGSetEquiv
/-- info: 'TopComb.BurnsideRing.prodQuotientGSetEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BurnsideRing.prodQuotientGSetEquiv

#check TopComb.BurnsideRing.eq_prod_map_of_coprime
/-- info: 'TopComb.BurnsideRing.eq_prod_map_of_coprime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BurnsideRing.eq_prod_map_of_coprime

#check TopComb.BurnsideRing.prodOrbitType
/-- info: 'TopComb.BurnsideRing.prodOrbitType' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BurnsideRing.prodOrbitType

#check TopComb.BurnsideRing.prodOrbitType_mk
/-- info: 'TopComb.BurnsideRing.prodOrbitType_mk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BurnsideRing.prodOrbitType_mk

#check TopComb.BurnsideRing.prodOrbitType_injective
/-- info: 'TopComb.BurnsideRing.prodOrbitType_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BurnsideRing.prodOrbitType_injective

#check TopComb.BurnsideRing.prodOrbitType_surjective
/-- info: 'TopComb.BurnsideRing.prodOrbitType_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BurnsideRing.prodOrbitType_surjective

#check TopComb.BurnsideRing.prodHom
/-- info: 'TopComb.BurnsideRing.prodHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BurnsideRing.prodHom

#check TopComb.BurnsideRing.prodHom_tmul
/-- info: 'TopComb.BurnsideRing.prodHom_tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BurnsideRing.prodHom_tmul

#check TopComb.BurnsideRing.prodHom_classOf
/-- info: 'TopComb.BurnsideRing.prodHom_classOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BurnsideRing.prodHom_classOf

#check TopComb.BurnsideRing.prodHom_orbitClass
/-- info: 'TopComb.BurnsideRing.prodHom_orbitClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BurnsideRing.prodHom_orbitClass

#check TopComb.BurnsideRing.prodHom_bijective
/-- info: 'TopComb.BurnsideRing.prodHom_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BurnsideRing.prodHom_bijective

#check TopComb.BurnsideRing.prodEquiv
/-- info: 'TopComb.BurnsideRing.prodEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BurnsideRing.prodEquiv

/-! ### `TopComb.TransformationGroups.BasicExamples.IntegerCharacterTopologies` -/

#check TopComb.zpowTopology
/-- info: 'TopComb.zpowTopology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.zpowTopology

#check TopComb.isTopologicalAddGroup_zpowTopology
/-- info: 'TopComb.isTopologicalAddGroup_zpowTopology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isTopologicalAddGroup_zpowTopology

#check TopComb.denseRange_zpow_circle
/-- info: 'TopComb.denseRange_zpow_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.denseRange_zpow_circle

#check TopComb.exists_eq_zpow_of_continuous_of_orderOf_eq_zero
/-- info: 'TopComb.exists_eq_zpow_of_continuous_of_orderOf_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_eq_zpow_of_continuous_of_orderOf_eq_zero

#check TopComb.continuous_zpowTopology_iff
/-- info: 'TopComb.continuous_zpowTopology_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.continuous_zpowTopology_iff

#check TopComb.zpowTopology_le_iff
/-- info: 'TopComb.zpowTopology_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.zpowTopology_le_iff

#check TopComb.zpowTopology_eq_iff
/-- info: 'TopComb.zpowTopology_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.zpowTopology_eq_iff

#check TopComb.integerCharacterTopology
/-- info: 'TopComb.integerCharacterTopology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.integerCharacterTopology

#check TopComb.coe_exp_zpow
/-- info: 'TopComb.coe_exp_zpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.coe_exp_zpow

#check TopComb.integerCharacterTopology_eq
/-- info: 'TopComb.integerCharacterTopology_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.integerCharacterTopology_eq

#check TopComb.exp_mem_zpowers_iff
/-- info: 'TopComb.exp_mem_zpowers_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exp_mem_zpowers_iff

#check TopComb.integerCharacterTopology_eq_iff
/-- info: 'TopComb.integerCharacterTopology_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.integerCharacterTopology_eq_iff

#check TopComb.integerCharacterTopology_eq_iff_of_irrational
/-- info: 'TopComb.integerCharacterTopology_eq_iff_of_irrational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.integerCharacterTopology_eq_iff_of_irrational

#check TopComb.integerCharacterTopology_eq_iff_of_rat
/-- info: 'TopComb.integerCharacterTopology_eq_iff_of_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.integerCharacterTopology_eq_iff_of_rat

#check TopComb.integerBohrTopology
/-- info: 'TopComb.integerBohrTopology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.integerBohrTopology

#check TopComb.integerBohrHom
/-- info: 'TopComb.integerBohrHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.integerBohrHom

#check TopComb.integerBohrHom_apply
/-- info: 'TopComb.integerBohrHom_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.integerBohrHom_apply

#check TopComb.integerBohrTopology_eq_induced
/-- info: 'TopComb.integerBohrTopology_eq_induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.integerBohrTopology_eq_induced

#check TopComb.isTopologicalAddGroup_integerBohrTopology
/-- info: 'TopComb.isTopologicalAddGroup_integerBohrTopology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isTopologicalAddGroup_integerBohrTopology

#check TopComb.exists_eq_zero_of_tendsto_integerBohrTopology
/-- info: 'TopComb.exists_eq_zero_of_tendsto_integerBohrTopology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_eq_zero_of_tendsto_integerBohrTopology

#check TopComb.zero_mem_closure_integerBohrTopology
/-- info: 'TopComb.zero_mem_closure_integerBohrTopology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.zero_mem_closure_integerBohrTopology

#check TopComb.not_firstCountableTopology_integerBohrTopology
/-- info: 'TopComb.not_firstCountableTopology_integerBohrTopology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.not_firstCountableTopology_integerBohrTopology

/-! ### `TopComb.TransformationGroups.BasicExamples.IntervalActions` -/

#check TopComb.smul_eq_of_strictMono_smul
/-- info: 'TopComb.smul_eq_of_strictMono_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.smul_eq_of_strictMono_smul

#check TopComb.subsingleton_of_faithfulSMul_Ico
/-- info: 'TopComb.subsingleton_of_faithfulSMul_Ico' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.subsingleton_of_faithfulSMul_Ico

#check TopComb.homeoOfStrictMono
/-- info: 'TopComb.homeoOfStrictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.homeoOfStrictMono

#check TopComb.homeoOfStrictMono_apply
/-- info: 'TopComb.homeoOfStrictMono_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.homeoOfStrictMono_apply

#check TopComb.homeoInterval_cases
/-- info: 'TopComb.homeoInterval_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.homeoInterval_cases

#check TopComb.subsingleton_or_exists_reflection
/-- info: 'TopComb.subsingleton_or_exists_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.subsingleton_or_exists_reflection

#check TopComb.increasingHomeo
/-- info: 'TopComb.increasingHomeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.increasingHomeo

#check TopComb.continuous_eval_const
/-- info: 'TopComb.continuous_eval_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.continuous_eval_const

#check TopComb.isClopen_increasingHomeo
/-- info: 'TopComb.isClopen_increasingHomeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isClopen_increasingHomeo

#check TopComb.contractibleSpace_increasingHomeo
/-- info: 'TopComb.contractibleSpace_increasingHomeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.contractibleSpace_increasingHomeo

#check TopComb.isPreconnected_increasingHomeo
/-- info: 'TopComb.isPreconnected_increasingHomeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isPreconnected_increasingHomeo

#check TopComb.connectedComponent_one_unitInterval
/-- info: 'TopComb.connectedComponent_one_unitInterval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.connectedComponent_one_unitInterval

#check TopComb.connectedComponent_reflection_unitInterval
/-- info: 'TopComb.connectedComponent_reflection_unitInterval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.connectedComponent_reflection_unitInterval

/-! ### `TopComb.TransformationGroups.BasicExamples.OrbitSpaceModels` -/

#check TopComb.orbitSpaceHomeomorph
/-- info: 'TopComb.orbitSpaceHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.orbitSpaceHomeomorph

#check TopComb.orbitSpaceHomeomorph_mk
/-- info: 'TopComb.orbitSpaceHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.orbitSpaceHomeomorph_mk

#check TopComb.IsOrbitFundamentalDomain
/-- info: 'TopComb.IsOrbitFundamentalDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsOrbitFundamentalDomain

#check TopComb.isOrbitFundamentalDomain_iff
/-- info: 'TopComb.isOrbitFundamentalDomain_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isOrbitFundamentalDomain_iff

#check TopComb.commutingQuotientMulAction
/-- info: 'TopComb.commutingQuotientMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.commutingQuotientMulAction

#check TopComb.commutingQuotient_smul_mk
/-- info: 'TopComb.commutingQuotient_smul_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.commutingQuotient_smul_mk

#check TopComb.continuousSMul_commutingQuotient
/-- info: 'TopComb.continuousSMul_commutingQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.continuousSMul_commutingQuotient

#check TopComb.continuousConstSMul_commutingQuotient
/-- info: 'TopComb.continuousConstSMul_commutingQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.continuousConstSMul_commutingQuotient

#check TopComb.commutingQuotientSwap
/-- info: 'TopComb.commutingQuotientSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.commutingQuotientSwap

#check TopComb.continuous_commutingQuotientSwap
/-- info: 'TopComb.continuous_commutingQuotientSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.continuous_commutingQuotientSwap

#check TopComb.commutingQuotientHomeomorph
/-- info: 'TopComb.commutingQuotientHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.commutingQuotientHomeomorph

/-! ### `TopComb.TransformationGroups.BasicExamples.OrbitSpaceProperties` -/

#check TopComb.subMulActionQuotientMap
/-- info: 'TopComb.subMulActionQuotientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.subMulActionQuotientMap

#check TopComb.subMulActionQuotientMap_mk
/-- info: 'TopComb.subMulActionQuotientMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.subMulActionQuotientMap_mk

#check TopComb.isEmbedding_subMulActionQuotientMap
/-- info: 'TopComb.isEmbedding_subMulActionQuotientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isEmbedding_subMulActionQuotientMap

#check TopComb.isEmbedding_mk_fixedPoints
/-- info: 'TopComb.isEmbedding_mk_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isEmbedding_mk_fixedPoints

#check TopComb.exists_isOpen_invariant_of_isClosed
/-- info: 'TopComb.exists_isOpen_invariant_of_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_isOpen_invariant_of_isClosed

#check TopComb.regularSpace_orbitRel_quotient
/-- info: 'TopComb.regularSpace_orbitRel_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.regularSpace_orbitRel_quotient

#check TopComb.completelyRegularSpace_orbitRel_quotient
/-- info: 'TopComb.completelyRegularSpace_orbitRel_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.completelyRegularSpace_orbitRel_quotient

#check TopComb.disjoint_nhdsSet_orbitRel_quotient
/-- info: 'TopComb.disjoint_nhdsSet_orbitRel_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.disjoint_nhdsSet_orbitRel_quotient

#check TopComb.completelyNormalSpace_orbitRel_quotient
/-- info: 'TopComb.completelyNormalSpace_orbitRel_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.completelyNormalSpace_orbitRel_quotient

#check TopComb.normalSpace_orbitRel_quotient
/-- info: 'TopComb.normalSpace_orbitRel_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.normalSpace_orbitRel_quotient

#check TopComb.separable_metrizable_orbitRel_quotient
/-- info: 'TopComb.separable_metrizable_orbitRel_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.separable_metrizable_orbitRel_quotient

#check TopComb.EquivariantPullback
/-- info: 'TopComb.EquivariantPullback' does not depend on any axioms -/
#guard_msgs in
#print axioms TopComb.EquivariantPullback

#check TopComb.properSMul_of_isProperMap_of_surjective
/-- info: 'TopComb.properSMul_of_isProperMap_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.properSMul_of_isProperMap_of_surjective

#check TopComb.isClosed_setOf_smul_inter_nonempty
/-- info: 'TopComb.isClosed_setOf_smul_inter_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isClosed_setOf_smul_inter_nonempty

#check TopComb.properSMul_of_isCompact_closure
/-- info: 'TopComb.properSMul_of_isCompact_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.properSMul_of_isCompact_closure

#check TopComb.locallyCompactSpace_of_isCompact_closure
/-- info: 'TopComb.locallyCompactSpace_of_isCompact_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.locallyCompactSpace_of_isCompact_closure

/-! ### `TopComb.TransformationGroups.BasicExamples.SymmetricProductCircle` -/

#check TopComb.symmetricProductDet
/-- info: 'TopComb.symmetricProductDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.symmetricProductDet

#check TopComb.symmetricProductDet_mk
/-- info: 'TopComb.symmetricProductDet_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.symmetricProductDet_mk

#check TopComb.continuous_symmetricProductDet
/-- info: 'TopComb.continuous_symmetricProductDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.continuous_symmetricProductDet

#check TopComb.ZeroSumHyperplane
/-- info: 'TopComb.ZeroSumHyperplane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.ZeroSumHyperplane

#check TopComb.affinePermutationGroup
/-- info: 'TopComb.affinePermutationGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.affinePermutationGroup

#check TopComb.mem_orbit_affinePermutationGroup_iff
/-- info: 'TopComb.mem_orbit_affinePermutationGroup_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.mem_orbit_affinePermutationGroup_iff

#check TopComb.circleAlcove
/-- info: 'TopComb.circleAlcove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.circleAlcove

#check TopComb.exists_mem_circleAlcove
/-- info: 'TopComb.exists_mem_circleAlcove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_mem_circleAlcove

#check TopComb.eq_of_mem_circleAlcove
/-- info: 'TopComb.eq_of_mem_circleAlcove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.eq_of_mem_circleAlcove

#check TopComb.isOrbitFundamentalDomain_circleAlcove
/-- info: 'TopComb.isOrbitFundamentalDomain_circleAlcove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isOrbitFundamentalDomain_circleAlcove

#check TopComb.SymmetricProductDetFiber
/-- info: 'TopComb.SymmetricProductDetFiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SymmetricProductDetFiber

#check TopComb.circleExp_sum
/-- info: 'TopComb.circleExp_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.circleExp_sum

#check TopComb.continuous_zeroSumHyperplane_apply
/-- info: 'TopComb.continuous_zeroSumHyperplane_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.continuous_zeroSumHyperplane_apply

#check TopComb.expFiberMap
/-- info: 'TopComb.expFiberMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.expFiberMap

#check TopComb.continuous_expFiberMap
/-- info: 'TopComb.continuous_expFiberMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.continuous_expFiberMap

#check TopComb.expFiberMap_eq_iff
/-- info: 'TopComb.expFiberMap_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.expFiberMap_eq_iff

#check TopComb.expFiberMap_surjective
/-- info: 'TopComb.expFiberMap_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.expFiberMap_surjective

#check TopComb.isCompact_circleAlcove
/-- info: 'TopComb.isCompact_circleAlcove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isCompact_circleAlcove

#check TopComb.circleAlcoveHomeomorph
/-- info: 'TopComb.circleAlcoveHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.circleAlcoveHomeomorph

#check TopComb.circleAlcoveHomeomorph_apply
/-- info: 'TopComb.circleAlcoveHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.circleAlcoveHomeomorph_apply

#check TopComb.isQuotientMap_expFiberMap
/-- info: 'TopComb.isQuotientMap_expFiberMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isQuotientMap_expFiberMap

#check TopComb.affinePermutationQuotientHomeomorph
/-- info: 'TopComb.affinePermutationQuotientHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.affinePermutationQuotientHomeomorph

#check TopComb.affinePermutationQuotientHomeomorph_mk
/-- info: 'TopComb.affinePermutationQuotientHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.affinePermutationQuotientHomeomorph_mk

#check TopComb.circleMulSymmetricProduct
/-- info: 'TopComb.circleMulSymmetricProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.circleMulSymmetricProduct

#check TopComb.circleMulSymmetricProduct_mk
/-- info: 'TopComb.circleMulSymmetricProduct_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.circleMulSymmetricProduct_mk

#check TopComb.continuous_circleMulSymmetricProduct
/-- info: 'TopComb.continuous_circleMulSymmetricProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.continuous_circleMulSymmetricProduct

#check TopComb.circleMulSymmetricProduct_inv_mul
/-- info: 'TopComb.circleMulSymmetricProduct_inv_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.circleMulSymmetricProduct_inv_mul

#check TopComb.symmetricProductDet_circleMul
/-- info: 'TopComb.symmetricProductDet_circleMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.symmetricProductDet_circleMul

#check TopComb.exists_continuousOn_circle_root
/-- info: 'TopComb.exists_continuousOn_circle_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_continuousOn_circle_root

#check TopComb.exists_trivialization_symmetricProductDet
/-- info: 'TopComb.exists_trivialization_symmetricProductDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_trivialization_symmetricProductDet

/-! ### `TopComb.TransformationGroups.BasicExamples.SymmetricProducts` -/

#check TopComb.permuteFactors
/-- info: 'TopComb.permuteFactors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.permuteFactors

#check TopComb.SymmetricProduct
/-- info: 'TopComb.SymmetricProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SymmetricProduct

#check TopComb.SymmetricProduct.mk
/-- info: 'TopComb.SymmetricProduct.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SymmetricProduct.mk

#check TopComb.SymmetricProduct.mk_surjective
/-- info: 'TopComb.SymmetricProduct.mk_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SymmetricProduct.mk_surjective

#check TopComb.SymmetricProduct.mem_orbit_iff
/-- info: 'TopComb.SymmetricProduct.mem_orbit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SymmetricProduct.mem_orbit_iff

#check TopComb.SymmetricProduct.mk_eq_mk_iff
/-- info: 'TopComb.SymmetricProduct.mk_eq_mk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SymmetricProduct.mk_eq_mk_iff

#check TopComb.SymmetricProduct.mk_eq_mk_iff_map_univ
/-- info: 'TopComb.SymmetricProduct.mk_eq_mk_iff_map_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SymmetricProduct.mk_eq_mk_iff_map_univ

#check TopComb.SymmetricProduct.isQuotientMap_mk
/-- info: 'TopComb.SymmetricProduct.isQuotientMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SymmetricProduct.isQuotientMap_mk

#check TopComb.SymmetricProduct.homeomorphOfIsQuotientMap
/-- info: 'TopComb.SymmetricProduct.homeomorphOfIsQuotientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SymmetricProduct.homeomorphOfIsQuotientMap

#check TopComb.SymmetricProduct.homeomorphOfIsQuotientMap_mk
/-- info: 'TopComb.SymmetricProduct.homeomorphOfIsQuotientMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SymmetricProduct.homeomorphOfIsQuotientMap_mk

#check TopComb.SymmetricProduct.homeomorph
/-- info: 'TopComb.SymmetricProduct.homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SymmetricProduct.homeomorph

#check TopComb.SymmetricProduct.homeomorph_mk
/-- info: 'TopComb.SymmetricProduct.homeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SymmetricProduct.homeomorph_mk

#check TopComb.SymmetricProduct.congr
/-- info: 'TopComb.SymmetricProduct.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SymmetricProduct.congr

#check TopComb.SymmetricProduct.congr_mk
/-- info: 'TopComb.SymmetricProduct.congr_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SymmetricProduct.congr_mk

#check TopComb.isConj_unitaryTorusHom_iff
/-- info: 'TopComb.isConj_unitaryTorusHom_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isConj_unitaryTorusHom_iff

#check TopComb.t2Space_quotient_conjAct
/-- info: 'TopComb.t2Space_quotient_conjAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.t2Space_quotient_conjAct

#check TopComb.symmetricProductCircleHomeomorph
/-- info: 'TopComb.symmetricProductCircleHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.symmetricProductCircleHomeomorph

#check TopComb.symmetricProductCircleHomeomorph_mk
/-- info: 'TopComb.symmetricProductCircleHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.symmetricProductCircleHomeomorph_mk

#check TopComb.linearProduct
/-- info: 'TopComb.linearProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.linearProduct

#check TopComb.natDegree_linearProduct_le
/-- info: 'TopComb.natDegree_linearProduct_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.natDegree_linearProduct_le

#check TopComb.linear_ne_zero
/-- info: 'TopComb.linear_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.linear_ne_zero

#check TopComb.linearProduct_ne_zero
/-- info: 'TopComb.linearProduct_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.linearProduct_ne_zero

#check TopComb.formCoeff
/-- info: 'TopComb.formCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.formCoeff

#check TopComb.prod_eq_sum_formCoeff
/-- info: 'TopComb.prod_eq_sum_formCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.prod_eq_sum_formCoeff

#check TopComb.formCoeff_ne_zero
/-- info: 'TopComb.formCoeff_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.formCoeff_ne_zero

#check TopComb.formCoeff_smul
/-- info: 'TopComb.formCoeff_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.formCoeff_smul

#check TopComb.lineCoordinate
/-- info: 'TopComb.lineCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.lineCoordinate

#check TopComb.lineCoordinate_mk
/-- info: 'TopComb.lineCoordinate_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.lineCoordinate_mk

#check TopComb.count_roots_linearProduct
/-- info: 'TopComb.count_roots_linearProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.count_roots_linearProduct

#check TopComb.eq_of_count_coe_eq
/-- info: 'TopComb.eq_of_count_coe_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.eq_of_count_coe_eq

#check TopComb.mk_eq_mk_of_formCoeff
/-- info: 'TopComb.mk_eq_mk_of_formCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.mk_eq_mk_of_formCoeff

#check TopComb.binaryFormMap
/-- info: 'TopComb.binaryFormMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.binaryFormMap

#check TopComb.binaryFormMap_mk
/-- info: 'TopComb.binaryFormMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.binaryFormMap_mk

#check TopComb.binaryFormMap_eq_iff
/-- info: 'TopComb.binaryFormMap_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.binaryFormMap_eq_iff

#check TopComb.binaryFormMap_surjective
/-- info: 'TopComb.binaryFormMap_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.binaryFormMap_surjective

#check TopComb.continuous_formCoeff
/-- info: 'TopComb.continuous_formCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.continuous_formCoeff

#check TopComb.continuous_binaryFormMap
/-- info: 'TopComb.continuous_binaryFormMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.continuous_binaryFormMap

#check TopComb.binaryFormHomeomorph
/-- info: 'TopComb.binaryFormHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.binaryFormHomeomorph

#check TopComb.binaryFormHomeomorph_mk
/-- info: 'TopComb.binaryFormHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.binaryFormHomeomorph_mk

#check TopComb.symmetricProductComplexLine
/-- info: 'TopComb.symmetricProductComplexLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.symmetricProductComplexLine

#check TopComb.symmetricProductComplexLine_mk
/-- info: 'TopComb.symmetricProductComplexLine_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.symmetricProductComplexLine_mk

#check TopComb.onePointHomeomorphComplexLine
/-- info: 'TopComb.onePointHomeomorphComplexLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.onePointHomeomorphComplexLine

#check TopComb.sphereTwoHomeomorphComplexLine
/-- info: 'TopComb.sphereTwoHomeomorphComplexLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.sphereTwoHomeomorphComplexLine
