module

import TopComb.TransformationGroups.StructureReductionCosetMaps
import TopComb.TransformationGroups.StructureReductionEquivalence
import TopComb.TransformationGroups.StructureReductionHomogeneous

/-! # Axiom audit of the library: reductions of the structure group

Prints the results on reductions of the structure group of principal bundles, on T- and
S-equivalences of associated bundles, on bundles with fibre `G/H` and on equivariant maps of
homogeneous spaces up to equivalence (Sections V.3 and V.4 of Bredon's *Introduction to Compact
Transformation Groups*) and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/StructureReduction.lean`. -/

#check TopComb.sectionChartHomeomorph
/-- info: 'TopComb.sectionChartHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionChartHomeomorph

#check TopComb.coe_sectionChartHomeomorph_apply
/-- info: 'TopComb.coe_sectionChartHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_sectionChartHomeomorph_apply

#check TopComb.sectionChart
/-- info: 'TopComb.sectionChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionChart

#check TopComb.hasEquivariantCharts_of_localSection
/-- info: 'TopComb.hasEquivariantCharts_of_localSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEquivariantCharts_of_localSection

#check TopComb.IsReduction
/-- info: 'TopComb.IsReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsReduction

#check TopComb.AreEquivalentReductions
/-- info: 'TopComb.AreEquivalentReductions' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AreEquivalentReductions

#check TopComb.smul_one_coset_eq_iff
/-- info: 'TopComb.smul_one_coset_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_one_coset_eq_iff

#check TopComb.balancedProduct_mk_one_smul
/-- info: 'TopComb.balancedProduct_mk_one_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProduct_mk_one_smul

#check TopComb.IsReduction.graph
/-- info: 'TopComb.IsReduction.graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsReduction.graph

#check TopComb.IsReduction.factorsThrough
/-- info: 'TopComb.IsReduction.factorsThrough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsReduction.factorsThrough

#check TopComb.IsReduction.reductionSection
/-- info: 'TopComb.IsReduction.reductionSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsReduction.reductionSection

#check TopComb.IsReduction.reductionSection_apply
/-- info: 'TopComb.IsReduction.reductionSection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsReduction.reductionSection_apply

#check TopComb.IsReduction.balancedProj_reductionSection
/-- info: 'TopComb.IsReduction.balancedProj_reductionSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsReduction.balancedProj_reductionSection

#check TopComb.sectionSubMulAction
/-- info: 'TopComb.sectionSubMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionSubMulAction

#check TopComb.mem_sectionSubMulAction
/-- info: 'TopComb.mem_sectionSubMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_sectionSubMulAction

#check TopComb.mem_of_smul_mem_sectionSubMulAction
/-- info: 'TopComb.mem_of_smul_mem_sectionSubMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_of_smul_mem_sectionSubMulAction

#check TopComb.continuous_translationFunction_sectionSubMulAction
/-- info: 'TopComb.continuous_translationFunction_sectionSubMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_translationFunction_sectionSubMulAction

#check TopComb.hasEquivariantCharts_sectionSubMulAction
/-- info: 'TopComb.hasEquivariantCharts_sectionSubMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEquivariantCharts_sectionSubMulAction

#check TopComb.isReduction_sectionSubMulAction
/-- info: 'TopComb.isReduction_sectionSubMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isReduction_sectionSubMulAction

#check TopComb.reductionSection_sectionSubMulAction
/-- info: 'TopComb.reductionSection_sectionSubMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionSection_sectionSubMulAction

#check TopComb.areEquivalentReductions_sectionSubMulAction
/-- info: 'TopComb.areEquivalentReductions_sectionSubMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.areEquivalentReductions_sectionSubMulAction

#check TopComb.isHomeomorph_of_areEquivalentReductions
/-- info: 'TopComb.isHomeomorph_of_areEquivalentReductions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomeomorph_of_areEquivalentReductions

#check TopComb.AreEquivalentReductions.symm
/-- info: 'TopComb.AreEquivalentReductions.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AreEquivalentReductions.symm

#check TopComb.AreEquivalentReductions.trans
/-- info: 'TopComb.AreEquivalentReductions.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AreEquivalentReductions.trans

#check TopComb.exists_isReduction_reductionSection_eq
/-- info: 'TopComb.exists_isReduction_reductionSection_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isReduction_reductionSection_eq

#check TopComb.reductionSection_eq_iff
/-- info: 'TopComb.reductionSection_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionSection_eq_iff

#check TopComb.exists_homotopy_reductionSection
/-- info: 'TopComb.exists_homotopy_reductionSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopy_reductionSection

#check TopComb.exists_localSection_of_isStructureBundle
/-- info: 'TopComb.exists_localSection_of_isStructureBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_localSection_of_isStructureBundle

#check TopComb.exists_localSection_coset_of_lieGroup
/-- info: 'TopComb.exists_localSection_coset_of_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_localSection_coset_of_lieGroup

#check TopComb.cosetInvHomeomorph
/-- info: 'TopComb.cosetInvHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetInvHomeomorph

#check TopComb.cosetInvHomeomorph_mk
/-- info: 'TopComb.cosetInvHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetInvHomeomorph_mk

#check TopComb.exists_localSection_coset_of_lieGroup_subgroup
/-- info: 'TopComb.exists_localSection_coset_of_lieGroup_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_localSection_coset_of_lieGroup_subgroup

#check TopComb.cosetOrbit
/-- info: 'TopComb.cosetOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetOrbit

#check TopComb.cosetOrbit_mk
/-- info: 'TopComb.cosetOrbit_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetOrbit_mk

#check TopComb.continuous_cosetOrbit
/-- info: 'TopComb.continuous_cosetOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_cosetOrbit

#check TopComb.orbitBalancedHomeomorph
/-- info: 'TopComb.orbitBalancedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitBalancedHomeomorph

#check TopComb.orbitBalancedHomeomorph_mk
/-- info: 'TopComb.orbitBalancedHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitBalancedHomeomorph_mk

#check TopComb.actionMap
/-- info: 'TopComb.actionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.actionMap

#check TopComb.actionMap_apply
/-- info: 'TopComb.actionMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.actionMap_apply

#check TopComb.IsGroupEquivalence
/-- info: 'TopComb.IsGroupEquivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGroupEquivalence

#check TopComb.IsGroupEquivalence.exists_continuous
/-- info: 'TopComb.IsGroupEquivalence.exists_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGroupEquivalence.exists_continuous

#check TopComb.isGroupEquivalence_of_equivariantMap
/-- info: 'TopComb.isGroupEquivalence_of_equivariantMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGroupEquivalence_of_equivariantMap

#check TopComb.exists_equivariantMap_of_isGroupEquivalence
/-- info: 'TopComb.exists_equivariantMap_of_isGroupEquivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantMap_of_isGroupEquivalence

#check TopComb.isGroupEquivalence_iff_exists_equivariantMap
/-- info: 'TopComb.isGroupEquivalence_iff_exists_equivariantMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGroupEquivalence_iff_exists_equivariantMap

#check TopComb.balancedRightMul
/-- info: 'TopComb.balancedRightMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedRightMul

#check TopComb.balancedRightMul_mk
/-- info: 'TopComb.balancedRightMul_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedRightMul_mk

#check TopComb.isGroupEquivalence_top_of_induced
/-- info: 'TopComb.isGroupEquivalence_top_of_induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGroupEquivalence_top_of_induced

#check TopComb.mk_mul_eq_of_smul
/-- info: 'TopComb.mk_mul_eq_of_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mul_eq_of_smul

#check TopComb.exists_induced_of_isGroupEquivalence_top
/-- info: 'TopComb.exists_induced_of_isGroupEquivalence_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_induced_of_isGroupEquivalence_top

#check TopComb.isGroupEquivalence_top_iff
/-- info: 'TopComb.isGroupEquivalence_top_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGroupEquivalence_top_iff

#check TopComb.FiberProd.swap
/-- info: 'TopComb.FiberProd.swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiberProd.swap

#check TopComb.FiberProd.continuous_swap
/-- info: 'TopComb.FiberProd.continuous_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiberProd.continuous_swap

#check TopComb.continuous_actionMap
/-- info: 'TopComb.continuous_actionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_actionMap

#check TopComb.exists_inverse_isGroupEquivalence
/-- info: 'TopComb.exists_inverse_isGroupEquivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_inverse_isGroupEquivalence

#check TopComb.reductionExtension
/-- info: 'TopComb.reductionExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionExtension

#check TopComb.reductionExtension_mk
/-- info: 'TopComb.reductionExtension_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionExtension_mk

#check TopComb.reductionExtension_smul
/-- info: 'TopComb.reductionExtension_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionExtension_smul

#check TopComb.balancedProj_reductionExtension
/-- info: 'TopComb.balancedProj_reductionExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProj_reductionExtension

#check TopComb.exists_associatedFixedMap_eq_apply
/-- info: 'TopComb.exists_associatedFixedMap_eq_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_associatedFixedMap_eq_apply

#check TopComb.reductionOfExtensionFun
/-- info: 'TopComb.reductionOfExtensionFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionOfExtensionFun

#check TopComb.mk_reductionOfExtensionFun
/-- info: 'TopComb.mk_reductionOfExtensionFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_reductionOfExtensionFun

#check TopComb.reductionOfExtensionFun_eq_iff
/-- info: 'TopComb.reductionOfExtensionFun_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionOfExtensionFun_eq_iff

#check TopComb.continuous_reductionOfExtensionFun
/-- info: 'TopComb.continuous_reductionOfExtensionFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_reductionOfExtensionFun

#check TopComb.isReduction_reductionOfExtensionFun
/-- info: 'TopComb.isReduction_reductionOfExtensionFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isReduction_reductionOfExtensionFun

#check TopComb.bijective_reductionExtension
/-- info: 'TopComb.bijective_reductionExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_reductionExtension

#check TopComb.AreEquivalentMaps
/-- info: 'TopComb.AreEquivalentMaps' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AreEquivalentMaps

#check TopComb.stabilizer_coset_mk
/-- info: 'TopComb.stabilizer_coset_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_coset_mk

#check TopComb.equivariantMap_eq_of_apply_one
/-- info: 'TopComb.equivariantMap_eq_of_apply_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantMap_eq_of_apply_one

#check TopComb.apply_one_mem_fixedPointsNormalizer
/-- info: 'TopComb.apply_one_mem_fixedPointsNormalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apply_one_mem_fixedPointsNormalizer

#check TopComb.cosetMapEquiv
/-- info: 'TopComb.cosetMapEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetMapEquiv

#check TopComb.coe_cosetMapEquiv_apply
/-- info: 'TopComb.coe_cosetMapEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_cosetMapEquiv_apply

#check TopComb.FixedCosetRel
/-- info: 'TopComb.FixedCosetRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedCosetRel

#check TopComb.areEquivalentMaps_iff
/-- info: 'TopComb.areEquivalentMaps_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.areEquivalentMaps_iff

#check TopComb.equivalenceClassesEquiv
/-- info: 'TopComb.equivalenceClassesEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivalenceClassesEquiv

#check TopComb.equivalenceClassesEquiv_mk
/-- info: 'TopComb.equivalenceClassesEquiv_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivalenceClassesEquiv_mk

#check TopComb.le_stabilizer_apply_one
/-- info: 'TopComb.le_stabilizer_apply_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_stabilizer_apply_one

#check TopComb.areEquivalentMaps_iff_exists_conj
/-- info: 'TopComb.areEquivalentMaps_iff_exists_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.areEquivalentMaps_iff_exists_conj

#check TopComb.exists_stabilizer_conj_eq
/-- info: 'TopComb.exists_stabilizer_conj_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_stabilizer_conj_eq

#check TopComb.forall_areEquivalentMaps_iff
/-- info: 'TopComb.forall_areEquivalentMaps_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_areEquivalentMaps_iff

#check TopComb.forall_areEquivalentMaps_of_isPretransitive
/-- info: 'TopComb.forall_areEquivalentMaps_of_isPretransitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_areEquivalentMaps_of_isPretransitive

#check TopComb.isPretransitive_fixedPointsNormalizer_of_isPreconnected
/-- info: 'TopComb.isPretransitive_fixedPointsNormalizer_of_isPreconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPretransitive_fixedPointsNormalizer_of_isPreconnected

#check TopComb.forall_areEquivalentMaps_of_isPreconnected
/-- info: 'TopComb.forall_areEquivalentMaps_of_isPreconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_areEquivalentMaps_of_isPreconnected

#check TopComb.forall_areEquivalentMaps_of_sphere
/-- info: 'TopComb.forall_areEquivalentMaps_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_areEquivalentMaps_of_sphere
