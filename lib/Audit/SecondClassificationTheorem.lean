module

import TopComb.TransformationGroups.SecondClassificationTheoremExists
import TopComb.TransformationGroups.SecondClassificationTheoremClasses
import TopComb.TransformationGroups.SecondClassificationTheoremSections
import TopComb.TransformationGroups.SecondClassificationTheoremInvariant
import TopComb.TransformationGroups.SecondClassificationTheoremUnique
import TopComb.TransformationGroups.SecondClassificationTheoremContractible
import TopComb.TransformationGroups.SecondClassificationTheoremCircle
import TopComb.TransformationGroups.SecondClassificationOrthogonal

/-! # Axiom audit of the library: the Second Classification Theorem

Prints the statements of the modules `TopComb.TransformationGroups.SecondClassificationTheorem*`
and `TopComb.TransformationGroups.SecondClassificationOrthogonal`
(Theorem V.6.1, Corollary V.6.2 and Example V.6.3 of Bredon's *Introduction to Compact
Transformation Groups*: the spaces `Y(ρ, (Q, f))`, the invariant `π₀Γ(η|B₁)/Φ₀`, its bijection with
the proper `G`-spaces, the invariant `[B, N ⧸ S]/π₀(N)` over a contractible space and the invariant
`ℤ₊` over a disk, with the case of `O(n)`-spaces over `D²`) and checks that each depends on no axioms beyond `propext`, `Classical.choice`
and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/SecondClassificationTheorem.lean`. -/

#check @TopComb.continuousSMul_regularSpace
/-- info: 'TopComb.continuousSMul_regularSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_regularSpace

#check @TopComb.continuousSMul_singularSpace
/-- info: 'TopComb.continuousSMul_singularSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_singularSpace

#check @TopComb.t2Space_singularSpace
/-- info: 'TopComb.t2Space_singularSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_singularSpace

#check @TopComb.continuousSMul_secondClassSpace
/-- info: 'TopComb.continuousSMul_secondClassSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_secondClassSpace

#check @TopComb.t2Space_secondClassSpace
/-- info: 'TopComb.t2Space_secondClassSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_secondClassSpace

#check @TopComb.secondClassTubeHomeomorph_smul
/-- info: 'TopComb.secondClassTubeHomeomorph_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassTubeHomeomorph_smul

#check @TopComb.proj_secondClassTubeHomeomorph
/-- info: 'TopComb.proj_secondClassTubeHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_secondClassTubeHomeomorph

#check @TopComb.secondClassCylinderTube
/-- info: 'TopComb.secondClassCylinderTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassCylinderTube

#check @TopComb.secondClassCylinderTube_mkCyl
/-- info: 'TopComb.secondClassCylinderTube_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassCylinderTube_mkCyl

#check @TopComb.cylMap_eq_secondClassTubeHomeomorph
/-- info: 'TopComb.cylMap_eq_secondClassTubeHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylMap_eq_secondClassTubeHomeomorph

#check @TopComb.secondClassTopIncl
/-- info: 'TopComb.secondClassTopIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassTopIncl

#check @TopComb.secondClassTopIncl_mk
/-- info: 'TopComb.secondClassTopIncl_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassTopIncl_mk

#check @TopComb.onI_balancedProj_regularTop
/-- info: 'TopComb.onI_balancedProj_regularTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onI_balancedProj_regularTop

#check @TopComb.exists_secondClassSpaceOver_equivalent
/-- info: 'TopComb.exists_secondClassSpaceOver_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_secondClassSpaceOver_equivalent

#check @TopComb.mapHomotopySetoid
/-- info: 'TopComb.mapHomotopySetoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapHomotopySetoid

#check @TopComb.MapClasses
/-- info: 'TopComb.MapClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapClasses

#check @TopComb.translateMap
/-- info: 'TopComb.translateMap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.translateMap

#check @TopComb.translateMap_apply
/-- info: 'TopComb.translateMap_apply' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.translateMap_apply

#check @TopComb.MapClasses.instMulAction
/-- info: 'TopComb.MapClasses.instMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapClasses.instMulAction

#check @TopComb.MapClasses.smul_mk
/-- info: 'TopComb.MapClasses.smul_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapClasses.smul_mk

#check @TopComb.MapClasses.smul_eq_of_joined
/-- info: 'TopComb.MapClasses.smul_eq_of_joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapClasses.smul_eq_of_joined

#check @TopComb.ProperSpaceOver
/-- info: 'TopComb.ProperSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProperSpaceOver

#check @TopComb.properSpaceSetoid
/-- info: 'TopComb.properSpaceSetoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.properSpaceSetoid

#check @TopComb.ProperSpaceClasses
/-- info: 'TopComb.ProperSpaceClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProperSpaceClasses

#check @TopComb.ProperSpaceOver.ofReduction
/-- info: 'TopComb.ProperSpaceOver.ofReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProperSpaceOver.ofReduction

#check @TopComb.RegularMapInvariants
/-- info: 'TopComb.RegularMapInvariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMapInvariants

#check @TopComb.coe_secondClassTopHomeomorph
/-- info: 'TopComb.coe_secondClassTopHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_secondClassTopHomeomorph

#check @TopComb.regularAutMap
/-- info: 'TopComb.regularAutMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularAutMap

#check @TopComb.regularAutMap_mk
/-- info: 'TopComb.regularAutMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularAutMap_mk

#check @TopComb.secondClassSpaceOver_equivalent_of_map
/-- info: 'TopComb.secondClassSpaceOver_equivalent_of_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassSpaceOver_equivalent_of_map

#check @TopComb.mem_translationDomain_reductionHomotopy
/-- info: 'TopComb.mem_translationDomain_reductionHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_translationDomain_reductionHomotopy

#check @TopComb.reductionHomotopyTranslation
/-- info: 'TopComb.reductionHomotopyTranslation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionHomotopyTranslation

#check @TopComb.reductionHomotopyTranslation_smul
/-- info: 'TopComb.reductionHomotopyTranslation_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionHomotopyTranslation_smul

#check @TopComb.reductionHomotopyTranslation_eq
/-- info: 'TopComb.reductionHomotopyTranslation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionHomotopyTranslation_eq

#check @TopComb.continuous_reductionHomotopyTranslation
/-- info: 'TopComb.continuous_reductionHomotopyTranslation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_reductionHomotopyTranslation

#check @TopComb.reductionHomotopyTranslation_smul_left
/-- info: 'TopComb.reductionHomotopyTranslation_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionHomotopyTranslation_smul_left

#check @TopComb.reductionHomotopyAttaching
/-- info: 'TopComb.reductionHomotopyAttaching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionHomotopyAttaching

#check @TopComb.reductionHomotopyAttaching_mk
/-- info: 'TopComb.reductionHomotopyAttaching_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionHomotopyAttaching_mk

#check @TopComb.continuous_reductionHomotopyAttaching
/-- info: 'TopComb.continuous_reductionHomotopyAttaching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_reductionHomotopyAttaching

#check @TopComb.reductionHomotopyTranslation_zero
/-- info: 'TopComb.reductionHomotopyTranslation_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionHomotopyTranslation_zero

#check @TopComb.secondClassSpaceOver_equivalent_of_homotopy
/-- info: 'TopComb.secondClassSpaceOver_equivalent_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassSpaceOver_equivalent_of_homotopy

#check @TopComb.RegularSections
/-- info: 'TopComb.RegularSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularSections

#check @TopComb.isReduction_sectionSubMulAction_regularTop
/-- info: 'TopComb.isReduction_sectionSubMulAction_regularTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isReduction_sectionSubMulAction_regularTop

#check @TopComb.sectionSpace
/-- info: 'TopComb.sectionSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionSpace

#check @TopComb.balancedProj_reductionSection_regularTop
/-- info: 'TopComb.balancedProj_reductionSection_regularTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProj_reductionSection_regularTop

#check @TopComb.regularSection
/-- info: 'TopComb.regularSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularSection

#check @TopComb.sectionSpace_rel_ofReduction
/-- info: 'TopComb.sectionSpace_rel_ofReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionSpace_rel_ofReduction

#check @TopComb.isReduction_regularTopAut
/-- info: 'TopComb.isReduction_regularTopAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isReduction_regularTopAut

#check @TopComb.reductionSection_regularTopAut
/-- info: 'TopComb.reductionSection_regularTopAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionSection_regularTopAut

#check @TopComb.sectionSpace_rel_smul
/-- info: 'TopComb.sectionSpace_rel_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionSpace_rel_smul

#check @TopComb.sectionSpace_rel_of_homotopic
/-- info: 'TopComb.sectionSpace_rel_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionSpace_rel_of_homotopic

#check @TopComb.sectionClassMap
/-- info: 'TopComb.sectionClassMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionClassMap

#check @TopComb.secondClassMap
/-- info: 'TopComb.secondClassMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassMap

#check @TopComb.secondClassMap_regularSection
/-- info: 'TopComb.secondClassMap_regularSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassMap_regularSection

#check @TopComb.surjective_secondClassMap
/-- info: 'TopComb.surjective_secondClassMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_secondClassMap

#check @TopComb.isEmbedding_balancedProductMapLeft
/-- info: 'TopComb.isEmbedding_balancedProductMapLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmbedding_balancedProductMapLeft

#check @TopComb.isHomeomorph_subgroupTopEquiv
/-- info: 'TopComb.isHomeomorph_subgroupTopEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomeomorph_subgroupTopEquiv

#check @TopComb.exists_map_of_balanced
/-- info: 'TopComb.exists_map_of_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_map_of_balanced

#check @TopComb.exists_bundleAut_of_equivariantHomeomorph
/-- info: 'TopComb.exists_bundleAut_of_equivariantHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_bundleAut_of_equivariantHomeomorph

#check @TopComb.height_straighteningGroup_smul
/-- info: 'TopComb.height_straighteningGroup_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.height_straighteningGroup_smul

#check @TopComb.straighteningGroup_smul_smul
/-- info: 'TopComb.straighteningGroup_smul_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straighteningGroup_smul_smul

#check @TopComb.height_eq_of_mk_eq
/-- info: 'TopComb.height_eq_of_mk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.height_eq_of_mk_eq

#check @TopComb.exists_homotopy_tube_range
/-- info: 'TopComb.exists_homotopy_tube_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopy_tube_range

#check @TopComb.isHomeomorph_normalizerInfQuotientEquiv_symm
/-- info: 'TopComb.isHomeomorph_normalizerInfQuotientEquiv_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomeomorph_normalizerInfQuotientEquiv_symm

#check @TopComb.exists_homotopy_tube
/-- info: 'TopComb.exists_homotopy_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopy_tube

#check @TopComb.secondClassInl
/-- info: 'TopComb.secondClassInl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassInl

#check @TopComb.mem_range_secondClassInl
/-- info: 'TopComb.mem_range_secondClassInl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_secondClassInl

#check @TopComb.exists_bundleAut_inl
/-- info: 'TopComb.exists_bundleAut_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_bundleAut_inl

#check @TopComb.secondClassTube_topIncl
/-- info: 'TopComb.secondClassTube_topIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassTube_topIncl

#check @TopComb.exists_tubeMap
/-- info: 'TopComb.exists_tubeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tubeMap

#check @TopComb.exists_bundleAut_sectionHomotopic
/-- info: 'TopComb.exists_bundleAut_sectionHomotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_bundleAut_sectionHomotopic

#check @TopComb.injective_secondClassMap
/-- info: 'TopComb.injective_secondClassMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_secondClassMap

#check @TopComb.bijective_secondClassMap
/-- info: 'TopComb.bijective_secondClassMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_secondClassMap

#check @TopComb.secondClassification
/-- info: 'TopComb.secondClassification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassification

#check @TopComb.contractibleSpace_of_retract
/-- info: 'TopComb.contractibleSpace_of_retract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_of_retract

#check @TopComb.BoundaryCollar.pushIcc
/-- info: 'TopComb.BoundaryCollar.pushIcc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.pushIcc

#check @TopComb.BoundaryCollar.pushFun
/-- info: 'TopComb.BoundaryCollar.pushFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.pushFun

#check @TopComb.BoundaryCollar.pushFun_apply
/-- info: 'TopComb.BoundaryCollar.pushFun_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.pushFun_apply

#check @TopComb.BoundaryCollar.pushFun_of_notMem
/-- info: 'TopComb.BoundaryCollar.pushFun_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.pushFun_of_notMem

#check @TopComb.BoundaryCollar.continuous_pushFun
/-- info: 'TopComb.BoundaryCollar.continuous_pushFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.continuous_pushFun

#check @TopComb.BoundaryCollar.pushFun_mem_regular
/-- info: 'TopComb.BoundaryCollar.pushFun_mem_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.pushFun_mem_regular

#check @TopComb.BoundaryCollar.pushFun_of_mem_regular
/-- info: 'TopComb.BoundaryCollar.pushFun_of_mem_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.pushFun_of_mem_regular

#check @TopComb.BoundaryCollar.pushRetraction
/-- info: 'TopComb.BoundaryCollar.pushRetraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.pushRetraction

#check @TopComb.BoundaryCollar.contractibleSpace_regular
/-- info: 'TopComb.BoundaryCollar.contractibleSpace_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.contractibleSpace_regular

#check @TopComb.trivialization_symm_snd
/-- info: 'TopComb.trivialization_symm_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialization_symm_snd

#check @TopComb.trivialization_symm_smul
/-- info: 'TopComb.trivialization_symm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialization_symm_smul

#check @TopComb.trivialization_eq_smul
/-- info: 'TopComb.trivialization_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialization_eq_smul

#check @TopComb.topCoord
/-- info: 'TopComb.topCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topCoord

#check @TopComb.topCoord_smul
/-- info: 'TopComb.topCoord_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topCoord_smul

#check @TopComb.mem_regularTop_trivialization
/-- info: 'TopComb.mem_regularTop_trivialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_regularTop_trivialization

#check @TopComb.topSection
/-- info: 'TopComb.topSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topSection

#check @TopComb.regularTopProj_topSection
/-- info: 'TopComb.regularTopProj_topSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularTopProj_topSection

#check @TopComb.topCoord_topSection
/-- info: 'TopComb.topCoord_topSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topCoord_topSection

#check @TopComb.eq_smul_topSection
/-- info: 'TopComb.eq_smul_topSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_smul_topSection

#check @TopComb.etaCoord
/-- info: 'TopComb.etaCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.etaCoord

#check @TopComb.etaCoord_mk
/-- info: 'TopComb.etaCoord_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.etaCoord_mk

#check @TopComb.sectionMapEquiv
/-- info: 'TopComb.sectionMapEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionMapEquiv

#check @TopComb.sectionMapEquiv_apply
/-- info: 'TopComb.sectionMapEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionMapEquiv_apply

#check @TopComb.sectionSetoid_iff
/-- info: 'TopComb.sectionSetoid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionSetoid_iff

#check @TopComb.sectionClassEquiv
/-- info: 'TopComb.sectionClassEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionClassEquiv

#check @TopComb.pP_regularTop
/-- info: 'TopComb.pP_regularTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pP_regularTop

#check @TopComb.autCoord
/-- info: 'TopComb.autCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.autCoord

#check @TopComb.topCoord_regularTopAut
/-- info: 'TopComb.topCoord_regularTopAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topCoord_regularTopAut

#check @TopComb.sectionMapEquiv_smul
/-- info: 'TopComb.sectionMapEquiv_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionMapEquiv_smul

#check @TopComb.exists_translateMap_homotopic
/-- info: 'TopComb.exists_translateMap_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_translateMap_homotopic

#check @TopComb.rightAut_mem
/-- info: 'TopComb.rightAut_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rightAut_mem

#check @TopComb.rightAutHomeomorph
/-- info: 'TopComb.rightAutHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rightAutHomeomorph

#check @TopComb.rightAutHomeomorph_apply
/-- info: 'TopComb.rightAutHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rightAutHomeomorph_apply

#check @TopComb.autCoord_rightAut
/-- info: 'TopComb.autCoord_rightAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.autCoord_rightAut

#check @TopComb.secondClassInvariantsEquiv
/-- info: 'TopComb.secondClassInvariantsEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassInvariantsEquiv

#check @TopComb.secondClassification_contractible
/-- info: 'TopComb.secondClassification_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassification_contractible

#check @ContinuousMap.homotopic_iff_circleDegree_eq
/-- info: 'ContinuousMap.homotopic_iff_circleDegree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousMap.homotopic_iff_circleDegree_eq

#check @ContinuousMap.circleDegree_mul_left
/-- info: 'ContinuousMap.circleDegree_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousMap.circleDegree_mul_left

#check @ContinuousMap.circleDegree_inv
/-- info: 'ContinuousMap.circleDegree_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousMap.circleDegree_inv

#check @TopComb.circleMapDegree
/-- info: 'TopComb.circleMapDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleMapDegree

#check @TopComb.circleMapDegree_eq_iff
/-- info: 'TopComb.circleMapDegree_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleMapDegree_eq_iff

#check @TopComb.circleMapDegree_translateMap
/-- info: 'TopComb.circleMapDegree_translateMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleMapDegree_translateMap

#check @TopComb.circleMapDegree_translateMap_of_reflection
/-- info: 'TopComb.circleMapDegree_translateMap_of_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleMapDegree_translateMap_of_reflection

#check @TopComb.circleOrbitDegree
/-- info: 'TopComb.circleOrbitDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleOrbitDegree

#check @TopComb.circleOrbitDegree_mk
/-- info: 'TopComb.circleOrbitDegree_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleOrbitDegree_mk

#check @TopComb.bijective_circleOrbitDegree
/-- info: 'TopComb.bijective_circleOrbitDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_circleOrbitDegree

#check @TopComb.circleOrbitClassesEquiv
/-- info: 'TopComb.circleOrbitClassesEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleOrbitClassesEquiv

#check @TopComb.secondClassification_circle
/-- info: 'TopComb.secondClassification_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassification_circle

#check @TopComb.sectionMapEquiv_regularSection
/-- info: 'TopComb.sectionMapEquiv_regularSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionMapEquiv_regularSection

#check @TopComb.eq_sectionMapEquiv_regularSection
/-- info: 'TopComb.eq_sectionMapEquiv_regularSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_sectionMapEquiv_regularSection

#check @TopComb.exists_isReduction_of_map
/-- info: 'TopComb.exists_isReduction_of_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isReduction_of_map

#check @TopComb.secondClassInvariantsEquiv_eq
/-- info: 'TopComb.secondClassInvariantsEquiv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassInvariantsEquiv_eq

#check @TopComb.exists_regular_trivialization
/-- info: 'TopComb.exists_regular_trivialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_regular_trivialization

#check @TopComb.regularMapInvariantsCongr
/-- info: 'TopComb.regularMapInvariantsCongr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularMapInvariantsCongr

#check @TopComb.planeVecCoord
/-- info: 'TopComb.planeVecCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeVecCoord

#check @TopComb.planeCoord
/-- info: 'TopComb.planeCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeCoord

#check @TopComb.continuous_planeCoord
/-- info: 'TopComb.continuous_planeCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_planeCoord

#check @TopComb.smul_eq_of_mem_normalizer
/-- info: 'TopComb.smul_eq_of_mem_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_eq_of_mem_normalizer

#check @TopComb.smul_sigmaE0_of_mem_normalizer
/-- info: 'TopComb.smul_sigmaE0_of_mem_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_sigmaE0_of_mem_normalizer

#check @TopComb.planeCoord_sq_add_sq
/-- info: 'TopComb.planeCoord_sq_add_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeCoord_sq_add_sq

#check @TopComb.norm_planeCoord
/-- info: 'TopComb.norm_planeCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_planeCoord

#check @TopComb.exists_smul_sigmaE1_of_mem_normalizer
/-- info: 'TopComb.exists_smul_sigmaE1_of_mem_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_sigmaE1_of_mem_normalizer

#check @TopComb.exists_planeCoord_mul
/-- info: 'TopComb.exists_planeCoord_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_planeCoord_mul

#check @TopComb.mem_normalizer_orthogonalStabilizer_one_iff
/-- info: 'TopComb.mem_normalizer_orthogonalStabilizer_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalizer_orthogonalStabilizer_one_iff

#check @TopComb.normalizerCirclePoint
/-- info: 'TopComb.normalizerCirclePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerCirclePoint

#check @TopComb.coe_normalizerCirclePoint
/-- info: 'TopComb.coe_normalizerCirclePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_normalizerCirclePoint

#check @TopComb.continuous_normalizerCirclePoint
/-- info: 'TopComb.continuous_normalizerCirclePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_normalizerCirclePoint

#check @TopComb.exists_normalizerCirclePoint_mul
/-- info: 'TopComb.exists_normalizerCirclePoint_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_normalizerCirclePoint_mul

#check @TopComb.normalizerCirclePoint_eq_iff
/-- info: 'TopComb.normalizerCirclePoint_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerCirclePoint_eq_iff

#check @TopComb.orthogonalCircleFun
/-- info: 'TopComb.orthogonalCircleFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalCircleFun

#check @TopComb.continuous_orthogonalCircleFun
/-- info: 'TopComb.continuous_orthogonalCircleFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orthogonalCircleFun

#check @TopComb.planeCoord_planeRotation
/-- info: 'TopComb.planeCoord_planeRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeCoord_planeRotation

#check @TopComb.bijective_orthogonalCircleFun
/-- info: 'TopComb.bijective_orthogonalCircleFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_orthogonalCircleFun

#check @TopComb.orthogonalCircle
/-- info: 'TopComb.orthogonalCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalCircle

#check @TopComb.orthogonalCircle_mk
/-- info: 'TopComb.orthogonalCircle_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalCircle_mk

#check @TopComb.orthogonalCircle_smul
/-- info: 'TopComb.orthogonalCircle_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalCircle_smul

#check @TopComb.planeFlip_mem_normalizer
/-- info: 'TopComb.planeFlip_mem_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeFlip_mem_normalizer

#check @TopComb.exists_orthogonalCircle_smul_inv
/-- info: 'TopComb.exists_orthogonalCircle_smul_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthogonalCircle_smul_inv

#check @TopComb.norm_diskCollar
/-- info: 'TopComb.norm_diskCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_diskCollar

#check @TopComb.diskCollar
/-- info: 'TopComb.diskCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskCollar

#check @TopComb.coe_diskCollar_onI_zero
/-- info: 'TopComb.coe_diskCollar_onI_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_diskCollar_onI_zero

#check @TopComb.diskOrbitStructure_onI_zero
/-- info: 'TopComb.diskOrbitStructure_onI_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskOrbitStructure_onI_zero

#check @TopComb.diskOrbitStructure_of_forall_ne
/-- info: 'TopComb.diskOrbitStructure_of_forall_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskOrbitStructure_of_forall_ne

#check @TopComb.secondClassification_orthogonal
/-- info: 'TopComb.secondClassification_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassification_orthogonal
