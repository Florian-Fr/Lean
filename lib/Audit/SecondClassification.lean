module

import TopComb.TransformationGroups.SecondClassificationBridge
import TopComb.TransformationGroups.SecondClassificationProper
import TopComb.TransformationGroups.SecondClassificationSpace
import TopComb.TransformationGroups.SecondClassificationTube
import TopComb.TransformationGroups.SecondClassificationSections

/-! # Axiom audit of the library: the encodings of the second classification

Prints the statements of the modules `TopComb.TransformationGroups.SecondClassification*` (the
group `S` of Sections V.6 and V.7 of Bredon's *Introduction to Compact Transformation Groups* and
its actions, proper `G`-spaces, the spaces `Y(ρ, (Q, f))`, the sections of `η|B₁` with the action
of `Φ₀`, maps of pairs, principal bundles over contractible spaces and Theorem V.3.2 with a
parameter) and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/SecondClassification.lean`. -/

#check @TopComb.normalizerInfQuotient
/-- info: 'TopComb.normalizerInfQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerInfQuotient

#check @TopComb.mem_normalizerInfQuotient
/-- info: 'TopComb.mem_normalizerInfQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalizerInfQuotient

#check @TopComb.normalizerInfToQuotient
/-- info: 'TopComb.normalizerInfToQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerInfToQuotient

#check @TopComb.normalizerInfToQuotient_apply
/-- info: 'TopComb.normalizerInfToQuotient_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerInfToQuotient_apply

#check @TopComb.range_normalizerInfToQuotient
/-- info: 'TopComb.range_normalizerInfToQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_normalizerInfToQuotient

#check @TopComb.ker_normalizerInfToQuotient
/-- info: 'TopComb.ker_normalizerInfToQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ker_normalizerInfToQuotient

#check @TopComb.normalizerInfQuotientMk
/-- info: 'TopComb.normalizerInfQuotientMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerInfQuotientMk

#check @TopComb.coe_normalizerInfQuotientMk
/-- info: 'TopComb.coe_normalizerInfQuotientMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_normalizerInfQuotientMk

#check @TopComb.surjective_normalizerInfQuotientMk
/-- info: 'TopComb.surjective_normalizerInfQuotientMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_normalizerInfQuotientMk

#check @TopComb.normalizerInfQuotientEquiv
/-- info: 'TopComb.normalizerInfQuotientEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerInfQuotientEquiv

#check @TopComb.normalizerInfQuotientEquiv_mk
/-- info: 'TopComb.normalizerInfQuotientEquiv_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerInfQuotientEquiv_mk

#check @TopComb.isHomeomorph_normalizerInfQuotientEquiv
/-- info: 'TopComb.isHomeomorph_normalizerInfQuotientEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomeomorph_normalizerInfQuotientEquiv

#check @TopComb.SecondClassification.cylinderAction
/-- info: 'TopComb.SecondClassification.cylinderAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SecondClassification.cylinderAction

#check @TopComb.SecondClassification.targetAction
/-- info: 'TopComb.SecondClassification.targetAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SecondClassification.targetAction

#check @TopComb.normalizerInfQuotient_smul_cylinder
/-- info: 'TopComb.normalizerInfQuotient_smul_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerInfQuotient_smul_cylinder

#check @TopComb.normalizerInfQuotient_smul_target
/-- info: 'TopComb.normalizerInfQuotient_smul_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerInfQuotient_smul_target

#check @TopComb.normalizerInfQuotientMk_smul_source
/-- info: 'TopComb.normalizerInfQuotientMk_smul_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerInfQuotientMk_smul_source

#check @TopComb.normalizerInfQuotientMk_smul_mkCyl
/-- info: 'TopComb.normalizerInfQuotientMk_smul_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerInfQuotientMk_smul_mkCyl

#check @TopComb.normalizerInfQuotientMk_smul_mkBase
/-- info: 'TopComb.normalizerInfQuotientMk_smul_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerInfQuotientMk_smul_mkBase

#check @TopComb.normalizerInfQuotientEquiv_smul_source
/-- info: 'TopComb.normalizerInfQuotientEquiv_smul_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerInfQuotientEquiv_smul_source

#check @TopComb.normalizerInfQuotientMk_smul_target
/-- info: 'TopComb.normalizerInfQuotientMk_smul_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerInfQuotientMk_smul_target

#check @TopComb.normalizerInfQuotient_smul_mkCyl
/-- info: 'TopComb.normalizerInfQuotient_smul_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerInfQuotient_smul_mkCyl

#check @TopComb.normalizerInfQuotient_smul_mkBase
/-- info: 'TopComb.normalizerInfQuotient_smul_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerInfQuotient_smul_mkBase

#check @TopComb.cosetProjection_normalizerInfQuotient_smul
/-- info: 'TopComb.cosetProjection_normalizerInfQuotient_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetProjection_normalizerInfQuotient_smul

#check @TopComb.smulCommClass_normalizerInfQuotient_cylinder
/-- info: 'TopComb.smulCommClass_normalizerInfQuotient_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulCommClass_normalizerInfQuotient_cylinder

#check @TopComb.smulCommClass_normalizerInfQuotient_target
/-- info: 'TopComb.smulCommClass_normalizerInfQuotient_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulCommClass_normalizerInfQuotient_target

#check @TopComb.smulCommClass_normalizerInfQuotient_source
/-- info: 'TopComb.smulCommClass_normalizerInfQuotient_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulCommClass_normalizerInfQuotient_source

#check @TopComb.t2Space_normalizerQuotient
/-- info: 'TopComb.t2Space_normalizerQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_normalizerQuotient

#check @TopComb.compactSpace_normalizerInfQuotient
/-- info: 'TopComb.compactSpace_normalizerInfQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_normalizerInfQuotient

#check @TopComb.isClosed_normalizerInfQuotient
/-- info: 'TopComb.isClosed_normalizerInfQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_normalizerInfQuotient

#check @TopComb.continuousSMul_normalizerInfQuotient_cylinder
/-- info: 'TopComb.continuousSMul_normalizerInfQuotient_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_normalizerInfQuotient_cylinder

#check @TopComb.continuousSMul_normalizerInfQuotient_target
/-- info: 'TopComb.continuousSMul_normalizerInfQuotient_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_normalizerInfQuotient_target

#check @TopComb.normalizerCosetMap
/-- info: 'TopComb.normalizerCosetMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerCosetMap

#check @TopComb.normalizerCosetMap_mk
/-- info: 'TopComb.normalizerCosetMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerCosetMap_mk

#check @TopComb.bijective_normalizerCosetMap
/-- info: 'TopComb.bijective_normalizerCosetMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_normalizerCosetMap

#check @TopComb.continuous_normalizerCosetMap
/-- info: 'TopComb.continuous_normalizerCosetMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_normalizerCosetMap

#check @TopComb.isOpenMap_normalizerCosetMap
/-- info: 'TopComb.isOpenMap_normalizerCosetMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenMap_normalizerCosetMap

#check @TopComb.exists_localSection_normalizerInfQuotient
/-- info: 'TopComb.exists_localSection_normalizerInfQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_localSection_normalizerInfQuotient

#check @TopComb.BundleChart.transport
/-- info: 'TopComb.BundleChart.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.transport

#check @TopComb.HasEquivariantCharts.transport
/-- info: 'TopComb.HasEquivariantCharts.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.transport

#check @TopComb.balancedProductTransport
/-- info: 'TopComb.balancedProductTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProductTransport

#check @TopComb.balancedProductTransport_mk
/-- info: 'TopComb.balancedProductTransport_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProductTransport_mk

#check @TopComb.balancedProductTransport_symm_mk
/-- info: 'TopComb.balancedProductTransport_symm_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProductTransport_symm_mk

#check @TopComb.IsProperTube
/-- info: 'TopComb.IsProperTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProperTube

#check @TopComb.hasCylinderSections_of_isPreconnected
/-- info: 'TopComb.hasCylinderSections_of_isPreconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCylinderSections_of_isPreconnected

#check @TopComb.isProperTube_of_isPreconnected
/-- info: 'TopComb.isProperTube_of_isPreconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isProperTube_of_isPreconnected

#check @TopComb.IsProper
/-- info: 'TopComb.IsProper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProper

#check @TopComb.isProper_of_isProperTube
/-- info: 'TopComb.isProper_of_isProperTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isProper_of_isProperTube

#check @TopComb.bundleRestrict
/-- info: 'TopComb.bundleRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bundleRestrict

#check @TopComb.mem_bundleRestrict
/-- info: 'TopComb.mem_bundleRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_bundleRestrict

#check @TopComb.bundleRestrictProj
/-- info: 'TopComb.bundleRestrictProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bundleRestrictProj

#check @TopComb.apply_bundleRestrictProj
/-- info: 'TopComb.apply_bundleRestrictProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apply_bundleRestrictProj

#check @TopComb.bundleRestrictProj_eq_iff
/-- info: 'TopComb.bundleRestrictProj_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bundleRestrictProj_eq_iff

#check @TopComb.continuous_bundleRestrictProj
/-- info: 'TopComb.continuous_bundleRestrictProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_bundleRestrictProj

#check @TopComb.hasEquivariantCharts_bundleRestrict
/-- info: 'TopComb.hasEquivariantCharts_bundleRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEquivariantCharts_bundleRestrict

#check @TopComb.balancedProj_smul
/-- info: 'TopComb.balancedProj_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProj_smul

#check @TopComb.exists_smul_eq_of_balancedProj_eq
/-- info: 'TopComb.exists_smul_eq_of_balancedProj_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_eq_of_balancedProj_eq

#check @TopComb.stabilizer_balancedProduct_mk_one
/-- info: 'TopComb.stabilizer_balancedProduct_mk_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_balancedProduct_mk_one

#check @TopComb.orbitTypeOf_balancedProduct_eq_mk
/-- info: 'TopComb.orbitTypeOf_balancedProduct_eq_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeOf_balancedProduct_eq_mk

#check @TopComb.isQuotientMap_balancedProj
/-- info: 'TopComb.isQuotientMap_balancedProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isQuotientMap_balancedProj

#check @TopComb.balancedOrbitHomeomorph
/-- info: 'TopComb.balancedOrbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedOrbitHomeomorph

#check @TopComb.balancedSpaceOver
/-- info: 'TopComb.balancedSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedSpaceOver

#check @TopComb.balancedSpaceOver_proj
/-- info: 'TopComb.balancedSpaceOver_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedSpaceOver_proj

#check @TopComb.continuousConstSMul_balancedProduct
/-- info: 'TopComb.continuousConstSMul_balancedProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousConstSMul_balancedProduct

#check @TopComb.BoundaryCollar.isEmbedding_top
/-- info: 'TopComb.BoundaryCollar.isEmbedding_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isEmbedding_top

#check @TopComb.BoundaryCollar.coe_top_apply
/-- info: 'TopComb.BoundaryCollar.coe_top_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.coe_top_apply

#check @TopComb.regularTop
/-- info: 'TopComb.regularTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularTop

#check @TopComb.regularTopProj
/-- info: 'TopComb.regularTopProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularTopProj

#check @TopComb.coe_pP_regularTop
/-- info: 'TopComb.coe_pP_regularTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_pP_regularTop

#check @TopComb.hasEquivariantCharts_regularTop
/-- info: 'TopComb.hasEquivariantCharts_regularTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEquivariantCharts_regularTop

#check @TopComb.regularSpaceOver
/-- info: 'TopComb.regularSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularSpaceOver

#check @TopComb.regularSpaceOver_proj
/-- info: 'TopComb.regularSpaceOver_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularSpaceOver_proj

#check @TopComb.mem_topPart_regularSpaceOver_iff
/-- info: 'TopComb.mem_topPart_regularSpaceOver_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_topPart_regularSpaceOver_iff

#check @TopComb.regularTopMap
/-- info: 'TopComb.regularTopMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularTopMap

#check @TopComb.regularTopMap_mk
/-- info: 'TopComb.regularTopMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularTopMap_mk

#check @TopComb.regularTopHomeomorph
/-- info: 'TopComb.regularTopHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularTopHomeomorph

#check @TopComb.regularTopHomeomorph_mk
/-- info: 'TopComb.regularTopHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularTopHomeomorph_mk

#check @TopComb.orbitType_regular_of_forall_ne
/-- info: 'TopComb.orbitType_regular_of_forall_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitType_regular_of_forall_ne

#check @TopComb.orbitType_segment_of_forall_ne
/-- info: 'TopComb.orbitType_segment_of_forall_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitType_segment_of_forall_ne

#check @TopComb.singularSpaceOver
/-- info: 'TopComb.singularSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularSpaceOver

#check @TopComb.singularSpaceOver_proj
/-- info: 'TopComb.singularSpaceOver_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularSpaceOver_proj

#check @TopComb.secondClassReductionHomeomorph
/-- info: 'TopComb.secondClassReductionHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassReductionHomeomorph

#check @TopComb.secondClassReductionHomeomorph_mk
/-- info: 'TopComb.secondClassReductionHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassReductionHomeomorph_mk

#check @TopComb.secondClassPsi
/-- info: 'TopComb.secondClassPsi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassPsi

#check @TopComb.secondClassPsi_apply
/-- info: 'TopComb.secondClassPsi_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassPsi_apply

#check @TopComb.secondClassPsi_mk
/-- info: 'TopComb.secondClassPsi_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassPsi_mk

#check @TopComb.secondClassPsi_proj
/-- info: 'TopComb.secondClassPsi_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassPsi_proj

#check @TopComb.secondClassSpace
/-- info: 'TopComb.secondClassSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassSpace

#check @TopComb.secondClassSpaceOver
/-- info: 'TopComb.secondClassSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassSpaceOver

#check @TopComb.CylinderAttach.cylMap_eq_inlMap_iff
/-- info: 'TopComb.CylinderAttach.cylMap_eq_inlMap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.cylMap_eq_inlMap_iff

#check @TopComb.cylinderHomeomorphOfSource
/-- info: 'TopComb.cylinderHomeomorphOfSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderHomeomorphOfSource

#check @TopComb.cylinderHomeomorphOfSource_mkCyl
/-- info: 'TopComb.cylinderHomeomorphOfSource_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderHomeomorphOfSource_mkCyl

#check @TopComb.cylinderHomeomorphOfSource_mkBase
/-- info: 'TopComb.cylinderHomeomorphOfSource_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderHomeomorphOfSource_mkBase

#check @TopComb.mem_topPart_iff_mem_range
/-- info: 'TopComb.mem_topPart_iff_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_topPart_iff_mem_range

#check @TopComb.secondClassTopHomeomorph
/-- info: 'TopComb.secondClassTopHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassTopHomeomorph

#check @TopComb.coe_secondClassTopHomeomorph_mk
/-- info: 'TopComb.coe_secondClassTopHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_secondClassTopHomeomorph_mk

#check @TopComb.secondClassPsi_secondClassTopHomeomorph
/-- info: 'TopComb.secondClassPsi_secondClassTopHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassPsi_secondClassTopHomeomorph

#check @TopComb.secondClassSpaceOver_proj
/-- info: 'TopComb.secondClassSpaceOver_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassSpaceOver_proj

#check @TopComb.range_cylMap_secondClassSpace
/-- info: 'TopComb.range_cylMap_secondClassSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_cylMap_secondClassSpace

#check @TopComb.secondClassCylHomeomorph
/-- info: 'TopComb.secondClassCylHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassCylHomeomorph

#check @TopComb.coe_secondClassCylHomeomorph
/-- info: 'TopComb.coe_secondClassCylHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_secondClassCylHomeomorph

#check @TopComb.secondClassTubeHomeomorph
/-- info: 'TopComb.secondClassTubeHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassTubeHomeomorph

#check @TopComb.coe_secondClassTubeHomeomorph_mkCyl
/-- info: 'TopComb.coe_secondClassTubeHomeomorph_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_secondClassTubeHomeomorph_mkCyl

#check @TopComb.coe_secondClassTubeHomeomorph_mkBase
/-- info: 'TopComb.coe_secondClassTubeHomeomorph_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_secondClassTubeHomeomorph_mkBase

#check @TopComb.secondClassTopHomeomorph_smul
/-- info: 'TopComb.secondClassTopHomeomorph_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassTopHomeomorph_smul

#check @TopComb.isProper_secondClassSpaceOver
/-- info: 'TopComb.isProper_secondClassSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isProper_secondClassSpaceOver

#check @TopComb.HasEquivariantCharts.exists_section_of_contractibleSpace
/-- info: 'TopComb.HasEquivariantCharts.exists_section_of_contractibleSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.exists_section_of_contractibleSpace

#check @TopComb.HasEquivariantCharts.exists_trivialization_of_contractibleSpace
/-- info: 'TopComb.HasEquivariantCharts.exists_trivialization_of_contractibleSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.exists_trivialization_of_contractibleSpace

#check @TopComb.PairMap
/-- info: 'TopComb.PairMap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairMap

#check @TopComb.pairSetoid
/-- info: 'TopComb.pairSetoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairSetoid

#check @TopComb.PairClasses
/-- info: 'TopComb.PairClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairClasses

#check @TopComb.ReductionSections
/-- info: 'TopComb.ReductionSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReductionSections

#check @TopComb.sectionSetoid
/-- info: 'TopComb.sectionSetoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionSetoid

#check @TopComb.SectionClasses
/-- info: 'TopComb.SectionClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SectionClasses

#check @TopComb.bundleAutGroup
/-- info: 'TopComb.bundleAutGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bundleAutGroup

#check @TopComb.bundleAutGroup_smul
/-- info: 'TopComb.bundleAutGroup_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bundleAutGroup_smul

#check @TopComb.bundleAutGroup_proj
/-- info: 'TopComb.bundleAutGroup_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bundleAutGroup_proj

#check @TopComb.etaMap
/-- info: 'TopComb.etaMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.etaMap

#check @TopComb.etaMap_mk
/-- info: 'TopComb.etaMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.etaMap_mk

#check @TopComb.etaMap_one
/-- info: 'TopComb.etaMap_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.etaMap_one

#check @TopComb.etaMap_mul
/-- info: 'TopComb.etaMap_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.etaMap_mul

#check @TopComb.balancedProj_etaMap
/-- info: 'TopComb.balancedProj_etaMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProj_etaMap

#check @TopComb.sectionAction
/-- info: 'TopComb.sectionAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionAction

#check @TopComb.coe_sectionAction_smul
/-- info: 'TopComb.coe_sectionAction_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_sectionAction_smul

#check @TopComb.sectionClassAction
/-- info: 'TopComb.sectionClassAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionClassAction

#check @TopComb.regularTopAut
/-- info: 'TopComb.regularTopAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularTopAut

#check @TopComb.coe_regularTopAut_apply
/-- info: 'TopComb.coe_regularTopAut_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_regularTopAut_apply

#check @TopComb.regularTopAutHom
/-- info: 'TopComb.regularTopAutHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularTopAutHom

#check @TopComb.secondClassPhi0
/-- info: 'TopComb.secondClassPhi0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassPhi0

#check @TopComb.regularAutSectionAction
/-- info: 'TopComb.regularAutSectionAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularAutSectionAction

#check @TopComb.SecondClassInvariants
/-- info: 'TopComb.SecondClassInvariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SecondClassInvariants

#check @TopComb.balancedProductProdHomeomorph
/-- info: 'TopComb.balancedProductProdHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProductProdHomeomorph

#check @TopComb.balancedProductProdHomeomorph_mk
/-- info: 'TopComb.balancedProductProdHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProductProdHomeomorph_mk

#check @TopComb.balancedProductProdHomeomorph_symm_mk
/-- info: 'TopComb.balancedProductProdHomeomorph_symm_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProductProdHomeomorph_symm_mk

#check @TopComb.HasEquivariantCharts.prodMap_id
/-- info: 'TopComb.HasEquivariantCharts.prodMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.prodMap_id

#check @TopComb.exists_unique_reductionHomotopy
/-- info: 'TopComb.exists_unique_reductionHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_unique_reductionHomotopy
