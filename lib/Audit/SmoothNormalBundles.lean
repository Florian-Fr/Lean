module

import TopComb.TransformationGroups.SmoothNormalBundles.EquivariantNormalBundle
import TopComb.TransformationGroups.SmoothNormalBundles.NormalBundle
import TopComb.TransformationGroups.SmoothNormalBundles.NormalOrbitTypeOrder
import TopComb.TransformationGroups.SmoothNormalBundles.NormalRepresentationMaps
import TopComb.TransformationGroups.SmoothNormalBundles.OrbitNormalBundle
import TopComb.TransformationGroups.SmoothNormalBundles.StratumNormalBundle
import TopComb.TransformationGroups.SmoothNormalBundles.StratumStructureGroup
import TopComb.TransformationGroups.SmoothNormalBundles.TangentSubspace

/-! Axiom audit of normal bundles of orbits and strata of smooth actions, tom Dieck I.9. -/

#check @TopComb.submanifoldNormalSpaceMap
/--
info: 'TopComb.submanifoldNormalSpaceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.submanifoldNormalSpaceMap

#check @TopComb.submanifoldNormalMap
/--
info: 'TopComb.submanifoldNormalMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.submanifoldNormalMap

#check @TopComb.coe_proj_submanifoldNormalMap
/--
info: 'TopComb.coe_proj_submanifoldNormalMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_proj_submanifoldNormalMap

#check @TopComb.submanifoldNormalMap_normalClass
/--
info: 'TopComb.submanifoldNormalMap_normalClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.submanifoldNormalMap_normalClass

#check @TopComb.linearAt_submanifoldNormalMap
/--
info: 'TopComb.linearAt_submanifoldNormalMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearAt_submanifoldNormalMap

#check @TopComb.linearEquivAt_submanifoldNormalMap
/--
info: 'TopComb.linearEquivAt_submanifoldNormalMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearEquivAt_submanifoldNormalMap

#check @TopComb.continuous_submanifoldNormalMap
/--
info: 'TopComb.continuous_submanifoldNormalMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_submanifoldNormalMap

#check @TopComb.mdifferentiable_translation
/--
info: 'TopComb.mdifferentiable_translation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mdifferentiable_translation

#check @TopComb.normalMulAction
/--
info: 'TopComb.normalMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalMulAction

#check @TopComb.continuousSMul_normalMulAction
/--
info: 'TopComb.continuousSMul_normalMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_normalMulAction

#check @TopComb.equivariantNormalBundle
/--
info: 'TopComb.equivariantNormalBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantNormalBundle

#check @TopComb.equivariantNormalBundle_smul
/--
info: 'TopComb.equivariantNormalBundle_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantNormalBundle_smul

#check @TopComb.equivariantNormalMap
/--
info: 'TopComb.equivariantNormalMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantNormalMap

#check @TopComb.equivariantNormalMap_mk
/--
info: 'TopComb.equivariantNormalMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantNormalMap_mk

#check @TopComb.equivariantNormalMap_smul
/--
info: 'TopComb.equivariantNormalMap_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantNormalMap_smul

#check @TopComb.restrictEquivariantMap
/--
info: 'TopComb.restrictEquivariantMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restrictEquivariantMap

#check @TopComb.equivariantNormalBundleIso
/--
info: 'TopComb.equivariantNormalBundleIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantNormalBundleIso

#check @TopComb.SubmanifoldNormalSpace
/--
info: 'TopComb.SubmanifoldNormalSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldNormalSpace

#check @TopComb.normalClass
/--
info: 'TopComb.normalClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalClass

#check @TopComb.normalClass_surjective
/--
info: 'TopComb.normalClass_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalClass_surjective

#check @TopComb.normalTopology
/--
info: 'TopComb.normalTopology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalTopology

#check @TopComb.exists_tangent_frame
/--
info: 'TopComb.exists_tangent_frame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tangent_frame

#check @TopComb.exists_normal_frame
/--
info: 'TopComb.exists_normal_frame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_normal_frame

#check @TopComb.isOpenQuotientMap_normalClass
/--
info: 'TopComb.isOpenQuotientMap_normalClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenQuotientMap_normalClass

#check @TopComb.submanifoldNormalBundle
/--
info: 'TopComb.submanifoldNormalBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.submanifoldNormalBundle

#check @TopComb.finrank_submanifoldNormalSpace_add
/--
info: 'TopComb.finrank_submanifoldNormalSpace_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_submanifoldNormalSpace_add

#check @TopComb.IsNormalTypeLE
/--
info: 'TopComb.IsNormalTypeLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNormalTypeLE

#check @TopComb.mk_zero_mem_normalStratum
/--
info: 'TopComb.mk_zero_mem_normalStratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_zero_mem_normalStratum

#check @TopComb.isNormalTypeLE_refl
/--
info: 'TopComb.isNormalTypeLE_refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNormalTypeLE_refl

#check @TopComb.IsNormalTypeLE.exists_mem_normalStratum
/--
info: 'TopComb.IsNormalTypeLE.exists_mem_normalStratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNormalTypeLE.exists_mem_normalStratum

#check @TopComb.IsNormalTypeLE.trans
/--
info: 'TopComb.IsNormalTypeLE.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNormalTypeLE.trans

#check @TopComb.IsNormalTypeLE.of_isConjugatePair_right
/--
info: 'TopComb.IsNormalTypeLE.of_isConjugatePair_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNormalTypeLE.of_isConjugatePair_right

#check @TopComb.isNormalTypeLE_of_isConjugatePair
/--
info: 'TopComb.isNormalTypeLE_of_isConjugatePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNormalTypeLE_of_isConjugatePair

#check @TopComb.IsNormalTypeLE.exists_isotropy
/--
info: 'TopComb.IsNormalTypeLE.exists_isotropy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNormalTypeLE.exists_isotropy

#check @TopComb.IsNormalTypeLE.antisymm
/--
info: 'TopComb.IsNormalTypeLE.antisymm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNormalTypeLE.antisymm

#check @TopComb.NormalPair
/--
info: 'TopComb.NormalPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPair

#check @TopComb.NormalPair.Space
/--
info: 'TopComb.NormalPair.Space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPair.Space

#check @TopComb.NormalPair.fixedVectorSubspace_eq_bot
/--
info: 'TopComb.NormalPair.fixedVectorSubspace_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPair.fixedVectorSubspace_eq_bot

#check @TopComb.exists_normalPair
/--
info: 'TopComb.exists_normalPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_normalPair

#check @TopComb.normalPairSetoid
/--
info: 'TopComb.normalPairSetoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalPairSetoid

#check @TopComb.NormalOrbitType
/--
info: 'TopComb.NormalOrbitType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalOrbitType

#check @TopComb.NormalOrbitType.mk
/--
info: 'TopComb.NormalOrbitType.mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalOrbitType.mk

#check @TopComb.NormalOrbitType.mk_group_space
/--
info: 'TopComb.NormalOrbitType.mk_group_space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalOrbitType.mk_group_space

#check @TopComb.NormalOrbitType.mk_eq_mk_iff
/--
info: 'TopComb.NormalOrbitType.mk_eq_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalOrbitType.mk_eq_mk_iff

#check @TopComb.normalOrbitTypePartialOrder
/--
info: 'TopComb.normalOrbitTypePartialOrder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalOrbitTypePartialOrder

#check @TopComb.normalOrbitType_mk_le_mk_iff
/--
info: 'TopComb.normalOrbitType_mk_le_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalOrbitType_mk_le_mk_iff

#check @TopComb.isConjugatePair_normalRepresentation_of_map
/--
info: 'TopComb.isConjugatePair_normalRepresentation_of_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConjugatePair_normalRepresentation_of_map

#check @TopComb.mem_normalStratum_iff_of_map
/--
info: 'TopComb.mem_normalStratum_iff_of_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalStratum_iff_of_map

#check @TopComb.mem_normalStratum_iff_of_isLocalDiffeomorph
/--
info: 'TopComb.mem_normalStratum_iff_of_isLocalDiffeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalStratum_iff_of_isLocalDiffeomorph

#check @TopComb.TwistedProduct.pairMap
/--
info: 'TopComb.TwistedProduct.pairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.pairMap

#check @TopComb.TwistedProduct.pairMap_mk
/--
info: 'TopComb.TwistedProduct.pairMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.pairMap_mk

#check @TopComb.TwistedProduct.pairMap_smul
/--
info: 'TopComb.TwistedProduct.pairMap_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.pairMap_smul

#check @TopComb.TwistedProduct.pairMap_surjective
/--
info: 'TopComb.TwistedProduct.pairMap_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.pairMap_surjective

#check @TopComb.secondCountableTopology_twistedProduct
/--
info: 'TopComb.secondCountableTopology_twistedProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondCountableTopology_twistedProduct

#check @TopComb.finrank_subgroupModelSpace_stabilizer_smul
/--
info: 'TopComb.finrank_subgroupModelSpace_stabilizer_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_subgroupModelSpace_stabilizer_smul

#check @TopComb.finrank_subgroupModelSpace_of_conj
/--
info: 'TopComb.finrank_subgroupModelSpace_of_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_subgroupModelSpace_of_conj

#check @TopComb.contMDiff_pairMap
/--
info: 'TopComb.contMDiff_pairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_pairMap

#check @TopComb.surjective_mfderiv_pairMap
/--
info: 'TopComb.surjective_mfderiv_pairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_mfderiv_pairMap

#check @TopComb.eq_zero_of_mfderiv_mk'_eq_zero
/--
info: 'TopComb.eq_zero_of_mfderiv_mk'_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_mfderiv_mk'_eq_zero

#check @TopComb.smul_eq_self_of_smul_sub_eq
/--
info: 'TopComb.smul_eq_self_of_smul_sub_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_eq_self_of_smul_sub_eq

#check @TopComb.mem_normalStratum_pairMap_iff
/--
info: 'TopComb.mem_normalStratum_pairMap_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalStratum_pairMap_iff

#check @TopComb.EquivariantVectorBundle.cosetsToSpace
/--
info: 'TopComb.EquivariantVectorBundle.cosetsToSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.cosetsToSpace

#check @TopComb.EquivariantVectorBundle.cosetsToSpace_coe
/--
info: 'TopComb.EquivariantVectorBundle.cosetsToSpace_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.cosetsToSpace_coe

#check @TopComb.EquivariantVectorBundle.orbitFibreMap
/--
info: 'TopComb.EquivariantVectorBundle.orbitFibreMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.orbitFibreMap

#check @TopComb.EquivariantVectorBundle.orbitFibreMap_mk
/--
info: 'TopComb.EquivariantVectorBundle.orbitFibreMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.orbitFibreMap_mk

#check @TopComb.EquivariantVectorBundle.orbitFibreMap_smul
/--
info: 'TopComb.EquivariantVectorBundle.orbitFibreMap_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.orbitFibreMap_smul

#check @TopComb.EquivariantVectorBundle.continuous_orbitFibreMap
/--
info: 'TopComb.EquivariantVectorBundle.continuous_orbitFibreMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.continuous_orbitFibreMap

#check @TopComb.EquivariantVectorBundle.localObjectIsoInduced
/--
info: 'TopComb.EquivariantVectorBundle.localObjectIsoInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.localObjectIsoInduced

#check @TopComb.EquivariantVectorBundle.inducedTo_localObjectIsoInduced
/--
info: 'TopComb.EquivariantVectorBundle.inducedTo_localObjectIsoInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.inducedTo_localObjectIsoInduced

#check @TopComb.EquivariantVectorBundle.isHomeomorph_inducedTo
/--
info: 'TopComb.EquivariantVectorBundle.isHomeomorph_inducedTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isHomeomorph_inducedTo

#check @TopComb.EquivariantVectorBundle.isHomeomorph_orbitFibreMap
/--
info: 'TopComb.EquivariantVectorBundle.isHomeomorph_orbitFibreMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isHomeomorph_orbitFibreMap

#check @TopComb.IsSmoothTube.isSubmanifoldAt_orbit
/--
info: 'TopComb.IsSmoothTube.isSubmanifoldAt_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.isSubmanifoldAt_orbit

#check @TopComb.isSubmanifoldAt_orbit
/--
info: 'TopComb.isSubmanifoldAt_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSubmanifoldAt_orbit

#check @TopComb.isSmoothSubmanifold_orbit
/--
info: 'TopComb.isSmoothSubmanifold_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothSubmanifold_orbit

#check @TopComb.subsetTangentSpace_univ
/--
info: 'TopComb.subsetTangentSpace_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsetTangentSpace_univ

#check @TopComb.subsetTangentSpace_orbit
/--
info: 'TopComb.subsetTangentSpace_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsetTangentSpace_orbit

#check @TopComb.orbitSubMulAction
/--
info: 'TopComb.orbitSubMulAction' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitSubMulAction

#check @TopComb.orbitPoint
/--
info: 'TopComb.orbitPoint' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitPoint

#check @TopComb.smul_orbitPoint
/--
info: 'TopComb.smul_orbitPoint' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_orbitPoint

#check @TopComb.orbitNormalBundle
/--
info: 'TopComb.orbitNormalBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitNormalBundle

#check @TopComb.orbitNormalFibreEquiv
/--
info: 'TopComb.orbitNormalFibreEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitNormalFibreEquiv

#check @TopComb.orbitNormalFibreEquiv_mk
/--
info: 'TopComb.orbitNormalFibreEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitNormalFibreEquiv_mk

#check @TopComb.orbitNormalFibreEquiv_smul
/--
info: 'TopComb.orbitNormalFibreEquiv_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitNormalFibreEquiv_smul

#check @TopComb.isHomeomorph_cosetsToSpace_orbitPoint
/--
info: 'TopComb.isHomeomorph_cosetsToSpace_orbitPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomeomorph_cosetsToSpace_orbitPoint

#check @TopComb.orbitNormalBundleIso
/--
info: 'TopComb.orbitNormalBundleIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitNormalBundleIso

#check @TopComb.exists_homeomorph_orbitNormalBundle
/--
info: 'TopComb.exists_homeomorph_orbitNormalBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_orbitNormalBundle

#check @TopComb.IsSmoothSubmanifold.preimage_of_isLocalDiffeomorph
/--
info: 'TopComb.IsSmoothSubmanifold.preimage_of_isLocalDiffeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothSubmanifold.preimage_of_isLocalDiffeomorph

#check @TopComb.isOpenMap_tangentMap
/--
info: 'TopComb.isOpenMap_tangentMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenMap_tangentMap

#check @TopComb.isOpenEmbedding_submanifoldNormalMap
/--
info: 'TopComb.isOpenEmbedding_submanifoldNormalMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_submanifoldNormalMap

#check @TopComb.mkNormalRepresentation
/--
info: 'TopComb.mkNormalRepresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mkNormalRepresentation

#check @TopComb.mem_subsetTangentSpace_pointsOfType_stabilizer_iff
/--
info: 'TopComb.mem_subsetTangentSpace_pointsOfType_stabilizer_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_subsetTangentSpace_pointsOfType_stabilizer_iff

#check @TopComb.mem_subsetTangentSpace_pointsOfType_iff
/--
info: 'TopComb.mem_subsetTangentSpace_pointsOfType_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_subsetTangentSpace_pointsOfType_iff

#check @TopComb.stratumNormalBundle
/--
info: 'TopComb.stratumNormalBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stratumNormalBundle

#check @TopComb.stratumNormalFibreEquiv
/--
info: 'TopComb.stratumNormalFibreEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stratumNormalFibreEquiv

#check @TopComb.stratumNormalFibreEquiv_mk
/--
info: 'TopComb.stratumNormalFibreEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stratumNormalFibreEquiv_mk

#check @TopComb.smul_stratumNormalFibreEquiv_symm
/--
info: 'TopComb.smul_stratumNormalFibreEquiv_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_stratumNormalFibreEquiv_symm

#check @TopComb.StratumNormalFibre
/--
info: 'TopComb.StratumNormalFibre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StratumNormalFibre

#check @TopComb.exists_equiv_stratumNormalFibre
/--
info: 'TopComb.exists_equiv_stratumNormalFibre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equiv_stratumNormalFibre

#check @TopComb.isConjugatePair_stratumNormalFibre_iff
/--
info: 'TopComb.isConjugatePair_stratumNormalFibre_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConjugatePair_stratumNormalFibre_iff

#check @TopComb.IsSmoothTube.exists_stratumNormalMap
/--
info: 'TopComb.IsSmoothTube.exists_stratumNormalMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.exists_stratumNormalMap

#check @TopComb.isConjugatePair_same_group_iff
/--
info: 'TopComb.isConjugatePair_same_group_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConjugatePair_same_group_iff

#check @TopComb.exists_normalizerQuotientToCoset_eq
/--
info: 'TopComb.exists_normalizerQuotientToCoset_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_normalizerQuotientToCoset_eq

#check @TopComb.smul_normalizerQuotientToCoset
/--
info: 'TopComb.smul_normalizerQuotientToCoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_normalizerQuotientToCoset

#check @TopComb.hasEquivariantCharts_fixedSubMulAction
/--
info: 'TopComb.hasEquivariantCharts_fixedSubMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEquivariantCharts_fixedSubMulAction

#check @TopComb.isOrbitOfType_pointsOfTypeSubMulAction
/--
info: 'TopComb.isOrbitOfType_pointsOfTypeSubMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrbitOfType_pointsOfTypeSubMulAction

#check @TopComb.mem_fixedSubMulAction_pointsOfType_iff
/--
info: 'TopComb.mem_fixedSubMulAction_pointsOfType_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedSubMulAction_pointsOfType_iff

#check @TopComb.isStructureBundle_pointsOfType
/--
info: 'TopComb.isStructureBundle_pointsOfType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStructureBundle_pointsOfType

#check @TopComb.hasEquivariantCharts_pointsOfType
/--
info: 'TopComb.hasEquivariantCharts_pointsOfType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEquivariantCharts_pointsOfType

#check @TopComb.exists_homeomorph_pointsOfType
/--
info: 'TopComb.exists_homeomorph_pointsOfType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_pointsOfType

#check @TopComb.exists_smooth_transition
/--
info: 'TopComb.exists_smooth_transition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smooth_transition

#check @TopComb.subsetTangentSpace
/--
info: 'TopComb.subsetTangentSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsetTangentSpace

#check @TopComb.subsetTangentSpace_congr
/--
info: 'TopComb.subsetTangentSpace_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsetTangentSpace_congr

#check @TopComb.mfderiv_mem_subsetTangentSpace
/--
info: 'TopComb.mfderiv_mem_subsetTangentSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_mem_subsetTangentSpace

#check @TopComb.mfderiv_mem_subsetTangentSpace_iff
/--
info: 'TopComb.mfderiv_mem_subsetTangentSpace_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_mem_subsetTangentSpace_iff

#check @TopComb.subsetTangentSpace_submodule
/--
info: 'TopComb.subsetTangentSpace_submodule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsetTangentSpace_submodule

#check @TopComb.mem_subsetTangentSpace_iff
/--
info: 'TopComb.mem_subsetTangentSpace_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_subsetTangentSpace_iff

#check @TopComb.IsSubmanifoldAt.finrank_subsetTangentSpace
/--
info: 'TopComb.IsSubmanifoldAt.finrank_subsetTangentSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSubmanifoldAt.finrank_subsetTangentSpace
