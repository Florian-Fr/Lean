module

import TopComb.EquivariantHomotopy.StableSplitting.AdjacentSplitting
import TopComb.EquivariantHomotopy.StableSplitting.ClassifyingModels
import TopComb.EquivariantHomotopy.StableSplitting.ConeModel
import TopComb.EquivariantHomotopy.StableSplitting.ExactInjective
import TopComb.EquivariantHomotopy.StableSplitting.FamilyInduction
import TopComb.EquivariantHomotopy.StableSplitting.FamilySplitting
import TopComb.EquivariantHomotopy.StableSplitting.FixedModel
import TopComb.EquivariantHomotopy.StableSplitting.FixedPointExtension
import TopComb.EquivariantHomotopy.StableSplitting.FixedPointInjective
import TopComb.EquivariantHomotopy.StableSplitting.GeometricFixedPoints
import TopComb.EquivariantHomotopy.StableSplitting.GradedChangeOfGroups
import TopComb.EquivariantHomotopy.StableSplitting.HalfSmash
import TopComb.EquivariantHomotopy.StableSplitting.HomotopyExtension
import TopComb.EquivariantHomotopy.StableSplitting.Inflation
import TopComb.EquivariantHomotopy.StableSplitting.NormalizerDeformation
import TopComb.EquivariantHomotopy.StableSplitting.Sources
import TopComb.EquivariantHomotopy.StableSplitting.SphereDeformation
import TopComb.EquivariantHomotopy.StableSplitting.Splitting
import TopComb.EquivariantHomotopy.StableSplitting.SplittingMap
import TopComb.EquivariantHomotopy.StableSplitting.ThreeMaps
import TopComb.EquivariantHomotopy.StableSplitting.WeylSplitting

/-! # Axiom audit of the splitting of equivariant stable homotopy

Prints the definitions and results of `EquivariantHomotopy/StableSplitting/` (the splitting of the
groups `ω_nᴳ(X)` of a finite group over the conjugacy classes of subgroups, after T. tom Dieck,
*Transformation Groups*, Section II.7) and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/StableSplitting.lean`.
-/

#check @TopComb.GTopPair.subInclusion
/--
info: 'TopComb.GTopPair.subInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.subInclusion

#check @TopComb.SphereHalfSmash.family_smul
/--
info: 'TopComb.SphereHalfSmash.family_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.family_smul

#check @TopComb.IsFamilyPair.hasPointedContraction_cone
/--
info: 'TopComb.IsFamilyPair.hasPointedContraction_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyPair.hasPointedContraction_cone

#check @TopComb.IsAdjacentFamily
/--
info: 'TopComb.IsAdjacentFamily' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAdjacentFamily

#check @TopComb.IsAdjacentFamily.mem_of_lt
/--
info: 'TopComb.IsAdjacentFamily.mem_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAdjacentFamily.mem_of_lt

#check @TopComb.IsAdjacentFamily.eq_of_le
/--
info: 'TopComb.IsAdjacentFamily.eq_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAdjacentFamily.eq_of_le

#check @TopComb.bijective_cone_familySplitting
/--
info: 'TopComb.bijective_cone_familySplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_cone_familySplitting

#check @TopComb.IsSubgroupFamily
/--
info: 'TopComb.IsSubgroupFamily' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSubgroupFamily

#check @TopComb.IsSubgroupFamily.conj_mem
/--
info: 'TopComb.IsSubgroupFamily.conj_mem' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSubgroupFamily.conj_mem

#check @TopComb.IsSubgroupFamily.mem_of_fixed
/--
info: 'TopComb.IsSubgroupFamily.mem_of_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSubgroupFamily.mem_of_fixed

#check @TopComb.IsSubgroupFamily.isEmpty_fixedPoints
/--
info: 'TopComb.IsSubgroupFamily.isEmpty_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSubgroupFamily.isEmpty_fixedPoints

#check @TopComb.IsFamilyClassifying.exists_inverse
/--
info: 'TopComb.IsFamilyClassifying.exists_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyClassifying.exists_inverse

#check @TopComb.continuousSMul_weyl_fixedPoints
/--
info: 'TopComb.continuousSMul_weyl_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_weyl_fixedPoints

#check @TopComb.isFamilyClassifying_prod_fixedPoints
/--
info: 'TopComb.isFamilyClassifying_prod_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyClassifying_prod_fixedPoints

#check @TopComb.isFamilyClassifying_fixedPoints
/--
info: 'TopComb.isFamilyClassifying_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyClassifying_fixedPoints

#check @TopComb.ConeCylinder.continuous_glue
/--
info: 'TopComb.ConeCylinder.continuous_glue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCylinder.continuous_glue

#check @TopComb.ConeCylinder.isClosed_ends
/--
info: 'TopComb.ConeCylinder.isClosed_ends' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeCylinder.isClosed_ends

#check @TopComb.MappingCone.isClosedEmbedding_incl
/--
info: 'TopComb.MappingCone.isClosedEmbedding_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCone.isClosedEmbedding_incl

#check @TopComb.MappingCone.fixed_cases
/--
info: 'TopComb.MappingCone.fixed_cases' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCone.fixed_cases

#check @TopComb.MappingCone.eq_base_of_fixed
/--
info: 'TopComb.MappingCone.eq_base_of_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCone.eq_base_of_fixed

#check @TopComb.MappingCone.continuousConstSMul
/--
info: 'TopComb.MappingCone.continuousConstSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCone.continuousConstSMul

#check @TopComb.MappingCone.hasPointedContraction
/--
info: 'TopComb.MappingCone.hasPointedContraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCone.hasPointedContraction

#check @TopComb.FixedModel.mappingCone
/--
info: 'TopComb.FixedModel.mappingCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.mappingCone

#check @TopComb.FixedModel.mappingCone_apply
/--
info: 'TopComb.FixedModel.mappingCone_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.mappingCone_apply

#check @TopComb.MappingCone.coneLevel
/--
info: 'TopComb.MappingCone.coneLevel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCone.coneLevel

#check @TopComb.MappingCone.coneLevel_apply
/--
info: 'TopComb.MappingCone.coneLevel_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCone.coneLevel_apply

#check @TopComb.MappingCone.continuous_coneLevel
/--
info: 'TopComb.MappingCone.continuous_coneLevel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCone.continuous_coneLevel

#check @TopComb.MappingCone.coneLevel_zero
/--
info: 'TopComb.MappingCone.coneLevel_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCone.coneLevel_zero

#check @TopComb.MappingCone.coneLevel_one
/--
info: 'TopComb.MappingCone.coneLevel_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCone.coneLevel_one

#check @TopComb.smashCollapse_coneLevel
/--
info: 'TopComb.smashCollapse_coneLevel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashCollapse_coneLevel

#check @TopComb.doublingPath
/--
info: 'TopComb.doublingPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.doublingPath

#check @TopComb.doublingPath_zero_left
/--
info: 'TopComb.doublingPath_zero_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.doublingPath_zero_left

#check @TopComb.doublingPath_one_left
/--
info: 'TopComb.doublingPath_one_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.doublingPath_one_left

#check @TopComb.doublingPath_zero_right
/--
info: 'TopComb.doublingPath_zero_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.doublingPath_zero_right

#check @TopComb.doublingPath_one_right
/--
info: 'TopComb.doublingPath_one_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.doublingPath_one_right

#check @TopComb.exists_smashCollapse_homotopic
/--
info: 'TopComb.exists_smashCollapse_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smashCollapse_homotopic

#check @TopComb.StableClasses.mapHom_injective_of_surjective
/--
info: 'TopComb.StableClasses.mapHom_injective_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.mapHom_injective_of_surjective

#check @TopComb.IsConjugacyRepresentatives
/--
info: 'TopComb.IsConjugacyRepresentatives' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConjugacyRepresentatives

#check @TopComb.SourceSystem
/--
info: 'TopComb.SourceSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SourceSystem

#check @TopComb.SourceSystem.zeroSphere
/--
info: 'TopComb.SourceSystem.zeroSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SourceSystem.zeroSphere

#check @TopComb.SourceSystem.sphere
/--
info: 'TopComb.SourceSystem.sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SourceSystem.sphere

#check @TopComb.weylProdMap_homotopic
/--
info: 'TopComb.weylProdMap_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylProdMap_homotopic

#check @TopComb.SplittingSummand
/--
info: 'TopComb.SplittingSummand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplittingSummand

#check @TopComb.splittingSum
/--
info: 'TopComb.splittingSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splittingSum

#check @TopComb.splittingSum_apply
/--
info: 'TopComb.splittingSum_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splittingSum_apply

#check @TopComb.summandMap
/--
info: 'TopComb.summandMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.summandMap

#check @TopComb.map_splittingSum
/--
info: 'TopComb.map_splittingSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_splittingSum

#check @TopComb.summand_eq_zero
/--
info: 'TopComb.summand_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.summand_eq_zero

#check @TopComb.bijective_splittingSum_of_equiv
/--
info: 'TopComb.bijective_splittingSum_of_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_splittingSum_of_equiv

#check @TopComb.bijective_splittingSum_step
/--
info: 'TopComb.bijective_splittingSum_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_splittingSum_step

#check @TopComb.bijective_splittingSum
/--
info: 'TopComb.bijective_splittingSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_splittingSum

#check @TopComb.fixedBase_fix
/--
info: 'TopComb.fixedBase_fix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedBase_fix

#check @TopComb.isClosedEmbedding_fixedPoints
/--
info: 'TopComb.isClosedEmbedding_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedEmbedding_fixedPoints

#check @TopComb.fixedPointsModel
/--
info: 'TopComb.fixedPointsModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPointsModel

#check @TopComb.IsFamilyNumerable.eq_one_of_smul_eq
/--
info: 'TopComb.IsFamilyNumerable.eq_one_of_smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyNumerable.eq_one_of_smul_eq

#check @TopComb.SphereHalfSmash.isClosed_base
/--
info: 'TopComb.SphereHalfSmash.isClosed_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.isClosed_base

#check @TopComb.SphereHalfSmash.continuousSMul
/--
info: 'TopComb.SphereHalfSmash.continuousSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.continuousSMul

#check @TopComb.SphereHalfSmash.free
/--
info: 'TopComb.SphereHalfSmash.free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.free

#check @TopComb.continuousConstSMul_weyl
/--
info: 'TopComb.continuousConstSMul_weyl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousConstSMul_weyl

#check @TopComb.familyWeylMap
/--
info: 'TopComb.familyWeylMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyWeylMap

#check @TopComb.familySplitting
/--
info: 'TopComb.familySplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familySplitting

#check @TopComb.weylFixedMap
/--
info: 'TopComb.weylFixedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylFixedMap

#check @TopComb.weylProdMap
/--
info: 'TopComb.weylProdMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylProdMap

#check @TopComb.map_familySplitting
/--
info: 'TopComb.map_familySplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_familySplitting

#check @TopComb.SphereHalfSmash.bijective_map
/--
info: 'TopComb.SphereHalfSmash.bijective_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.bijective_map

#check @TopComb.FixedModel
/--
info: 'TopComb.FixedModel' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel

#check @TopComb.FixedModel.injective
/--
info: 'TopComb.FixedModel.injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.injective

#check @TopComb.FixedModel.smul_toMap
/--
info: 'TopComb.FixedModel.smul_toMap' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.smul_toMap

#check @TopComb.FixedModel.eq_base_iff
/--
info: 'TopComb.FixedModel.eq_base_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.eq_base_iff

#check @TopComb.FixedModel.isClosed_base'
/--
info: 'TopComb.FixedModel.isClosed_base'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.isClosed_base'

#check @TopComb.FixedModel.exists_family
/--
info: 'TopComb.FixedModel.exists_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.exists_family

#check @TopComb.FixedModel.exists_map
/--
info: 'TopComb.FixedModel.exists_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.exists_map

#check @TopComb.FixedModel.fixedMap
/--
info: 'TopComb.FixedModel.fixedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.fixedMap

#check @TopComb.FixedModel.toMap_fixedMap
/--
info: 'TopComb.FixedModel.toMap_fixedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.toMap_fixedMap

#check @TopComb.FixedModel.homotopic_of
/--
info: 'TopComb.FixedModel.homotopic_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.homotopic_of

#check @TopComb.FixedModel.infl
/--
info: 'TopComb.FixedModel.infl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.infl

#check @TopComb.FixedModel.smash
/--
info: 'TopComb.FixedModel.smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.smash

#check @TopComb.IsFixedRep
/--
info: 'TopComb.IsFixedRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedRep

#check @TopComb.IsFixedRep.model
/--
info: 'TopComb.IsFixedRep.model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedRep.model

#check @TopComb.exists_fixedRep
/--
info: 'TopComb.exists_fixedRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fixedRep

#check @TopComb.IsFixedRep.exists_equiv
/--
info: 'TopComb.IsFixedRep.exists_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedRep.exists_equiv

#check @TopComb.Smash.eq_base_of_fixed
/--
info: 'TopComb.Smash.eq_base_of_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smash.eq_base_of_fixed

#check @TopComb.map_conj_eq_of_le
/--
info: 'TopComb.map_conj_eq_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_conj_eq_of_le

#check @TopComb.mem_normalizer_of_le_map_conj
/--
info: 'TopComb.mem_normalizer_of_le_map_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalizer_of_le_map_conj

#check @TopComb.homotopic_of_fixedPoints
/--
info: 'TopComb.homotopic_of_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_of_fixedPoints

#check @TopComb.HasPointedContraction
/--
info: 'TopComb.HasPointedContraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasPointedContraction

#check @TopComb.HasPointedContraction.smash
/--
info: 'TopComb.HasPointedContraction.smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasPointedContraction.smash

#check @TopComb.HasPointedContraction.contractibleSpace
/--
info: 'TopComb.HasPointedContraction.contractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasPointedContraction.contractibleSpace

#check @TopComb.FixedModel.transHomeomorph
/--
info: 'TopComb.FixedModel.transHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.transHomeomorph

#check @TopComb.continuousConstSMul_complexRep
/--
info: 'TopComb.continuousConstSMul_complexRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousConstSMul_complexRep

#check @TopComb.IsFixedMap.of_eq
/--
info: 'TopComb.IsFixedMap.of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedMap.of_eq

#check @TopComb.resMap_stabMap
/--
info: 'TopComb.resMap_stabMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.resMap_stabMap

#check @TopComb.IsStablyComplex
/--
info: 'TopComb.IsStablyComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStablyComplex

#check @TopComb.ofResHomeomorph
/--
info: 'TopComb.ofResHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofResHomeomorph

#check @TopComb.stableClass_eq_of_isFixedMap
/--
info: 'TopComb.stableClass_eq_of_isFixedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableClass_eq_of_isFixedMap

#check @TopComb.StableClasses.fixedPoints_res_injective
/--
info: 'TopComb.StableClasses.fixedPoints_res_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.fixedPoints_res_injective

#check @TopComb.IsFixedRep.susp
/--
info: 'TopComb.IsFixedRep.susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedRep.susp

#check @TopComb.IsFixedRep.susp_mk
/--
info: 'TopComb.IsFixedRep.susp_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedRep.susp_mk

#check @TopComb.IsFixedRep.susp_translate
/--
info: 'TopComb.IsFixedRep.susp_translate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedRep.susp_translate

#check @TopComb.IsFixedMap
/--
info: 'TopComb.IsFixedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedMap

#check @TopComb.IsFixedMap.stab
/--
info: 'TopComb.IsFixedMap.stab' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedMap.stab

#check @TopComb.IsFixedMap.exists
/--
info: 'TopComb.IsFixedMap.exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedMap.exists

#check @TopComb.IsFixedRep.sum
/--
info: 'TopComb.IsFixedRep.sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedRep.sum

#check @TopComb.IsFixedMap.stableClass_eq
/--
info: 'TopComb.IsFixedMap.stableClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedMap.stableClass_eq

#check @TopComb.StableClasses.exists_fixedPoints
/--
info: 'TopComb.StableClasses.exists_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.exists_fixedPoints

#check @TopComb.StableClasses.fixedPoints
/--
info: 'TopComb.StableClasses.fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.fixedPoints

#check @TopComb.StableClasses.fixedPoints_stableClass
/--
info: 'TopComb.StableClasses.fixedPoints_stableClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.fixedPoints_stableClass

#check @TopComb.StableClasses.fixedPoints_map
/--
info: 'TopComb.StableClasses.fixedPoints_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.fixedPoints_map

#check @TopComb.IsFixedRep.infl
/--
info: 'TopComb.IsFixedRep.infl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedRep.infl

#check @TopComb.StableClasses.susp_infl
/--
info: 'TopComb.StableClasses.susp_infl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.susp_infl

#check @TopComb.StableClasses.fixedPoints_infl
/--
info: 'TopComb.StableClasses.fixedPoints_infl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.fixedPoints_infl

#check @TopComb.trivialSmash
/--
info: 'TopComb.trivialSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialSmash

#check @TopComb.trivialRep_onePoint_smul
/--
info: 'TopComb.trivialRep_onePoint_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialRep_onePoint_smul

#check @TopComb.trivialToRes
/--
info: 'TopComb.trivialToRes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialToRes

#check @TopComb.trivialOfRes
/--
info: 'TopComb.trivialOfRes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialOfRes

#check @TopComb.trivialOfRes_trivialToRes
/--
info: 'TopComb.trivialOfRes_trivialToRes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialOfRes_trivialToRes

#check @TopComb.trivialToRes_trivialOfRes
/--
info: 'TopComb.trivialToRes_trivialOfRes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialToRes_trivialOfRes

#check @TopComb.trivialSphereRes
/--
info: 'TopComb.trivialSphereRes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialSphereRes

#check @TopComb.trivialSphereOfRes
/--
info: 'TopComb.trivialSphereOfRes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialSphereOfRes

#check @TopComb.trivialSphereOfRes_trivialSphereRes
/--
info: 'TopComb.trivialSphereOfRes_trivialSphereRes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialSphereOfRes_trivialSphereRes

#check @TopComb.trivialSphereRes_trivialSphereOfRes
/--
info: 'TopComb.trivialSphereRes_trivialSphereOfRes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialSphereRes_trivialSphereOfRes

#check @TopComb.gradedWirthmullerEquiv
/--
info: 'TopComb.gradedWirthmullerEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedWirthmullerEquiv

#check @TopComb.trivialToInfl
/--
info: 'TopComb.trivialToInfl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialToInfl

#check @TopComb.trivialOfInfl
/--
info: 'TopComb.trivialOfInfl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialOfInfl

#check @TopComb.gradedInflHom
/--
info: 'TopComb.gradedInflHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedInflHom

#check @TopComb.HalfSmash
/--
info: 'TopComb.HalfSmash' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmash

#check @TopComb.HalfSmash.fix
/--
info: 'TopComb.HalfSmash.fix' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmash.fix

#check @TopComb.SphereHalfSmash
/--
info: 'TopComb.SphereHalfSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash

#check @TopComb.SphereHalfSmash.fix
/--
info: 'TopComb.SphereHalfSmash.fix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.fix

#check @TopComb.SphereHalfSmash.mk
/--
info: 'TopComb.SphereHalfSmash.mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.mk

#check @TopComb.SphereHalfSmash.induction
/--
info: 'TopComb.SphereHalfSmash.induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.induction

#check @TopComb.SphereHalfSmash.smul_mk
/--
info: 'TopComb.SphereHalfSmash.smul_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.smul_mk

#check @TopComb.SphereHalfSmash.mk_pt
/--
info: 'TopComb.SphereHalfSmash.mk_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.mk_pt

#check @TopComb.SphereHalfSmash.eq_base_of_isEmpty
/--
info: 'TopComb.SphereHalfSmash.eq_base_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.eq_base_of_isEmpty

#check @TopComb.SphereHalfSmash.mk_eq_mk
/--
info: 'TopComb.SphereHalfSmash.mk_eq_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.mk_eq_mk

#check @TopComb.SphereHalfSmash.eq_base_of_fixed
/--
info: 'TopComb.SphereHalfSmash.eq_base_of_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.eq_base_of_fixed

#check @TopComb.SphereHalfSmash.t2Space
/--
info: 'TopComb.SphereHalfSmash.t2Space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.t2Space

#check @TopComb.SphereHalfSmash.continuousConstSMul
/--
info: 'TopComb.SphereHalfSmash.continuousConstSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.continuousConstSMul

#check @TopComb.SphereHalfSmash.funMap
/--
info: 'TopComb.SphereHalfSmash.funMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.funMap

#check @TopComb.SphereHalfSmash.funMap_mk
/--
info: 'TopComb.SphereHalfSmash.funMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.funMap_mk

#check @TopComb.SphereHalfSmash.funMap_base
/--
info: 'TopComb.SphereHalfSmash.funMap_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.funMap_base

#check @TopComb.HalfSmash.map
/--
info: 'TopComb.HalfSmash.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmash.map

#check @TopComb.SphereHalfSmash.map
/--
info: 'TopComb.SphereHalfSmash.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.map

#check @TopComb.SphereHalfSmash.map_mk
/--
info: 'TopComb.SphereHalfSmash.map_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.map_mk

#check @TopComb.SphereHalfSmash.map_id
/--
info: 'TopComb.SphereHalfSmash.map_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.map_id

#check @TopComb.SphereHalfSmash.map_comp
/--
info: 'TopComb.SphereHalfSmash.map_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.map_comp

#check @TopComb.SphereHalfSmash.family
/--
info: 'TopComb.SphereHalfSmash.family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.family

#check @TopComb.SphereHalfSmash.family_mk
/--
info: 'TopComb.SphereHalfSmash.family_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.family_mk

#check @TopComb.SphereHalfSmash.family_base
/--
info: 'TopComb.SphereHalfSmash.family_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.family_base

#check @TopComb.SphereHalfSmash.map_homotopic
/--
info: 'TopComb.SphereHalfSmash.map_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.map_homotopic

#check @TopComb.Smash.resHomeomorph
/--
info: 'TopComb.Smash.resHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smash.resHomeomorph

#check @TopComb.Smash.resHomeomorph_mk
/--
info: 'TopComb.Smash.resHomeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smash.resHomeomorph_mk

#check @TopComb.Smash.resHomeomorph_smul
/--
info: 'TopComb.Smash.resHomeomorph_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smash.resHomeomorph_smul

#check @TopComb.FixedModel.smashRes
/--
info: 'TopComb.FixedModel.smashRes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.smashRes

#check @TopComb.FixedModel.smashRes_mk
/--
info: 'TopComb.FixedModel.smashRes_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.smashRes_mk

#check @TopComb.FixedModel.sphere
/--
info: 'TopComb.FixedModel.sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.sphere

#check @TopComb.FixedModel.addBasepoint
/--
info: 'TopComb.FixedModel.addBasepoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.addBasepoint

#check @TopComb.FixedModel.sphereHalfSmash
/--
info: 'TopComb.FixedModel.sphereHalfSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.sphereHalfSmash

#check @TopComb.FixedModel.sphereHalfSmash_mk
/--
info: 'TopComb.FixedModel.sphereHalfSmash_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.sphereHalfSmash_mk

#check @TopComb.SphereHalfSmash.weylMap
/--
info: 'TopComb.SphereHalfSmash.weylMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.weylMap

#check @TopComb.SphereHalfSmash.weylMap_mk
/--
info: 'TopComb.SphereHalfSmash.weylMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.weylMap_mk

#check @TopComb.SphereHalfSmash.weylMap_ext
/--
info: 'TopComb.SphereHalfSmash.weylMap_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.weylMap_ext

#check @TopComb.hasDiskLifting_of_contractible
/--
info: 'TopComb.hasDiskLifting_of_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasDiskLifting_of_contractible

#check @TopComb.isClosed_isotropyIn_of_finite
/--
info: 'TopComb.isClosed_isotropyIn_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_isotropyIn_of_finite

#check @TopComb.homotopic_of_isotropyIn
/--
info: 'TopComb.homotopic_of_isotropyIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_of_isotropyIn

#check @TopComb.Inflated
/--
info: 'TopComb.Inflated' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Inflated

#check @TopComb.Inflated.of
/--
info: 'TopComb.Inflated.of' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Inflated.of

#check @TopComb.Inflated.smul_of
/--
info: 'TopComb.Inflated.smul_of' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Inflated.smul_of

#check @TopComb.Inflated.fix
/--
info: 'TopComb.Inflated.fix' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Inflated.fix

#check @TopComb.smashFun
/--
info: 'TopComb.smashFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashFun

#check @TopComb.smashFun_mk
/--
info: 'TopComb.smashFun_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashFun_mk

#check @TopComb.smashFun_base
/--
info: 'TopComb.smashFun_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashFun_base

#check @TopComb.PointedEquivariantMap.infl
/--
info: 'TopComb.PointedEquivariantMap.infl' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedEquivariantMap.infl

#check @TopComb.PointedEquivariantMap.infl_apply
/--
info: 'TopComb.PointedEquivariantMap.infl_apply' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedEquivariantMap.infl_apply

#check @TopComb.PointedEquivariantHomotopic.infl
/--
info: 'TopComb.PointedEquivariantHomotopic.infl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedEquivariantHomotopic.infl

#check @TopComb.toInfl
/--
info: 'TopComb.toInfl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toInfl

#check @TopComb.ofInfl
/--
info: 'TopComb.ofInfl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofInfl

#check @TopComb.toInfl_mk
/--
info: 'TopComb.toInfl_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toInfl_mk

#check @TopComb.toInfl_ofInfl
/--
info: 'TopComb.toInfl_ofInfl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toInfl_ofInfl

#check @TopComb.ofInfl_toInfl
/--
info: 'TopComb.ofInfl_toInfl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofInfl_toInfl

#check @TopComb.inflMap
/--
info: 'TopComb.inflMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inflMap

#check @TopComb.inflMap_toInfl
/--
info: 'TopComb.inflMap_toInfl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inflMap_toInfl

#check @TopComb.inflMap_mk
/--
info: 'TopComb.inflMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inflMap_mk

#check @TopComb.inflRep
/--
info: 'TopComb.inflRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inflRep

#check @TopComb.inflRep_mk
/--
info: 'TopComb.inflRep_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inflRep_mk

#check @TopComb.inflIso
/--
info: 'TopComb.inflIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inflIso

#check @TopComb.toInfl_translate
/--
info: 'TopComb.toInfl_translate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toInfl_translate

#check @TopComb.inflRep_stab
/--
info: 'TopComb.inflRep_stab' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inflRep_stab

#check @TopComb.StableClasses.infl
/--
info: 'TopComb.StableClasses.infl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.infl

#check @TopComb.StableClasses.infl_stableClass
/--
info: 'TopComb.StableClasses.infl_stableClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.infl_stableClass

#check @TopComb.Pinch.infl
/--
info: 'TopComb.Pinch.infl' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pinch.infl

#check @TopComb.StableClasses.infl_add
/--
info: 'TopComb.StableClasses.infl_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.infl_add

#check @TopComb.StableClasses.inflHom
/--
info: 'TopComb.StableClasses.inflHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.inflHom

#check @TopComb.StableClasses.infl_map
/--
info: 'TopComb.StableClasses.infl_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.infl_map

#check @TopComb.smashFamily
/--
info: 'TopComb.smashFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashFamily

#check @TopComb.smashFamily_mk
/--
info: 'TopComb.smashFamily_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashFamily_mk

#check @TopComb.smashFamily_base
/--
info: 'TopComb.smashFamily_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashFamily_base

#check @TopComb.exists_sphereDeformation_orbitRep
/--
info: 'TopComb.exists_sphereDeformation_orbitRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sphereDeformation_orbitRep

#check @TopComb.exists_homotopy_off_normalizer
/--
info: 'TopComb.exists_homotopy_off_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopy_off_normalizer

#check @TopComb.SourceModel
/--
info: 'TopComb.SourceModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SourceModel

#check @TopComb.ZeroSphere
/--
info: 'TopComb.ZeroSphere' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroSphere

#check @TopComb.ZeroSphere.fix
/--
info: 'TopComb.ZeroSphere.fix' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroSphere.fix

#check @TopComb.ZeroSphere.smul_eq
/--
info: 'TopComb.ZeroSphere.smul_eq' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroSphere.smul_eq

#check @TopComb.SourceModel.zeroSphere
/--
info: 'TopComb.SourceModel.zeroSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SourceModel.zeroSphere

#check @TopComb.SourceModel.sphere
/--
info: 'TopComb.SourceModel.sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SourceModel.sphere

#check @TopComb.IsRealStablyComplex
/--
info: 'TopComb.IsRealStablyComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRealStablyComplex

#check @TopComb.IsRealStablyComplex.isStablyComplex
/--
info: 'TopComb.IsRealStablyComplex.isStablyComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRealStablyComplex.isStablyComplex

#check @TopComb.IsRealStablyComplex.sphere
/--
info: 'TopComb.IsRealStablyComplex.sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRealStablyComplex.sphere

#check @TopComb.smashZeroSphereEquiv
/--
info: 'TopComb.smashZeroSphereEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashZeroSphereEquiv

#check @TopComb.smashZeroSphere
/--
info: 'TopComb.smashZeroSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashZeroSphere

#check @TopComb.smashZeroSphere_apply
/--
info: 'TopComb.smashZeroSphere_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashZeroSphere_apply

#check @TopComb.isRealStablyComplex_zeroSphere
/--
info: 'TopComb.isRealStablyComplex_zeroSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isRealStablyComplex_zeroSphere

#check @TopComb.shiftScale
/--
info: 'TopComb.shiftScale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shiftScale

#check @TopComb.sphereShift
/--
info: 'TopComb.sphereShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereShift

#check @TopComb.shiftScale_nonneg
/--
info: 'TopComb.shiftScale_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shiftScale_nonneg

#check @TopComb.shiftScale_eq_zero
/--
info: 'TopComb.shiftScale_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shiftScale_eq_zero

#check @TopComb.sphereShift_coe_eq
/--
info: 'TopComb.sphereShift_coe_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereShift_coe_eq

#check @TopComb.continuous_sphereShift
/--
info: 'TopComb.continuous_sphereShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_sphereShift

#check @TopComb.exists_sphereDeformation
/--
info: 'TopComb.exists_sphereDeformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sphereDeformation

#check @TopComb.isFamilyClassifying_univ_punit
/--
info: 'TopComb.isFamilyClassifying_univ_punit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyClassifying_univ_punit

#check @TopComb.isSubgroupFamily_univ
/--
info: 'TopComb.isSubgroupFamily_univ' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSubgroupFamily_univ

#check @TopComb.IsConjugacyRepresentatives.finite
/--
info: 'TopComb.IsConjugacyRepresentatives.finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConjugacyRepresentatives.finite

#check @TopComb.IsConjugacyRepresentatives.exists_representatives
/--
info: 'TopComb.IsConjugacyRepresentatives.exists_representatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConjugacyRepresentatives.exists_representatives

#check @TopComb.sphereWeylSplitting
/--
info: 'TopComb.sphereWeylSplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereWeylSplitting

#check @TopComb.prodPointMap
/--
info: 'TopComb.prodPointMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodPointMap

#check @TopComb.prodPointInv
/--
info: 'TopComb.prodPointInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodPointInv

#check @TopComb.bijective_map_proj_punit
/--
info: 'TopComb.bijective_map_proj_punit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_map_proj_punit

#check @TopComb.sphereWeylSplitting_map
/--
info: 'TopComb.sphereWeylSplitting_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereWeylSplitting_map

#check @TopComb.sphereWeylSplittingSum
/--
info: 'TopComb.sphereWeylSplittingSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereWeylSplittingSum

#check @TopComb.summandPoint
/--
info: 'TopComb.summandPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.summandPoint

#check @TopComb.bijective_summandPoint
/--
info: 'TopComb.bijective_summandPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_summandPoint

#check @TopComb.sphereWeylSplittingSum_summandPoint
/--
info: 'TopComb.sphereWeylSplittingSum_summandPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereWeylSplittingSum_summandPoint

#check @TopComb.bijective_sphereWeylSplittingSum
/--
info: 'TopComb.bijective_sphereWeylSplittingSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_sphereWeylSplittingSum

#check @TopComb.sourceWeylSplitting
/--
info: 'TopComb.sourceWeylSplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sourceWeylSplitting

#check @TopComb.bijective_map_insertZeroSphere
/--
info: 'TopComb.bijective_map_insertZeroSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_map_insertZeroSphere

#check @TopComb.summandZero
/--
info: 'TopComb.summandZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.summandZero

#check @TopComb.bijective_summandZero
/--
info: 'TopComb.bijective_summandZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_summandZero

#check @TopComb.sphereWeylSplitting_zero
/--
info: 'TopComb.sphereWeylSplitting_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereWeylSplitting_zero

#check @TopComb.bijective_sum_sourceWeylSplitting
/--
info: 'TopComb.bijective_sum_sourceWeylSplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_sum_sourceWeylSplitting

#check @TopComb.bijective_sum_weylSplitting
/--
info: 'TopComb.bijective_sum_weylSplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_sum_weylSplitting

#check @TopComb.weylSplittingSum
/--
info: 'TopComb.weylSplittingSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylSplittingSum

#check @TopComb.bijective_weylSplittingSum
/--
info: 'TopComb.bijective_weylSplittingSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_weylSplittingSum

#check @TopComb.weylProj
/--
info: 'TopComb.weylProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylProj

#check @TopComb.weylProj_surjective
/--
info: 'TopComb.weylProj_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylProj_surjective

#check @TopComb.weylProj_eq_one_iff
/--
info: 'TopComb.weylProj_eq_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylProj_eq_one_iff

#check @TopComb.inducedModel
/--
info: 'TopComb.inducedModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedModel

#check @TopComb.StableClasses.splitting
/--
info: 'TopComb.StableClasses.splitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.splitting

#check @TopComb.StableClasses.splitting_apply
/--
info: 'TopComb.StableClasses.splitting_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.splitting_apply

#check @TopComb.StableClasses.map_splitting
/--
info: 'TopComb.StableClasses.map_splitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.map_splitting

#check @TopComb.StableClasses.splitting_map
/--
info: 'TopComb.StableClasses.splitting_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.splitting_map

#check @TopComb.StableClasses.fixedPoints_splitting
/--
info: 'TopComb.StableClasses.fixedPoints_splitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.fixedPoints_splitting

#check @TopComb.halfSmashUnit
/--
info: 'TopComb.halfSmashUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfSmashUnit

#check @TopComb.halfSmashUnit_mk
/--
info: 'TopComb.halfSmashUnit_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfSmashUnit_mk

#check @TopComb.inducedHalfSmash
/--
info: 'TopComb.inducedHalfSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedHalfSmash

#check @TopComb.inducedHalfSmash_mk'
/--
info: 'TopComb.inducedHalfSmash_mk'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedHalfSmash_mk'

#check @TopComb.inducedHalfSmash_mk
/--
info: 'TopComb.inducedHalfSmash_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedHalfSmash_mk

#check @TopComb.halfSmashInducedAux_wd
/--
info: 'TopComb.halfSmashInducedAux_wd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfSmashInducedAux_wd

#check @TopComb.halfSmashInducedAux
/--
info: 'TopComb.halfSmashInducedAux' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfSmashInducedAux

#check @TopComb.halfSmashInducedAux_mk
/--
info: 'TopComb.halfSmashInducedAux_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfSmashInducedAux_mk

#check @TopComb.halfSmashInduced
/--
info: 'TopComb.halfSmashInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfSmashInduced

#check @TopComb.halfSmashInduced_mk
/--
info: 'TopComb.halfSmashInduced_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfSmashInduced_mk

#check @TopComb.halfSmashInduced_comp_inducedHalfSmash
/--
info: 'TopComb.halfSmashInduced_comp_inducedHalfSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfSmashInduced_comp_inducedHalfSmash

#check @TopComb.inducedHalfSmash_comp_halfSmashInduced
/--
info: 'TopComb.inducedHalfSmash_comp_halfSmashInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedHalfSmash_comp_halfSmashInduced

#check @TopComb.StableClasses.map_wirthmuller_infl
/--
info: 'TopComb.StableClasses.map_wirthmuller_infl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.map_wirthmuller_infl

#check @TopComb.zeroSphereInfl
/--
info: 'TopComb.zeroSphereInfl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroSphereInfl

#check @TopComb.halfSmashInclusion
/--
info: 'TopComb.halfSmashInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfSmashInclusion

#check @TopComb.halfSmashInclusion_mk
/--
info: 'TopComb.halfSmashInclusion_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfSmashInclusion_mk

#check @TopComb.weylInclusion
/--
info: 'TopComb.weylInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylInclusion

#check @TopComb.halfSmashEquiv
/--
info: 'TopComb.halfSmashEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfSmashEquiv

#check @TopComb.weylTransfer
/--
info: 'TopComb.weylTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylTransfer

#check @TopComb.weylProjection
/--
info: 'TopComb.weylProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylProjection

#check @TopComb.proj_inducedHalfSmash
/--
info: 'TopComb.proj_inducedHalfSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_inducedHalfSmash

#check @TopComb.weylSplitting_eq_comp
/--
info: 'TopComb.weylSplitting_eq_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylSplitting_eq_comp

#check @TopComb.HalfSmash.proj
/--
info: 'TopComb.HalfSmash.proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmash.proj

#check @TopComb.HalfSmash.proj_mk
/--
info: 'TopComb.HalfSmash.proj_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmash.proj_mk

#check @TopComb.HalfSmash.ofPoint
/--
info: 'TopComb.HalfSmash.ofPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmash.ofPoint

#check @TopComb.HalfSmash.ofPoint_proj
/--
info: 'TopComb.HalfSmash.ofPoint_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmash.ofPoint_proj

#check @TopComb.HalfSmash.proj_ofPoint
/--
info: 'TopComb.HalfSmash.proj_ofPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmash.proj_ofPoint

#check @TopComb.insertZeroSphere
/--
info: 'TopComb.insertZeroSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.insertZeroSphere

#check @TopComb.deleteZeroSphere
/--
info: 'TopComb.deleteZeroSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.deleteZeroSphere

#check @TopComb.insertZeroSphere_deleteZeroSphere
/--
info: 'TopComb.insertZeroSphere_deleteZeroSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.insertZeroSphere_deleteZeroSphere

#check @TopComb.deleteZeroSphere_insertZeroSphere
/--
info: 'TopComb.deleteZeroSphere_insertZeroSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.deleteZeroSphere_insertZeroSphere

#check @TopComb.HalfSmash.continuousConstSMul
/--
info: 'TopComb.HalfSmash.continuousConstSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmash.continuousConstSMul

#check @TopComb.sphereInflated
/--
info: 'TopComb.sphereInflated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereInflated

#check @TopComb.sphereInflated_mk
/--
info: 'TopComb.sphereInflated_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereInflated_mk

#check @TopComb.freeWeylMap
/--
info: 'TopComb.freeWeylMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeWeylMap

#check @TopComb.freeWeylMap_mk
/--
info: 'TopComb.freeWeylMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeWeylMap_mk

#check @TopComb.weylSplitting
/--
info: 'TopComb.weylSplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylSplitting

#check @TopComb.freeWeylFunctor
/--
info: 'TopComb.freeWeylFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeWeylFunctor

#check @TopComb.map_weylSplitting
/--
info: 'TopComb.map_weylSplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_weylSplitting
