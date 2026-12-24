module

import TopComb.TransformationGroups.BundleExercises.ChangeOfGroups
import TopComb.TransformationGroups.BundleExercises.StructureExtension
import TopComb.TransformationGroups.BundleExercises.InducedClassifyingMaps
import TopComb.TransformationGroups.BundleExercises.ActingSubgroups
import TopComb.TransformationGroups.BundleExercises.FixedPointComponents
import TopComb.TransformationGroups.BundleExercises.BorelBundles
import TopComb.TransformationGroups.BundleExercises.BorelComparisonInverse
import TopComb.TransformationGroups.BundleExercises.PrincipalClassifyingMaps
import TopComb.TransformationGroups.BundleExercises.NormalSubgroupBundles
import TopComb.TransformationGroups.BundleExercises.ClassifyingHomomorphisms
import TopComb.TransformationGroups.BundleExercises.OrbitClassifyingMaps
import TopComb.Algebra.CategoryModuleProducts.Additivity
import TopComb.Algebra.CategoryModuleProducts.TensorGenerators
import TopComb.Algebra.CategoryModuleProducts.KPairing
import TopComb.Algebra.CategoryModuleProducts.KPairingSplitting

/-! Maps of classifying spaces, change of groups for bundles with a group of automorphisms, and
tensor products of modules over categories with the pairings of their K-groups. Each
`#print axioms` is guarded to list only axioms among Lean's three standard ones. -/

#check @TopComb.MilnorJoin.mapLabels
/--
info: 'TopComb.MilnorJoin.mapLabels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.mapLabels

#check @TopComb.IsFamilyNumerable.exists_semilinearMap
/--
info: 'TopComb.IsFamilyNumerable.exists_semilinearMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyNumerable.exists_semilinearMap

#check @TopComb.TwistedBundle.continuous_trivialTwist
/--
info: 'TopComb.TwistedBundle.continuous_trivialTwist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.continuous_trivialTwist

#check @TopComb.TwistedBundle.extendStructure
/--
info: 'TopComb.TwistedBundle.extendStructure' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.extendStructure

#check @TopComb.TwistedBundle.extendActing
/--
info: 'TopComb.TwistedBundle.extendActing' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.extendActing

#check @TopComb.TwistedBundle.continuous_extendStructure
/--
info: 'TopComb.TwistedBundle.continuous_extendStructure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.continuous_extendStructure

#check @TopComb.TwistedBundle.continuous_extendActing
/--
info: 'TopComb.TwistedBundle.continuous_extendActing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.continuous_extendActing

#check @TopComb.TwistedCocycle.mapHom
/--
info: 'TopComb.TwistedCocycle.mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.mapHom

#check @TopComb.TwistedCocycle.graph_mapHom
/--
info: 'TopComb.TwistedCocycle.graph_mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.graph_mapHom

#check @TopComb.TwistedCocycle.mk_mem_of_mem_map
/--
info: 'TopComb.TwistedCocycle.mk_mem_of_mem_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.mk_mem_of_mem_map

#check @TopComb.TwistedCocycle.ofSubgroup
/--
info: 'TopComb.TwistedCocycle.ofSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.ofSubgroup

#check @TopComb.TwistedCocycle.graph_ofSubgroup
/--
info: 'TopComb.TwistedCocycle.graph_ofSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.graph_ofSubgroup

#check @TopComb.TwistedBundle.map_extendStructure_mem_graphFamily
/--
info: 'TopComb.TwistedBundle.map_extendStructure_mem_graphFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.map_extendStructure_mem_graphFamily

#check @TopComb.TwistedBundle.map_extendActing_mem_graphFamily
/--
info: 'TopComb.TwistedBundle.map_extendActing_mem_graphFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.map_extendActing_mem_graphFamily

#check @TopComb.homRightAction
/--
info: 'TopComb.homRightAction' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homRightAction

#check @TopComb.StructureExtension
/--
info: 'TopComb.StructureExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StructureExtension

#check @TopComb.StructureExtension.mk
/--
info: 'TopComb.StructureExtension.mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StructureExtension.mk

#check @TopComb.StructureExtension.mk_eq_mk_iff
/--
info: 'TopComb.StructureExtension.mk_eq_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StructureExtension.mk_eq_mk_iff

#check @TopComb.StructureExtension.mk_mul
/--
info: 'TopComb.StructureExtension.mk_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StructureExtension.mk_mul

#check @TopComb.StructureExtension.mk_surjective
/--
info: 'TopComb.StructureExtension.mk_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StructureExtension.mk_surjective

#check @TopComb.StructureExtension.lift
/--
info: 'TopComb.StructureExtension.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StructureExtension.lift

#check @TopComb.StructureExtension.lift_mk
/--
info: 'TopComb.StructureExtension.lift_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StructureExtension.lift_mk

#check @TopComb.StructureExtension.smul_mk
/--
info: 'TopComb.StructureExtension.smul_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StructureExtension.smul_mk

#check @TopComb.StructureExtension.actingAction
/--
info: 'TopComb.StructureExtension.actingAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StructureExtension.actingAction

#check @TopComb.StructureExtension.proj
/--
info: 'TopComb.StructureExtension.proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StructureExtension.proj

#check @TopComb.StructureExtension.isQuotientMap_mk
/--
info: 'TopComb.StructureExtension.isQuotientMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StructureExtension.isQuotientMap_mk

#check @TopComb.StructureExtension.isOpenQuotientMap_mk
/--
info: 'TopComb.StructureExtension.isOpenQuotientMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StructureExtension.isOpenQuotientMap_mk

#check @TopComb.StructureExtension.continuous_mk
/--
info: 'TopComb.StructureExtension.continuous_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StructureExtension.continuous_mk

#check @TopComb.StructureExtension.continuousSMul_actingAction
/--
info: 'TopComb.StructureExtension.continuousSMul_actingAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StructureExtension.continuousSMul_actingAction

#check @TopComb.StructureExtension.isOpenQuotientMap_proj
/--
info: 'TopComb.StructureExtension.isOpenQuotientMap_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StructureExtension.isOpenQuotientMap_proj

#check @TopComb.isNumerable_structureExtension
/--
info: 'TopComb.isNumerable_structureExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNumerable_structureExtension

#check @TopComb.CoversAlong
/--
info: 'TopComb.CoversAlong' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoversAlong

#check @TopComb.CoversAlong.id
/--
info: 'TopComb.CoversAlong.id' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoversAlong.id

#check @TopComb.CoversAlong.comp
/--
info: 'TopComb.CoversAlong.comp' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoversAlong.comp

#check @TopComb.coversAlong_iff
/--
info: 'TopComb.coversAlong_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coversAlong_iff

#check @TopComb.IsTwistedBundle.IsUniversal.exists_coversAlong
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.exists_coversAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.exists_coversAlong

#check @TopComb.IsTwistedBundle.IsUniversal.coversAlong_homotopic
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.coversAlong_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.coversAlong_homotopic

#check @TopComb.twistedProductStructureAction
/--
info: 'TopComb.twistedProductStructureAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedProductStructureAction

#check @TopComb.twistedProduct_structure_smul_mk
/--
info: 'TopComb.twistedProduct_structure_smul_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedProduct_structure_smul_mk

#check @TopComb.isNumerable_twistedProduct
/--
info: 'TopComb.isNumerable_twistedProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNumerable_twistedProduct

#check @TopComb.IsTwistedBundle.restrictActing
/--
info: 'TopComb.IsTwistedBundle.restrictActing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.restrictActing

#check @TopComb.TwistedCocycle.isFamilyNumerable_restrictActing
/--
info: 'TopComb.TwistedCocycle.isFamilyNumerable_restrictActing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.isFamilyNumerable_restrictActing

#check @TopComb.isFamilyNumerable_restrictActing
/--
info: 'TopComb.isFamilyNumerable_restrictActing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyNumerable_restrictActing

#check @TopComb.IsTwistedBundle.IsNumerable.restrictActing
/--
info: 'TopComb.IsTwistedBundle.IsNumerable.restrictActing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsNumerable.restrictActing

#check @TopComb.IsTwistedBundle.IsUniversal.restrictActing
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.restrictActing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.restrictActing

#check @TopComb.conjugateHomSetoid
/--
info: 'TopComb.conjugateHomSetoid' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjugateHomSetoid

#check @TopComb.homCocycle
/--
info: 'TopComb.homCocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCocycle

#check @TopComb.conjugateHom
/--
info: 'TopComb.conjugateHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjugateHom

#check @TopComb.TwistedCocycle.exists_conj_of_smul_eq
/--
info: 'TopComb.TwistedCocycle.exists_conj_of_smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.exists_conj_of_smul_eq

#check @TopComb.IsTwistedBundle.smul_smul_comm
/--
info: 'TopComb.IsTwistedBundle.smul_smul_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.smul_smul_comm

#check @TopComb.IsTwistedBundle.smul_eq_of_conj
/--
info: 'TopComb.IsTwistedBundle.smul_eq_of_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.smul_eq_of_conj

#check @TopComb.IsTwistedBundle.conj_of_smul_eq
/--
info: 'TopComb.IsTwistedBundle.conj_of_smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.conj_of_smul_eq

#check @TopComb.IsTwistedBundle.graph_smul_eq
/--
info: 'TopComb.IsTwistedBundle.graph_smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.graph_smul_eq

#check @TopComb.IsTwistedBundle.IsNumerable.exists_isOpen_conjugate
/--
info: 'TopComb.IsTwistedBundle.IsNumerable.exists_isOpen_conjugate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsNumerable.exists_isOpen_conjugate

#check @TopComb.IsTwistedBundle.exists_homomorphism
/--
info: 'TopComb.IsTwistedBundle.exists_homomorphism' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.exists_homomorphism

#check @TopComb.IsTwistedBundle.IsNumerable.exists_isLocallyConstant
/--
info: 'TopComb.IsTwistedBundle.IsNumerable.exists_isLocallyConstant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsNumerable.exists_isLocallyConstant

#check @TopComb.IsTwistedBundle.IsUniversal.exists_path_of_homomorphism
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.exists_path_of_homomorphism' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.exists_path_of_homomorphism

#check @TopComb.IsTwistedBundle.IsUniversal.joined_iff
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.joined_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.joined_iff

#check @TopComb.IsTwistedBundle.IsUniversal.exists_fixedComponentsEquiv
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.exists_fixedComponentsEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.exists_fixedComponentsEquiv

#check @TopComb.sndFactorAction
/--
info: 'TopComb.sndFactorAction' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sndFactorAction

#check @TopComb.borelStructureAction
/--
info: 'TopComb.borelStructureAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelStructureAction

#check @TopComb.borelStructure_smul_mk
/--
info: 'TopComb.borelStructure_smul_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelStructure_smul_mk

#check @TopComb.IsTwistedBundle.projMap
/--
info: 'TopComb.IsTwistedBundle.projMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.projMap

#check @TopComb.IsTwistedBundle.exists_isNumerable_prodSpace
/--
info: 'TopComb.IsTwistedBundle.exists_isNumerable_prodSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.exists_isNumerable_prodSpace

#check @TopComb.isNumerable_borelBundle
/--
info: 'TopComb.isNumerable_borelBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNumerable_borelBundle

#check @TopComb.TwistedBundleMap.totalMap
/--
info: 'TopComb.TwistedBundleMap.totalMap' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundleMap.totalMap

#check @TopComb.TwistedBundleMap.baseMap
/--
info: 'TopComb.TwistedBundleMap.baseMap' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundleMap.baseMap

#check @TopComb.TwistedBundleMap.borel_smul
/--
info: 'TopComb.TwistedBundleMap.borel_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundleMap.borel_smul

#check @TopComb.TwistedBundleMap.borel_proj
/--
info: 'TopComb.TwistedBundleMap.borel_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundleMap.borel_proj

#check @TopComb.TwistedBundleMap.exists_borel_homeomorph
/--
info: 'TopComb.TwistedBundleMap.exists_borel_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundleMap.exists_borel_homeomorph

#check @TopComb.EquivariantPrincipalBundle.borelFunctor
/--
info: 'TopComb.EquivariantPrincipalBundle.borelFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantPrincipalBundle.borelFunctor

#check @TopComb.ClassifiesBorel
/--
info: 'TopComb.ClassifiesBorel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassifiesBorel

#check @TopComb.IsTwistedBundle.IsNumerable.exists_classifiesBorel
/--
info: 'TopComb.IsTwistedBundle.IsNumerable.exists_classifiesBorel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsNumerable.exists_classifiesBorel

#check @TopComb.ClassifiesBorel.homotopic
/--
info: 'TopComb.ClassifiesBorel.homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassifiesBorel.homotopic

#check @TopComb.ClassifiesBorel.comp
/--
info: 'TopComb.ClassifiesBorel.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassifiesBorel.comp

#check @TopComb.ClassifiesBorel.homotopic_comp
/--
info: 'TopComb.ClassifiesBorel.homotopic_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassifiesBorel.homotopic_comp

#check @TopComb.exists_fiberHomotopyEquiv_of_right_inverse
/--
info: 'TopComb.exists_fiberHomotopyEquiv_of_right_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fiberHomotopyEquiv_of_right_inverse

#check @TopComb.ClassifiesBorel.comp_homotopic_snd
/--
info: 'TopComb.ClassifiesBorel.comp_homotopic_snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassifiesBorel.comp_homotopic_snd

#check @TopComb.ClassifiesBorel.exists_fiberHomotopyEquiv
/--
info: 'TopComb.ClassifiesBorel.exists_fiberHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassifiesBorel.exists_fiberHomotopyEquiv

#check @TopComb.MilnorJoin.homotopicWith_of_semilinear
/--
info: 'TopComb.MilnorJoin.homotopicWith_of_semilinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.homotopicWith_of_semilinear

#check @TopComb.IsUniversalPrincipal.homotopic_of_semilinear
/--
info: 'TopComb.IsUniversalPrincipal.homotopic_of_semilinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsUniversalPrincipal.homotopic_of_semilinear

#check @TopComb.homotopic_classifyingMap_of_semilinear
/--
info: 'TopComb.homotopic_classifyingMap_of_semilinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_classifyingMap_of_semilinear

#check @TopComb.isFamilyNumerable_restrictStructure
/--
info: 'TopComb.isFamilyNumerable_restrictStructure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyNumerable_restrictStructure

#check @TopComb.exists_isUniversal_restrictStructure
/--
info: 'TopComb.exists_isUniversal_restrictStructure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isUniversal_restrictStructure

#check @TopComb.quotientProd_twist
/--
info: 'TopComb.quotientProd_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientProd_twist

#check @TopComb.quotientProdActing
/--
info: 'TopComb.quotientProdActing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientProdActing

#check @TopComb.quotientProdMap
/--
info: 'TopComb.quotientProdMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientProdMap

#check @TopComb.quotientProdFiberMap
/--
info: 'TopComb.quotientProdFiberMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientProdFiberMap

#check @TopComb.coversAlong_quotientProdMap
/--
info: 'TopComb.coversAlong_quotientProdMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coversAlong_quotientProdMap

#check @TopComb.coversAlong_quotientProdFiberMap
/--
info: 'TopComb.coversAlong_quotientProdFiberMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coversAlong_quotientProdFiberMap

#check @TopComb.isStructureBundle_quotientProdMap
/--
info: 'TopComb.isStructureBundle_quotientProdMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStructureBundle_quotientProdMap

#check @TopComb.isEmbedding_quotientProdFiberMap
/--
info: 'TopComb.isEmbedding_quotientProdFiberMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmbedding_quotientProdFiberMap

#check @TopComb.IsTwistedBundle.IsUniversal.nonempty_fixedPoints
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.nonempty_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.nonempty_fixedPoints

#check @TopComb.exists_isUniversal_quotientProd
/--
info: 'TopComb.exists_isUniversal_quotientProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isUniversal_quotientProd

#check @TopComb.ClassifiesBorel.bundleClass_eq
/--
info: 'TopComb.ClassifiesBorel.bundleClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassifiesBorel.bundleClass_eq

#check @TopComb.AbelianBundle.homData
/--
info: 'TopComb.AbelianBundle.homData' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.homData

#check @TopComb.AbelianBundle.homAction
/--
info: 'TopComb.AbelianBundle.homAction' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.homAction

#check @TopComb.AbelianBundle.hasEquivariantCharts_unit
/--
info: 'TopComb.AbelianBundle.hasEquivariantCharts_unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.hasEquivariantCharts_unit

#check @TopComb.AbelianBundle.homBundle
/--
info: 'TopComb.AbelianBundle.homBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.homBundle

#check @TopComb.AbelianBundle.bundleClass_homBundle
/--
info: 'TopComb.AbelianBundle.bundleClass_homBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.bundleClass_homBundle

#check @TopComb.AbelianBundle.baseToBorel
/--
info: 'TopComb.AbelianBundle.baseToBorel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.baseToBorel

#check @TopComb.AbelianBundle.pullOrdinary_classifyingMap
/--
info: 'TopComb.AbelianBundle.pullOrdinary_classifyingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.pullOrdinary_classifyingMap

#check @TopComb.AbelianBundle.classifyingHom
/--
info: 'TopComb.AbelianBundle.classifyingHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.classifyingHom

#check @TopComb.AbelianBundle.classifyingHom_apply
/--
info: 'TopComb.AbelianBundle.classifyingHom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.classifyingHom_apply

#check @TopComb.AbelianBundle.classes_mul_comp
/--
info: 'TopComb.AbelianBundle.classes_mul_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.classes_mul_comp

#check @TopComb.AbelianBundle.subgroupInclusion
/--
info: 'TopComb.AbelianBundle.subgroupInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.subgroupInclusion

#check @TopComb.AbelianBundle.orbitBorelMap
/--
info: 'TopComb.AbelianBundle.orbitBorelMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.orbitBorelMap

#check @TopComb.AbelianBundle.orbitBorelMap_mk
/--
info: 'TopComb.AbelianBundle.orbitBorelMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.orbitBorelMap_mk

#check @TopComb.AbelianBundle.exists_orbitQuotientHomeomorph
/--
info: 'TopComb.AbelianBundle.exists_orbitQuotientHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.exists_orbitQuotientHomeomorph

#check @TopComb.AbelianBundle.exists_orbitBorelEquiv
/--
info: 'TopComb.AbelianBundle.exists_orbitBorelEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.exists_orbitBorelEquiv

#check @TopComb.AbelianBundle.alphaHomotopy_mk_of_classifiesBorel
/--
info: 'TopComb.AbelianBundle.alphaHomotopy_mk_of_classifiesBorel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.alphaHomotopy_mk_of_classifiesBorel

#check @TopComb.AbelianBundle.alphaHomotopy_comp_orbitBorelMap
/--
info: 'TopComb.AbelianBundle.alphaHomotopy_comp_orbitBorelMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.alphaHomotopy_comp_orbitBorelMap

#check @TopComb.AbelianBundle.exists_point_of_subgroupHom
/--
info: 'TopComb.AbelianBundle.exists_point_of_subgroupHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.exists_point_of_subgroupHom

#check @TopComb.AbelianBundle.eq_of_equivariantHomotopic
/--
info: 'TopComb.AbelianBundle.eq_of_equivariantHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.eq_of_equivariantHomotopic

#check @TopComb.AbelianBundle.exists_orbitClassesEquiv
/--
info: 'TopComb.AbelianBundle.exists_orbitClassesEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.exists_orbitClassesEquiv

#check @TopComb.AbelianBundle.classifyingHom_subgroup_bijective
/--
info: 'TopComb.AbelianBundle.classifyingHom_subgroup_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.classifyingHom_subgroup_bijective

#check @TopComb.AbelianBundle.classifyingHom_bijective
/--
info: 'TopComb.AbelianBundle.classifyingHom_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbelianBundle.classifyingHom_bijective

#check @TopComb.isIso_biprod_lift_of_additive
/--
info: 'TopComb.isIso_biprod_lift_of_additive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_biprod_lift_of_additive

#check @TopComb.EIExternal.tensorAssocIso
/--
info: 'TopComb.EIExternal.tensorAssocIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.tensorAssocIso

#check @TopComb.EIExternal.tensorCommIso
/--
info: 'TopComb.EIExternal.tensorCommIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.tensorCommIso

#check @TopComb.EIExternal.tensorAssocIso_hom_tmul
/--
info: 'TopComb.EIExternal.tensorAssocIso_hom_tmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.tensorAssocIso_hom_tmul

#check @TopComb.EIExternal.tensorCommIso_hom_tmul
/--
info: 'TopComb.EIExternal.tensorCommIso_hom_tmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.tensorCommIso_hom_tmul

#check @TopComb.EIExternal.tensorRight
/--
info: 'TopComb.EIExternal.tensorRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.tensorRight

#check @TopComb.EIExternal.tensorLeft
/--
info: 'TopComb.EIExternal.tensorLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.tensorLeft

#check @TopComb.EIExternal.additive_tensorRight
/--
info: 'TopComb.EIExternal.additive_tensorRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.additive_tensorRight

#check @TopComb.EIExternal.additive_tensorLeft
/--
info: 'TopComb.EIExternal.additive_tensorLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.additive_tensorLeft

#check @TopComb.EIExternal.isIso_tensor_biprod_left
/--
info: 'TopComb.EIExternal.isIso_tensor_biprod_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.isIso_tensor_biprod_left

#check @TopComb.EIExternal.isIso_tensor_biprod_right
/--
info: 'TopComb.EIExternal.isIso_tensor_biprod_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.isIso_tensor_biprod_right

#check @TopComb.EIExternal.preservesColimits_tensorRight
/--
info: 'TopComb.EIExternal.preservesColimits_tensorRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.preservesColimits_tensorRight

#check @TopComb.EIExternal.preservesColimits_tensorLeft
/--
info: 'TopComb.EIExternal.preservesColimits_tensorLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.preservesColimits_tensorLeft

#check @TopComb.CatTensor.leftFunctor
/--
info: 'TopComb.CatTensor.leftFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.leftFunctor

#check @TopComb.CatTensor.rightFunctor
/--
info: 'TopComb.CatTensor.rightFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.rightFunctor

#check @TopComb.CatTensor.additive_leftFunctor
/--
info: 'TopComb.CatTensor.additive_leftFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.additive_leftFunctor

#check @TopComb.CatTensor.additive_rightFunctor
/--
info: 'TopComb.CatTensor.additive_rightFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.additive_rightFunctor

#check @TopComb.CatTensor.isIso_biprod_left
/--
info: 'TopComb.CatTensor.isIso_biprod_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.isIso_biprod_left

#check @TopComb.CatTensor.isIso_biprod_right
/--
info: 'TopComb.CatTensor.isIso_biprod_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.isIso_biprod_right

#check @TopComb.EIExternal.prodHomEquiv
/--
info: 'TopComb.EIExternal.prodHomEquiv' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.prodHomEquiv

#check @TopComb.EIExternal.freeYonedaTensorIso
/--
info: 'TopComb.EIExternal.freeYonedaTensorIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.freeYonedaTensorIso

#check @TopComb.EIExternal.freeYonedaTensorIso_hom_single
/--
info: 'TopComb.EIExternal.freeYonedaTensorIso_hom_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.freeYonedaTensorIso_hom_single

#check @TopComb.EIExternal.freeYonedaTensorIso_natural
/--
info: 'TopComb.EIExternal.freeYonedaTensorIso_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.freeYonedaTensorIso_natural

#check @TopComb.EIExternal.isZero_tensor_left
/--
info: 'TopComb.EIExternal.isZero_tensor_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.isZero_tensor_left

#check @TopComb.EIExternal.isZero_tensor_right
/--
info: 'TopComb.EIExternal.isZero_tensor_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.isZero_tensor_right

#check @TopComb.EIExternal.tensorSigmaIso
/--
info: 'TopComb.EIExternal.tensorSigmaIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.tensorSigmaIso

#check @TopComb.EIExternal.isFreeSummandIn_tensor
/--
info: 'TopComb.EIExternal.isFreeSummandIn_tensor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.isFreeSummandIn_tensor

#check @TopComb.EIExternal.epi_map
/--
info: 'TopComb.EIExternal.epi_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.epi_map

#check @TopComb.IsFreeCategoryModule.tensor
/--
info: 'TopComb.IsFreeCategoryModule.tensor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFreeCategoryModule.tensor

#check @TopComb.IsFinitelyGeneratedCategoryModule.tensor
/--
info: 'TopComb.IsFinitelyGeneratedCategoryModule.tensor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFinitelyGeneratedCategoryModule.tensor

#check @TopComb.EIExternal.projective_tensor
/--
info: 'TopComb.EIExternal.projective_tensor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.projective_tensor

#check @TopComb.EIKGenerator.tensorLeft
/--
info: 'TopComb.EIKGenerator.tensorLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGenerator.tensorLeft

#check @TopComb.EIKGenerator.signed_tensorLeft
/--
info: 'TopComb.EIKGenerator.signed_tensorLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGenerator.signed_tensorLeft

#check @TopComb.EIKGroup.tensorGenerator
/--
info: 'TopComb.EIKGroup.tensorGenerator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.tensorGenerator

#check @TopComb.EIKGroup.tensorGenerator_cls
/--
info: 'TopComb.EIKGroup.tensorGenerator_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.tensorGenerator_cls

#check @TopComb.EIKGroup.eq_zero_of_yoneda
/--
info: 'TopComb.EIKGroup.eq_zero_of_yoneda' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.eq_zero_of_yoneda

#check @TopComb.EIKGroup.tensorPairing
/--
info: 'TopComb.EIKGroup.tensorPairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.tensorPairing

#check @TopComb.EIKGroup.tensorPairing_cls
/--
info: 'TopComb.EIKGroup.tensorPairing_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.tensorPairing_cls

#check @TopComb.EIKGroup.pairing_ext
/--
info: 'TopComb.EIKGroup.pairing_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.pairing_ext

#check @TopComb.EIKGroup.tensorPairing_yoneda
/--
info: 'TopComb.EIKGroup.tensorPairing_yoneda' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.tensorPairing_yoneda

#check @TopComb.EIKGroup.compare_tensorPairing
/--
info: 'TopComb.EIKGroup.compare_tensorPairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.compare_tensorPairing

#check @TopComb.restrictionYonedaIso
/--
info: 'TopComb.restrictionYonedaIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restrictionYonedaIso

#check @TopComb.restrictionYonedaIso_natural
/--
info: 'TopComb.restrictionYonedaIso_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restrictionYonedaIso_natural

#check @TopComb.restriction_preservesFreeGenerators
/--
info: 'TopComb.restriction_preservesFreeGenerators' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restriction_preservesFreeGenerators

#check @TopComb.restriction_preservesRepresentableAutos
/--
info: 'TopComb.restriction_preservesRepresentableAutos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restriction_preservesRepresentableAutos

#check @TopComb.EIExternal.full_pointFactors
/--
info: 'TopComb.EIExternal.full_pointFactors' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.full_pointFactors

#check @TopComb.EIExternal.faithful_pointFactors
/--
info: 'TopComb.EIExternal.faithful_pointFactors' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.faithful_pointFactors

#check @TopComb.EIExternal.essSurj_pointFactors
/--
info: 'TopComb.EIExternal.essSurj_pointFactors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.essSurj_pointFactors

#check @TopComb.EIKGroup.pointPairing
/--
info: 'TopComb.EIKGroup.pointPairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.pointPairing

#check @TopComb.EIKGroup.pointPairing_cls
/--
info: 'TopComb.EIKGroup.pointPairing_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.pointPairing_cls

#check @TopComb.EIKGroup.splitAt_tensorPairing
/--
info: 'TopComb.EIKGroup.splitAt_tensorPairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.splitAt_tensorPairing

#check @TopComb.EIKGroup.tensorPairing_extension
/--
info: 'TopComb.EIKGroup.tensorPairing_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.tensorPairing_extension

#check @TopComb.EIKGroup.extensionEquiv_symm_tensorPairing
/--
info: 'TopComb.EIKGroup.extensionEquiv_symm_tensorPairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.extensionEquiv_symm_tensorPairing
