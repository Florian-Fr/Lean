module

import TopComb.EquivariantHomotopy.StableStemSplittingLie.CellComponents
import TopComb.EquivariantHomotopy.StableStemSplittingLie.DegreeDetection
import TopComb.EquivariantHomotopy.StableStemSplittingLie.EvaluationDegrees
import TopComb.EquivariantHomotopy.StableStemSplittingLie.FibreRetracts
import TopComb.EquivariantHomotopy.StableStemSplittingLie.FibreValues
import TopComb.EquivariantHomotopy.StableStemSplittingLie.FiniteStems
import TopComb.EquivariantHomotopy.StableStemSplittingLie.FreePowersLie
import TopComb.EquivariantHomotopy.StableStemSplittingLie.IndexClasses
import TopComb.EquivariantHomotopy.StableStemSplittingLie.IndexMaps
import TopComb.EquivariantHomotopy.StableStemSplittingLie.IndexTransfers
import TopComb.EquivariantHomotopy.StableStemSplittingLie.InductionHomomorphisms
import TopComb.EquivariantHomotopy.StableStemSplittingLie.InfiniteWeylVanishing
import TopComb.EquivariantHomotopy.StableStemSplittingLie.OrbitMaps
import TopComb.EquivariantHomotopy.StableStemSplittingLie.OrbitSplitting
import TopComb.EquivariantHomotopy.StableStemSplittingLie.PointBasis
import TopComb.EquivariantHomotopy.StableStemSplittingLie.PointClasses
import TopComb.EquivariantHomotopy.StableStemSplittingLie.RepresentativeDegrees
import TopComb.EquivariantHomotopy.StableStemSplittingLie.RestrictedSections
import TopComb.EquivariantHomotopy.StableStemSplittingLie.RetractSpans
import TopComb.EquivariantHomotopy.StableStemSplittingLie.SpanValues
import TopComb.EquivariantHomotopy.StableStemSplittingLie.StableOrbitCategoryLie
import TopComb.EquivariantHomotopy.StableStemSplittingLie.StemSplittingLie
import TopComb.EquivariantHomotopy.StableStemSplittingLie.TransferComposition
import TopComb.EquivariantHomotopy.StableStemSplittingLie.TransferConjugation
import TopComb.EquivariantHomotopy.StableStemSplittingLie.TransferIndependence
import TopComb.EquivariantHomotopy.StableStemSplittingLie.TransferVanishing
import TopComb.EquivariantHomotopy.StableStemSplittingLie.TransitiveTransfer
import TopComb.EquivariantHomotopy.StableStemSplittingLie.WeylSummands

/-! The splitting of the equivariant stable stems for compact Lie groups. Each
`#print axioms` is guarded to list only Lean's three standard axioms. -/

#check @TopComb.isOpen_pathComponent_fixedPoints_quotient
/--
info: 'TopComb.isOpen_pathComponent_fixedPoints_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_pathComponent_fixedPoints_quotient

#check @TopComb.coset_mem_fixedPoints_iff
/--
info: 'TopComb.coset_mem_fixedPoints_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coset_mem_fixedPoints_iff

#check @TopComb.isClosed_of_forall_joined
/--
info: 'TopComb.isClosed_of_forall_joined' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_of_forall_joined

#check @TopComb.RelGCWComplex.isClosed_of_joinedIn_lie
/--
info: 'TopComb.RelGCWComplex.isClosed_of_joinedIn_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isClosed_of_joinedIn_lie

#check @TopComb.RelGCWComplex.hasOpenFixedComponents_lie
/--
info: 'TopComb.RelGCWComplex.hasOpenFixedComponents_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.hasOpenFixedComponents_lie

#check @TopComb.fixedPathComponent
/--
info: 'TopComb.fixedPathComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPathComponent

#check @TopComb.isClopen_fixedPathComponent
/--
info: 'TopComb.isClopen_fixedPathComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClopen_fixedPathComponent

#check @TopComb.finite_fixedPoints_quotient_self
/--
info: 'TopComb.finite_fixedPoints_quotient_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_fixedPoints_quotient_self

#check @TopComb.LiePlusClasses.lieDegree_pointClass
/--
info: 'TopComb.LiePlusClasses.lieDegree_pointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.lieDegree_pointClass

#check @TopComb.LiePlusClasses.eq_zero_of_lieDegree
/--
info: 'TopComb.LiePlusClasses.eq_zero_of_lieDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.eq_zero_of_lieDegree

#check @TopComb.LiePlusClasses.eq_of_lieDegree
/--
info: 'TopComb.LiePlusClasses.eq_of_lieDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.eq_of_lieDegree

#check @TopComb.LiePlusClasses.lieTransfer_pointClass
/--
info: 'TopComb.LiePlusClasses.lieTransfer_pointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.lieTransfer_pointClass

#check @TopComb.componentDegree_eq_of_semiconj
/--
info: 'TopComb.componentDegree_eq_of_semiconj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.componentDegree_eq_of_semiconj

#check @TopComb.LiePlusClasses.evaluation
/--
info: 'TopComb.LiePlusClasses.evaluation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.evaluation

#check @TopComb.LiePlusClasses.evaluation_comp
/--
info: 'TopComb.LiePlusClasses.evaluation_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.evaluation_comp

#check @TopComb.LiePlusClasses.evaluation_stableClassOver
/--
info: 'TopComb.LiePlusClasses.evaluation_stableClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.evaluation_stableClassOver

#check @TopComb.LiePlusClasses.lieDegree_stableClassOver
/--
info: 'TopComb.LiePlusClasses.lieDegree_stableClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.lieDegree_stableClassOver

#check @TopComb.LiePlusClasses.lieDegree_evaluation_eq
/--
info: 'TopComb.LiePlusClasses.lieDegree_evaluation_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.lieDegree_evaluation_eq

#check @TopComb.isGENR_fibre
/--
info: 'TopComb.isGENR_fibre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGENR_fibre

#check @TopComb.orbitProduct
/--
info: 'TopComb.orbitProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitProduct

#check @TopComb.orbitProduct.fst
/--
info: 'TopComb.orbitProduct.fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitProduct.fst

#check @TopComb.orbitProduct.snd
/--
info: 'TopComb.orbitProduct.snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitProduct.snd

#check @TopComb.orbitProduct.lift
/--
info: 'TopComb.orbitProduct.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitProduct.lift

#check @TopComb.orbitFibre
/--
info: 'TopComb.orbitFibre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitFibre

#check @TopComb.fibreInclusion
/--
info: 'TopComb.fibreInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fibreInclusion

#check @TopComb.CompactGENROver.fibre
/--
info: 'TopComb.CompactGENROver.fibre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENROver.fibre

#check @TopComb.inducedLift
/--
info: 'TopComb.inducedLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedLift

#check @TopComb.inducedLift_mk
/--
info: 'TopComb.inducedLift_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedLift_mk

#check @TopComb.coe_mul_subgroup
/--
info: 'TopComb.coe_mul_subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_mul_subgroup

#check @TopComb.shearMap
/--
info: 'TopComb.shearMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shearMap

#check @TopComb.shearMap_mk
/--
info: 'TopComb.shearMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shearMap_mk

#check @TopComb.bijective_shearMap
/--
info: 'TopComb.bijective_shearMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_shearMap

#check @TopComb.RetractClassGroupOver.bijective_map_of_bijective
/--
info: 'TopComb.RetractClassGroupOver.bijective_map_of_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.bijective_map_of_bijective

#check @TopComb.RetractClassGroupOver.orbitInduction
/--
info: 'TopComb.RetractClassGroupOver.orbitInduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.orbitInduction

#check @TopComb.RetractClassGroupOver.orbitInduction_of
/--
info: 'TopComb.RetractClassGroupOver.orbitInduction_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.orbitInduction_of

#check @TopComb.RetractClassGroupOver.bijective_orbitInduction
/--
info: 'TopComb.RetractClassGroupOver.bijective_orbitInduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.bijective_orbitInduction

#check @TopComb.RetractClassGroupOver.sliceEquiv
/--
info: 'TopComb.RetractClassGroupOver.sliceEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.sliceEquiv

#check @TopComb.smul_unitCoset
/--
info: 'TopComb.smul_unitCoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_unitCoset

#check @TopComb.RetractClassGroupOver.sliceEquiv_of
/--
info: 'TopComb.RetractClassGroupOver.sliceEquiv_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.sliceEquiv_of

#check @TopComb.LiePlusClasses.joinedIn_fixedSet_smul
/--
info: 'TopComb.LiePlusClasses.joinedIn_fixedSet_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.joinedIn_fixedSet_smul

#check @TopComb.LiePlusClasses.homeomorphOfIsEmbedding
/--
info: 'TopComb.LiePlusClasses.homeomorphOfIsEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.homeomorphOfIsEmbedding

#check @TopComb.LiePlusClasses.isEmbedding_fixedFiberOver
/--
info: 'TopComb.LiePlusClasses.isEmbedding_fixedFiberOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.isEmbedding_fixedFiberOver

#check @TopComb.LiePlusClasses.subgroupInclusionHom₂
/--
info: 'TopComb.LiePlusClasses.subgroupInclusionHom₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.subgroupInclusionHom₂

#check @TopComb.LiePlusClasses.evaluation_eq_toLieClasses_fibre
/--
info: 'TopComb.LiePlusClasses.evaluation_eq_toLieClasses_fibre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.evaluation_eq_toLieClasses_fibre

#check @TopComb.LiePlusClasses.discreteEquiv_pointClass
/--
info: 'TopComb.LiePlusClasses.discreteEquiv_pointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.discreteEquiv_pointClass

#check @TopComb.toStableClasses_stemSplittingLie
/--
info: 'TopComb.toStableClasses_stemSplittingLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toStableClasses_stemSplittingLie

#check @TopComb.orbitProductInclusion
/--
info: 'TopComb.orbitProductInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitProductInclusion

#check @TopComb.inducedToOrbitProduct
/--
info: 'TopComb.inducedToOrbitProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedToOrbitProduct

#check @TopComb.inducedToOrbitProduct_mk
/--
info: 'TopComb.inducedToOrbitProduct_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedToOrbitProduct_mk

#check @TopComb.orbitProductToInduced
/--
info: 'TopComb.orbitProductToInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitProductToInduced

#check @TopComb.inducedToOrbitProduct_comp
/--
info: 'TopComb.inducedToOrbitProduct_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedToOrbitProduct_comp

#check @TopComb.orbitProductToInduced_comp
/--
info: 'TopComb.orbitProductToInduced_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitProductToInduced_comp

#check @TopComb.GradedStableClassesOver.targetEquiv
/--
info: 'TopComb.GradedStableClassesOver.targetEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.targetEquiv

#check @TopComb.freeProductEquivLie
/--
info: 'TopComb.freeProductEquivLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeProductEquivLie

#check @TopComb.freeProductEquivLie_apply
/--
info: 'TopComb.freeProductEquivLie_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeProductEquivLie_apply

#check @TopComb.freePowerEquivLie
/--
info: 'TopComb.freePowerEquivLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freePowerEquivLie

#check @TopComb.constantPointMap
/--
info: 'TopComb.constantPointMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.constantPointMap

#check @TopComb.isIndexMap_toPoint
/--
info: 'TopComb.isIndexMap_toPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIndexMap_toPoint

#check @TopComb.IsIndexMap.comp_homeomorph
/--
info: 'TopComb.IsIndexMap.comp_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsIndexMap.comp_homeomorph

#check @TopComb.LiePlusClasses.IsIndexClass
/--
info: 'TopComb.LiePlusClasses.IsIndexClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.IsIndexClass

#check @TopComb.LiePlusClasses.lieDegree
/--
info: 'TopComb.LiePlusClasses.lieDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.lieDegree

#check @TopComb.LiePlusClasses.IsIndexClass.lieDegree_eq
/--
info: 'TopComb.LiePlusClasses.IsIndexClass.lieDegree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.IsIndexClass.lieDegree_eq

#check @TopComb.LiePlusClasses.IsIndexClass.comp_homeomorph
/--
info: 'TopComb.LiePlusClasses.IsIndexClass.comp_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.IsIndexClass.comp_homeomorph

#check @TopComb.LiePlusClasses.lieTransfer
/--
info: 'TopComb.LiePlusClasses.lieTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.lieTransfer

#check @TopComb.LiePlusClasses.lieTransfer_ofMap
/--
info: 'TopComb.LiePlusClasses.lieTransfer_ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.lieTransfer_ofMap

#check @TopComb.LiePlusClasses.exists_lieTransfer_eq
/--
info: 'TopComb.LiePlusClasses.exists_lieTransfer_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.exists_lieTransfer_eq

#check @TopComb.LiePlusClasses.ofMap_toPoint_eq
/--
info: 'TopComb.LiePlusClasses.ofMap_toPoint_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.ofMap_toPoint_eq

#check @TopComb.LiePlusClasses.exists_pointClass_eq
/--
info: 'TopComb.LiePlusClasses.exists_pointClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.exists_pointClass_eq

#check @TopComb.LiePlusClasses.isIndexClass_pointClass
/--
info: 'TopComb.LiePlusClasses.isIndexClass_pointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.isIndexClass_pointClass

#check @TopComb.LiePlusClasses.isIndexClass_lieTransfer_pointClass
/--
info: 'TopComb.LiePlusClasses.isIndexClass_lieTransfer_pointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.isIndexClass_lieTransfer_pointClass

#check @TopComb.LiePlusClasses.cosetToTwisted
/--
info: 'TopComb.LiePlusClasses.cosetToTwisted' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.cosetToTwisted

#check @TopComb.LiePlusClasses.cosetToTwisted_mk
/--
info: 'TopComb.LiePlusClasses.cosetToTwisted_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.cosetToTwisted_mk

#check @TopComb.LiePlusClasses.bijective_cosetToTwisted
/--
info: 'TopComb.LiePlusClasses.bijective_cosetToTwisted' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.bijective_cosetToTwisted

#check @TopComb.LiePlusClasses.isIndexClass_pointMap
/--
info: 'TopComb.LiePlusClasses.isIndexClass_pointMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.isIndexClass_pointMap

#check @TopComb.LiePlusClasses.isIndexClass_lieTransfer_pointMap
/--
info: 'TopComb.LiePlusClasses.isIndexClass_lieTransfer_pointMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.isIndexClass_lieTransfer_pointMap

#check @TopComb.IsIndexMap
/--
info: 'TopComb.IsIndexMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsIndexMap

#check @TopComb.IsIndexMap.componentDegree_eq
/--
info: 'TopComb.IsIndexMap.componentDegree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsIndexMap.componentDegree_eq

#check @TopComb.IndexNeighbourhood.exists_of_eq
/--
info: 'TopComb.IndexNeighbourhood.exists_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexNeighbourhood.exists_of_eq

#check @TopComb.OrbitTube.sumOrbitMap
/--
info: 'TopComb.OrbitTube.sumOrbitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.sumOrbitMap

#check @TopComb.OrbitTube.assocInv_mk_coe
/--
info: 'TopComb.OrbitTube.assocInv_mk_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.assocInv_mk_coe

#check @TopComb.OrbitTube.sumOrbitMap_mk
/--
info: 'TopComb.OrbitTube.sumOrbitMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.sumOrbitMap_mk

#check @TopComb.OrbitTube.sumOrbitMap_of_forall_ne
/--
info: 'TopComb.OrbitTube.sumOrbitMap_of_forall_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.sumOrbitMap_of_forall_ne

#check @TopComb.OrbitTube.isIndexMap_orbitMap
/--
info: 'TopComb.OrbitTube.isIndexMap_orbitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.isIndexMap_orbitMap

#check @TopComb.orbitProdHomeomorph
/--
info: 'TopComb.orbitProdHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitProdHomeomorph

#check @TopComb.RetractClassGroupOver.of_eq_of_bijective
/--
info: 'TopComb.RetractClassGroupOver.of_eq_of_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.of_eq_of_bijective

#check @TopComb.RetractClassGroupOver.toLieClasses
/--
info: 'TopComb.RetractClassGroupOver.toLieClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.toLieClasses

#check @TopComb.RetractClassGroupOver.toLieClasses_orbitClass
/--
info: 'TopComb.RetractClassGroupOver.toLieClasses_orbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.toLieClasses_orbitClass

#check @TopComb.RetractClassGroupOver.toLieClasses_of_orbit
/--
info: 'TopComb.RetractClassGroupOver.toLieClasses_of_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.toLieClasses_of_orbit

#check @TopComb.RetractClassGroupOver.surjective_toLieClasses
/--
info: 'TopComb.RetractClassGroupOver.surjective_toLieClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.surjective_toLieClasses

#check @TopComb.RetractClassGroupOver.eulerChar_fiber_eq
/--
info: 'TopComb.RetractClassGroupOver.eulerChar_fiber_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.eulerChar_fiber_eq

#check @TopComb.RetractClassGroupOver.fixedFiberOver
/--
info: 'TopComb.RetractClassGroupOver.fixedFiberOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.fixedFiberOver

#check @TopComb.RetractClassGroupOver.eulerChar_fixedPathComponent_eq
/--
info: 'TopComb.RetractClassGroupOver.eulerChar_fixedPathComponent_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.eulerChar_fixedPathComponent_eq

#check @TopComb.RetractClassGroupOver.lieDegree_toLieClasses
/--
info: 'TopComb.RetractClassGroupOver.lieDegree_toLieClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.lieDegree_toLieClasses

#check @TopComb.subgroupInclusionHom
/--
info: 'TopComb.subgroupInclusionHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupInclusionHom

#check @TopComb.GSpaceCat.inducedAction
/--
info: 'TopComb.GSpaceCat.inducedAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.inducedAction

#check @TopComb.GSpaceCat.inducedAction_mk
/--
info: 'TopComb.GSpaceCat.inducedAction_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.inducedAction_mk

#check @TopComb.RetractClassGroupOver.lieTransfer_toLieClasses
/--
info: 'TopComb.RetractClassGroupOver.lieTransfer_toLieClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.lieTransfer_toLieClasses

#check @TopComb.hasHomotopyExtensionProperty_of_isClopen
/--
info: 'TopComb.hasHomotopyExtensionProperty_of_isClopen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasHomotopyExtensionProperty_of_isClopen

#check @TopComb.pointedHomotopic_const_of_weylDim
/--
info: 'TopComb.pointedHomotopic_const_of_weylDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedHomotopic_const_of_weylDim

#check @TopComb.StableClassesOver.eq_zero_of_finite_weyl
/--
info: 'TopComb.StableClassesOver.eq_zero_of_finite_weyl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.eq_zero_of_finite_weyl

#check @TopComb.LiePlusClasses
/--
info: 'TopComb.LiePlusClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses

#check @TopComb.liePlusHom
/--
info: 'TopComb.liePlusHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.liePlusHom

#check @TopComb.liePlusHom_id
/--
info: 'TopComb.liePlusHom_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.liePlusHom_id

#check @TopComb.liePlusHom_liePlusHom
/--
info: 'TopComb.liePlusHom_liePlusHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.liePlusHom_liePlusHom

#check @TopComb.liePlusHom_congr
/--
info: 'TopComb.liePlusHom_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.liePlusHom_congr

#check @TopComb.liePlusEquiv
/--
info: 'TopComb.liePlusEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.liePlusEquiv

#check @TopComb.liePlusEquiv_apply
/--
info: 'TopComb.liePlusEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.liePlusEquiv_apply

#check @TopComb.LiePlusClasses.eq_zero_of_forall_infinite
/--
info: 'TopComb.LiePlusClasses.eq_zero_of_forall_infinite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.eq_zero_of_forall_infinite

#check @TopComb.LiePlusClasses.eq_zero_of_free
/--
info: 'TopComb.LiePlusClasses.eq_zero_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.eq_zero_of_free

#check @TopComb.LiePlusClasses.eq_zero_of_classifying_prod
/--
info: 'TopComb.LiePlusClasses.eq_zero_of_classifying_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.eq_zero_of_classifying_prod

#check @TopComb.unitCosetMap
/--
info: 'TopComb.unitCosetMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitCosetMap

#check @TopComb.isInduced_unitCosetMap
/--
info: 'TopComb.isInduced_unitCosetMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isInduced_unitCosetMap

#check @TopComb.orbitSourceEquivLie
/--
info: 'TopComb.orbitSourceEquivLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitSourceEquivLie

#check @TopComb.orbitSourceEquivLie_apply
/--
info: 'TopComb.orbitSourceEquivLie_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitSourceEquivLie_apply

#check @TopComb.HasOpenFixedComponents.subgroup
/--
info: 'TopComb.HasOpenFixedComponents.subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasOpenFixedComponents.subgroup

#check @TopComb.hasOpenFixedComponents_quotient
/--
info: 'TopComb.hasOpenFixedComponents_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasOpenFixedComponents_quotient

#check @TopComb.orbitMapBasisLie
/--
info: 'TopComb.orbitMapBasisLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitMapBasisLie

#check @TopComb.orbitSourceEquivLie_orbitMapBasisLie
/--
info: 'TopComb.orbitSourceEquivLie_orbitMapBasisLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitSourceEquivLie_orbitMapBasisLie

#check @TopComb.ZeroSphere.toPoint
/--
info: 'TopComb.ZeroSphere.toPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroSphere.toPoint

#check @TopComb.isOpen_subgroupOf_normalizer
/--
info: 'TopComb.isOpen_subgroupOf_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_subgroupOf_normalizer

#check @TopComb.weylToInduced_aux
/--
info: 'TopComb.weylToInduced_aux' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylToInduced_aux

#check @TopComb.weylToInduced
/--
info: 'TopComb.weylToInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylToInduced

#check @TopComb.weylToInduced_proj
/--
info: 'TopComb.weylToInduced_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylToInduced_proj

#check @TopComb.weylToZeroSphere
/--
info: 'TopComb.weylToZeroSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylToZeroSphere

#check @TopComb.weylToZeroSphere_apply
/--
info: 'TopComb.weylToZeroSphere_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylToZeroSphere_apply

#check @TopComb.weylToInduced_eq_or
/--
info: 'TopComb.weylToInduced_eq_or' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylToInduced_eq_or

#check @TopComb.StableClassesOver.mapHom_classOver
/--
info: 'TopComb.StableClassesOver.mapHom_classOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.mapHom_classOver

#check @TopComb.StableClassesOver.orbitPointClass
/--
info: 'TopComb.StableClassesOver.orbitPointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitPointClass

#check @TopComb.StableClassesOver.mapHom_orbitPointClass
/--
info: 'TopComb.StableClassesOver.mapHom_orbitPointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.mapHom_orbitPointClass

#check @TopComb.StableClassesOver.unitOrbitClass
/--
info: 'TopComb.StableClassesOver.unitOrbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.unitOrbitClass

#check @TopComb.StableClassesOver.changeHom_unitOrbitClass
/--
info: 'TopComb.StableClassesOver.changeHom_unitOrbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.changeHom_unitOrbitClass

#check @TopComb.StableClassesOver.inflatedUnitOrbitClass
/--
info: 'TopComb.StableClassesOver.inflatedUnitOrbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.inflatedUnitOrbitClass

#check @TopComb.StableClassesOver.changeHom_inflatedUnitOrbitClass
/--
info: 'TopComb.StableClassesOver.changeHom_inflatedUnitOrbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.changeHom_inflatedUnitOrbitClass

#check @TopComb.StableClassesOver.extend_comp_extend_weylToInduced
/--
info: 'TopComb.StableClassesOver.extend_comp_extend_weylToInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.extend_comp_extend_weylToInduced

#check @TopComb.StableClassesOver.exists_mapHom_extend_weylToInduced
/--
info: 'TopComb.StableClassesOver.exists_mapHom_extend_weylToInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.exists_mapHom_extend_weylToInduced

#check @TopComb.StableClassesOver.inflOrigin_unitOrbitClass
/--
info: 'TopComb.StableClassesOver.inflOrigin_unitOrbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.inflOrigin_unitOrbitClass

#check @TopComb.StableClassesOver.splittingLie_unitOrbitClass_eq
/--
info: 'TopComb.StableClassesOver.splittingLie_unitOrbitClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.splittingLie_unitOrbitClass_eq

#check @TopComb.StableClassesOver.splittingLie_unitOrbitClass
/--
info: 'TopComb.StableClassesOver.splittingLie_unitOrbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.splittingLie_unitOrbitClass

#check @TopComb.dfinsuppBasis_apply
/--
info: 'TopComb.dfinsuppBasis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dfinsuppBasis_apply

#check @TopComb.exists_basis_of_bijective_toAddMonoid
/--
info: 'TopComb.exists_basis_of_bijective_toAddMonoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_basis_of_bijective_toAddMonoid

#check @TopComb.coe_mem_fixedSet
/--
info: 'TopComb.coe_mem_fixedSet' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_mem_fixedSet

#check @TopComb.LiePlusClasses.discreteEquiv_symm_pointClass
/--
info: 'TopComb.LiePlusClasses.discreteEquiv_symm_pointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.discreteEquiv_symm_pointClass

#check @TopComb.LiePlusClasses.exists_basis_classifying_prod
/--
info: 'TopComb.LiePlusClasses.exists_basis_classifying_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.exists_basis_classifying_prod

#check @TopComb.LiePlusClasses.exists_basis_weylSummand
/--
info: 'TopComb.LiePlusClasses.exists_basis_weylSummand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.exists_basis_weylSummand

#check @TopComb.exists_basis_sigma
/--
info: 'TopComb.exists_basis_sigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_basis_sigma

#check @TopComb.joinedIn_fixedSet_iff
/--
info: 'TopComb.joinedIn_fixedSet_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinedIn_fixedSet_iff

#check @TopComb.exists_eq_ofPoint_of_representatives
/--
info: 'TopComb.exists_eq_ofPoint_of_representatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_ofPoint_of_representatives

#check @TopComb.ofPoint_eq_iff_orbitPathComponent
/--
info: 'TopComb.ofPoint_eq_iff_orbitPathComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofPoint_eq_iff_orbitPathComponent

#check @TopComb.bijective_ofPoint
/--
info: 'TopComb.bijective_ofPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_ofPoint

#check @TopComb.exists_lieComponentBasis
/--
info: 'TopComb.exists_lieComponentBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lieComponentBasis

#check @TopComb.lieComponentBasis
/--
info: 'TopComb.lieComponentBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lieComponentBasis

#check @TopComb.lieComponentBasis_apply
/--
info: 'TopComb.lieComponentBasis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lieComponentBasis_apply

#check @TopComb.unitCoset_mem_fixedSet
/--
info: 'TopComb.unitCoset_mem_fixedSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitCoset_mem_fixedSet

#check @TopComb.LiePlusClasses.pointClass
/--
info: 'TopComb.LiePlusClasses.pointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.pointClass

#check @TopComb.StableClassesOver.orbitPointClass_eq_pointClass
/--
info: 'TopComb.StableClassesOver.orbitPointClass_eq_pointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitPointClass_eq_pointClass

#check @TopComb.LiePlusClasses.pointClass_smul
/--
info: 'TopComb.LiePlusClasses.pointClass_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.pointClass_smul

#check @TopComb.LiePlusClasses.liePlusHom_pointClass
/--
info: 'TopComb.LiePlusClasses.liePlusHom_pointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.liePlusHom_pointClass

#check @TopComb.LiePlusClasses.pointClass_eq_zero
/--
info: 'TopComb.LiePlusClasses.pointClass_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.pointClass_eq_zero

#check @TopComb.LiePlusClasses.pointClass_eq_liePlusHom
/--
info: 'TopComb.LiePlusClasses.pointClass_eq_liePlusHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.pointClass_eq_liePlusHom

#check @TopComb.LiePlusClasses.pointClass_eq_of_joinedIn
/--
info: 'TopComb.LiePlusClasses.pointClass_eq_of_joinedIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.pointClass_eq_of_joinedIn

#check @TopComb.LiePlusClasses.pointClass_eq_of_ofPoint_eq
/--
info: 'TopComb.LiePlusClasses.pointClass_eq_of_ofPoint_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.pointClass_eq_of_ofPoint_eq

#check @TopComb.ComponentClass.lieTransferElement
/--
info: 'TopComb.ComponentClass.lieTransferElement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentClass.lieTransferElement

#check @TopComb.ComponentClass.lieTransferElement_ofPoint
/--
info: 'TopComb.ComponentClass.lieTransferElement_ofPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentClass.lieTransferElement_ofPoint

#check @TopComb.ComponentClass.lieTransferElement_mk
/--
info: 'TopComb.ComponentClass.lieTransferElement_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentClass.lieTransferElement_mk

#check @TopComb.ComponentClass.lieTransferElement_eq_zero
/--
info: 'TopComb.ComponentClass.lieTransferElement_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentClass.lieTransferElement_eq_zero

#check @TopComb.unitDegree_eq_stemDegree
/--
info: 'TopComb.unitDegree_eq_stemDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitDegree_eq_stemDegree

#check @TopComb.ofSmashZeroSphere
/--
info: 'TopComb.ofSmashZeroSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofSmashZeroSphere

#check @TopComb.ofSmashZeroSphere_apply
/--
info: 'TopComb.ofSmashZeroSphere_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofSmashZeroSphere_apply

#check @TopComb.zeroStemEquiv_stableClass_mk
/--
info: 'TopComb.zeroStemEquiv_stableClass_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroStemEquiv_stableClass_mk

#check @TopComb.IsClopenPart
/--
info: 'TopComb.IsClopenPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClopenPart

#check @TopComb.exists_isClopenPart
/--
info: 'TopComb.exists_isClopenPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isClopenPart

#check @TopComb.eq_infty_of_mk_inl_eq_base
/--
info: 'TopComb.eq_infty_of_mk_inl_eq_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_infty_of_mk_inl_eq_base

#check @TopComb.mk_inl_eq_mk_inl
/--
info: 'TopComb.mk_inl_eq_mk_inl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_inl_eq_mk_inl

#check @TopComb.IsClopenPart.unique
/--
info: 'TopComb.IsClopenPart.unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClopenPart.unique

#check @TopComb.IsClopenPart.componentDegree_eq
/--
info: 'TopComb.IsClopenPart.componentDegree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClopenPart.componentDegree_eq

#check @TopComb.lieSubalgebraOfSubgroup_eq_of_isOpen
/--
info: 'TopComb.lieSubalgebraOfSubgroup_eq_of_isOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lieSubalgebraOfSubgroup_eq_of_isOpen

#check @TopComb.LocalSection.ofIsOpen
/--
info: 'TopComb.LocalSection.ofIsOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.ofIsOpen

#check @TopComb.LocalSection.ofIsOpen_apply
/--
info: 'TopComb.LocalSection.ofIsOpen_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.ofIsOpen_apply

#check @TopComb.tangentEquivOfIsOpen
/--
info: 'TopComb.tangentEquivOfIsOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tangentEquivOfIsOpen

#check @TopComb.IsTangentLift.ofIsOpen
/--
info: 'TopComb.IsTangentLift.ofIsOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTangentLift.ofIsOpen

#check @TopComb.tangentEquivOfIsOpen_smul
/--
info: 'TopComb.tangentEquivOfIsOpen_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tangentEquivOfIsOpen_smul

#check @TopComb.IsTangentSection.ofIsOpen
/--
info: 'TopComb.IsTangentSection.ofIsOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTangentSection.ofIsOpen

#check @TopComb.orbitProduct.swap
/--
info: 'TopComb.orbitProduct.swap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitProduct.swap

#check @TopComb.resPair
/--
info: 'TopComb.resPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.resPair

#check @TopComb.pairSMul
/--
info: 'TopComb.pairSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairSMul

#check @TopComb.continuous_pairSMul
/--
info: 'TopComb.continuous_pairSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_pairSMul

#check @TopComb.pairAction
/--
info: 'TopComb.pairAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairAction

#check @TopComb.pairAction_mk
/--
info: 'TopComb.pairAction_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairAction_mk

#check @TopComb.CompactGENROver.spanPullback
/--
info: 'TopComb.CompactGENROver.spanPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENROver.spanPullback

#check @TopComb.RetractClassGroupOver.fact_prod_self
/--
info: 'TopComb.RetractClassGroupOver.fact_prod_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.fact_prod_self

#check @TopComb.RetractClassGroupOver.diagMul
/--
info: 'TopComb.RetractClassGroupOver.diagMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.diagMul

#check @TopComb.RetractClassGroupOver.diagMul_of
/--
info: 'TopComb.RetractClassGroupOver.diagMul_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.diagMul_of

#check @TopComb.RetractClassGroupOver.add_diagMul
/--
info: 'TopComb.RetractClassGroupOver.add_diagMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.add_diagMul

#check @TopComb.RetractClassGroupOver.diagMul_add
/--
info: 'TopComb.RetractClassGroupOver.diagMul_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.diagMul_add

#check @TopComb.RetractClassGroupOver.spanComp
/--
info: 'TopComb.RetractClassGroupOver.spanComp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.spanComp

#check @TopComb.RetractClassGroupOver.add_spanComp
/--
info: 'TopComb.RetractClassGroupOver.add_spanComp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.add_spanComp

#check @TopComb.RetractClassGroupOver.spanComp_add
/--
info: 'TopComb.RetractClassGroupOver.spanComp_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.spanComp_add

#check @TopComb.RetractClassGroupOver.spanComp_of
/--
info: 'TopComb.RetractClassGroupOver.spanComp_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.spanComp_of

#check @TopComb.RetractClassGroupOver.diagonal_mem_fixedSet
/--
info: 'TopComb.RetractClassGroupOver.diagonal_mem_fixedSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.diagonal_mem_fixedSet

#check @TopComb.RetractClassGroupOver.spanId
/--
info: 'TopComb.RetractClassGroupOver.spanId' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.spanId

#check @TopComb.RetractClassGroupOver.orbit_diagonal_map
/--
info: 'TopComb.RetractClassGroupOver.orbit_diagonal_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.orbit_diagonal_map

#check @TopComb.RetractClassGroupOver.spanId_spanComp
/--
info: 'TopComb.RetractClassGroupOver.spanId_spanComp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.spanId_spanComp

#check @TopComb.RetractClassGroupOver.spanComp_spanId
/--
info: 'TopComb.RetractClassGroupOver.spanComp_spanId' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.spanComp_spanId

#check @TopComb.RetractClassGroupOver.spanComp_assoc
/--
info: 'TopComb.RetractClassGroupOver.spanComp_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.spanComp_assoc

#check @TopComb.RetractSpans
/--
info: 'TopComb.RetractSpans' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans

#check @TopComb.RetractSpans.Spans
/--
info: 'TopComb.RetractSpans.Spans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.Spans

#check @TopComb.RetractSpans.comp_def
/--
info: 'TopComb.RetractSpans.comp_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.comp_def

#check @TopComb.RetractSpans.id_def
/--
info: 'TopComb.RetractSpans.id_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.id_def

#check @TopComb.CompactGENROver.inducedFibre
/--
info: 'TopComb.CompactGENROver.inducedFibre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENROver.inducedFibre

#check @TopComb.RetractClassGroupOver.spanCompLeft
/--
info: 'TopComb.RetractClassGroupOver.spanCompLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.spanCompLeft

#check @TopComb.RetractClassGroupOver.spanCompLeft_apply
/--
info: 'TopComb.RetractClassGroupOver.spanCompLeft_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.spanCompLeft_apply

#check @TopComb.RetractClassGroupOver.sliceEquiv_spanComp_orbit
/--
info: 'TopComb.RetractClassGroupOver.sliceEquiv_spanComp_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.sliceEquiv_spanComp_orbit

#check @TopComb.LiePlusClasses.lieTransfer_comp
/--
info: 'TopComb.LiePlusClasses.lieTransfer_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.lieTransfer_comp

#check @TopComb.LiePlusClasses.resHomSubgroup_comp_toLieClasses
/--
info: 'TopComb.LiePlusClasses.resHomSubgroup_comp_toLieClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.resHomSubgroup_comp_toLieClasses

#check @TopComb.LiePlusClasses.resHomSubgroup_comp_sliceEquiv
/--
info: 'TopComb.LiePlusClasses.resHomSubgroup_comp_sliceEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.resHomSubgroup_comp_sliceEquiv

#check @TopComb.LieStableOrbits
/--
info: 'TopComb.LieStableOrbits' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieStableOrbits

#check @TopComb.LieStableOrbits.StableMaps
/--
info: 'TopComb.LieStableOrbits.StableMaps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieStableOrbits.StableMaps

#check @TopComb.LieStableOrbits.comp_def
/--
info: 'TopComb.LieStableOrbits.comp_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieStableOrbits.comp_def

#check @TopComb.LieStableOrbits.add_stableComp
/--
info: 'TopComb.LieStableOrbits.add_stableComp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieStableOrbits.add_stableComp

#check @TopComb.LieStableOrbits.stableComp_add
/--
info: 'TopComb.LieStableOrbits.stableComp_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieStableOrbits.stableComp_add

#check @TopComb.RetractClassGroupOver.toLieClasses_eq_zero_iff
/--
info: 'TopComb.RetractClassGroupOver.toLieClasses_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.toLieClasses_eq_zero_iff

#check @TopComb.RetractSpans.stableMap
/--
info: 'TopComb.RetractSpans.stableMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.stableMap

#check @TopComb.RetractSpans.evaluation_stableMap
/--
info: 'TopComb.RetractSpans.evaluation_stableMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.evaluation_stableMap

#check @TopComb.RetractSpans.evaluation_injective
/--
info: 'TopComb.RetractSpans.evaluation_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.evaluation_injective

#check @TopComb.RetractSpans.hasOpenFixedComponents_cosetSpace
/--
info: 'TopComb.RetractSpans.hasOpenFixedComponents_cosetSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.hasOpenFixedComponents_cosetSpace

#check @TopComb.RetractSpans.surjective_stableMap
/--
info: 'TopComb.RetractSpans.surjective_stableMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.surjective_stableMap

#check @TopComb.RetractSpans.stableMap_spanComp
/--
info: 'TopComb.RetractSpans.stableMap_spanComp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.stableMap_spanComp

#check @TopComb.RetractSpans.stableMap_spanId
/--
info: 'TopComb.RetractSpans.stableMap_spanId' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.stableMap_spanId

#check @TopComb.RetractSpans.toStable
/--
info: 'TopComb.RetractSpans.toStable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.toStable

#check @TopComb.RetractSpans.bijective_toStable_obj
/--
info: 'TopComb.RetractSpans.bijective_toStable_obj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.bijective_toStable_obj

#check @TopComb.RetractSpans.toStable_map_eq_zero_iff
/--
info: 'TopComb.RetractSpans.toStable_map_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.toStable_map_eq_zero_iff

#check @TopComb.RetractSpans.bijective_toStable_map_of_finite
/--
info: 'TopComb.RetractSpans.bijective_toStable_map_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.bijective_toStable_map_of_finite

#check @TopComb.zeroStemEquivLie
/--
info: 'TopComb.zeroStemEquivLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroStemEquivLie

#check @TopComb.zeroStemEquivLie_stemHom
/--
info: 'TopComb.zeroStemEquivLie_stemHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroStemEquivLie_stemHom

#check @TopComb.LiePlusClasses.freeUnit
/--
info: 'TopComb.LiePlusClasses.freeUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.freeUnit

#check @TopComb.LiePlusClasses.liePlusHom_freeUnit
/--
info: 'TopComb.LiePlusClasses.liePlusHom_freeUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.liePlusHom_freeUnit

#check @TopComb.LiePlusClasses.prodPointEquiv
/--
info: 'TopComb.LiePlusClasses.prodPointEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.prodPointEquiv

#check @TopComb.LiePlusClasses.eq_zero_of_classifying
/--
info: 'TopComb.LiePlusClasses.eq_zero_of_classifying' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.eq_zero_of_classifying

#check @TopComb.LiePlusClasses.bijective_zsmul_freeUnit
/--
info: 'TopComb.LiePlusClasses.bijective_zsmul_freeUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.bijective_zsmul_freeUnit

#check @TopComb.halfSmashZeroSphereEquivLie
/--
info: 'TopComb.halfSmashZeroSphereEquivLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfSmashZeroSphereEquivLie

#check @TopComb.stemSplittingLie
/--
info: 'TopComb.stemSplittingLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemSplittingLie

#check @TopComb.stemSplittingLie_freeUnit_eq_orbitPointClass
/--
info: 'TopComb.stemSplittingLie_freeUnit_eq_orbitPointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemSplittingLie_freeUnit_eq_orbitPointClass

#check @TopComb.zeroStemEquivLie_orbitPointClass
/--
info: 'TopComb.zeroStemEquivLie_orbitPointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroStemEquivLie_orbitPointClass

#check @TopComb.stemSplittingLie_freeUnit
/--
info: 'TopComb.stemSplittingLie_freeUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemSplittingLie_freeUnit

#check @TopComb.stemSplittingLie_freeUnit_eq_stemIndexLie
/--
info: 'TopComb.stemSplittingLie_freeUnit_eq_stemIndexLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemSplittingLie_freeUnit_eq_stemIndexLie

#check @TopComb.bijective_sum_stemSplittingLie
/--
info: 'TopComb.bijective_sum_stemSplittingLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_sum_stemSplittingLie

#check @TopComb.exists_basis_of_bijective_zsmul
/--
info: 'TopComb.exists_basis_of_bijective_zsmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_basis_of_bijective_zsmul

#check @TopComb.exists_basis_stemSplittingLie
/--
info: 'TopComb.exists_basis_stemSplittingLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_basis_stemSplittingLie

#check @TopComb.OrbitTube.orbitMap_comp
/--
info: 'TopComb.OrbitTube.orbitMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.orbitMap_comp

#check @TopComb.StableClassesOver.assocClasses_repSmashMap_comp
/--
info: 'TopComb.StableClassesOver.assocClasses_repSmashMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.assocClasses_repSmashMap_comp

#check @TopComb.StableClassesOver.resHomSubgroup_comp_stableClassOver
/--
info: 'TopComb.StableClassesOver.resHomSubgroup_comp_stableClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.resHomSubgroup_comp_stableClassOver

#check @TopComb.StableClassesOver.orbitTransferLie_comp
/--
info: 'TopComb.StableClassesOver.orbitTransferLie_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitTransferLie_comp

#check @TopComb.orbitDifferential_smul
/--
info: 'TopComb.orbitDifferential_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitDifferential_smul

#check @TopComb.mem_range_orbitDifferential_smul
/--
info: 'TopComb.mem_range_orbitDifferential_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_orbitDifferential_smul

#check @TopComb.OrbitTube.orbitMap_conj
/--
info: 'TopComb.OrbitTube.orbitMap_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.orbitMap_conj

#check @TopComb.StableClassesOver.orbitPointClass_eq_of_tubes
/--
info: 'TopComb.StableClassesOver.orbitPointClass_eq_of_tubes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitPointClass_eq_of_tubes

#check @TopComb.StableClassesOver.orbitPointClass_conj
/--
info: 'TopComb.StableClassesOver.orbitPointClass_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitPointClass_conj

#check @TopComb.range_orbitDifferential_le
/--
info: 'TopComb.range_orbitDifferential_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_orbitDifferential_le

#check @TopComb.range_orbitDifferential_eq
/--
info: 'TopComb.range_orbitDifferential_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_orbitDifferential_eq

#check @TopComb.range_orbitDifferential_comp
/--
info: 'TopComb.range_orbitDifferential_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_orbitDifferential_comp

#check @TopComb.OrbitTube.orbitMap_congr
/--
info: 'TopComb.OrbitTube.orbitMap_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.orbitMap_congr

#check @TopComb.StableClassesOver.orbitTransferLie_eq
/--
info: 'TopComb.StableClassesOver.orbitTransferLie_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitTransferLie_eq

#check @TopComb.StableClassesOver.mapHom_extend_wirthmullerCompactLie_originMap
/--
info: 'TopComb.StableClassesOver.mapHom_extend_wirthmullerCompactLie_originMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.mapHom_extend_wirthmullerCompactLie_originMap

#check @TopComb.StableClassesOver.wirthmullerCompactLie_originMap
/--
info: 'TopComb.StableClassesOver.wirthmullerCompactLie_originMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.wirthmullerCompactLie_originMap

#check @TopComb.StableClassesOver.wirthmullerCompactLie_originMap_eq
/--
info: 'TopComb.StableClassesOver.wirthmullerCompactLie_originMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.wirthmullerCompactLie_originMap_eq

#check @TopComb.isOpen_subgroupOf_of_lieSubalgebra_le
/--
info: 'TopComb.isOpen_subgroupOf_of_lieSubalgebra_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_subgroupOf_of_lieSubalgebra_le

#check @TopComb.exists_fixed_tangent_ne_zero
/--
info: 'TopComb.exists_fixed_tangent_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fixed_tangent_ne_zero

#check @TopComb.originMap_homotopic_const
/--
info: 'TopComb.originMap_homotopic_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.originMap_homotopic_const

#check @TopComb.StableClassesOver.mapHom_originMap_eq_zero
/--
info: 'TopComb.StableClassesOver.mapHom_originMap_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.mapHom_originMap_eq_zero

#check @TopComb.StableClassesOver.orbitTransferLie_eq_zero
/--
info: 'TopComb.StableClassesOver.orbitTransferLie_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitTransferLie_eq_zero

#check @TopComb.StableClassesOver.orbitPointClass_eq_zero
/--
info: 'TopComb.StableClassesOver.orbitPointClass_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitPointClass_eq_zero

#check @TopComb.StableClassesOver.changeHom_congr_hom
/--
info: 'TopComb.StableClassesOver.changeHom_congr_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.changeHom_congr_hom

#check @TopComb.StableClassesOver.continuous_le_comap_inclusion
/--
info: 'TopComb.StableClassesOver.continuous_le_comap_inclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.continuous_le_comap_inclusion

#check @TopComb.LocalSection.project_extend
/--
info: 'TopComb.LocalSection.project_extend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.project_extend

#check @TopComb.StableClassesOver.mapHom_extend_wirthmullerCompactLie
/--
info: 'TopComb.StableClassesOver.mapHom_extend_wirthmullerCompactLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.mapHom_extend_wirthmullerCompactLie

#check @TopComb.prodHalfSmash
/--
info: 'TopComb.prodHalfSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodHalfSmash

#check @TopComb.isEmbedding_sumMap_val
/--
info: 'TopComb.isEmbedding_sumMap_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmbedding_sumMap_val

#check @TopComb.addBasepointFixedPoints
/--
info: 'TopComb.addBasepointFixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.addBasepointFixedPoints

#check @TopComb.addBasepointFixedPoints_symm_inl
/--
info: 'TopComb.addBasepointFixedPoints_symm_inl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.addBasepointFixedPoints_symm_inl

#check @TopComb.addBasepointFixedPoints_symm_inr
/--
info: 'TopComb.addBasepointFixedPoints_symm_inr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.addBasepointFixedPoints_symm_inr

#check @TopComb.AddBasepoint.prodPair
/--
info: 'TopComb.AddBasepoint.prodPair' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddBasepoint.prodPair

#check @TopComb.AddBasepoint.continuous_prodPair
/--
info: 'TopComb.AddBasepoint.continuous_prodPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddBasepoint.continuous_prodPair

#check @TopComb.halfSmashProd
/--
info: 'TopComb.halfSmashProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfSmashProd

#check @TopComb.halfSmashProd_comp
/--
info: 'TopComb.halfSmashProd_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfSmashProd_comp

#check @TopComb.prodHalfSmash_comp
/--
info: 'TopComb.prodHalfSmash_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodHalfSmash_comp

#check @TopComb.LiePlusClasses.prodHalfSmashEquiv
/--
info: 'TopComb.LiePlusClasses.prodHalfSmashEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.prodHalfSmashEquiv

#check @TopComb.LiePlusClasses.weylSplitting
/--
info: 'TopComb.LiePlusClasses.weylSplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.weylSplitting

#check @TopComb.LiePlusClasses.weylSummand_eq_zero
/--
info: 'TopComb.LiePlusClasses.weylSummand_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.weylSummand_eq_zero

#check @TopComb.LiePlusClasses.weylSplitting_map_unitOrbitClass
/--
info: 'TopComb.LiePlusClasses.weylSplitting_map_unitOrbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.weylSplitting_map_unitOrbitClass

#check @TopComb.LiePlusClasses.bijective_sum_weylSplitting
/--
info: 'TopComb.LiePlusClasses.bijective_sum_weylSplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiePlusClasses.bijective_sum_weylSplitting
