module

import TopComb.LensSpace.SmoothStructure
import TopComb.TransformationGroups.FoundationExercises.ConjugationMaps
import TopComb.TransformationGroups.FoundationExercises.FiniteFixedSets
import TopComb.TransformationGroups.FoundationExercises.IsometryGroups
import TopComb.TransformationGroups.FoundationExercises.MappingSpaceAdjunctions
import TopComb.TransformationGroups.FoundationExercises.PointedExponential
import TopComb.TransformationGroups.FoundationExercises.QuadricSphere
import TopComb.TransformationGroups.FoundationExercises.SymmetricProductBundle

/-! The main declarations of `TopComb/TransformationGroups/FoundationExercises` and of
`TopComb/LensSpace/SmoothStructure.lean`: each `#print axioms` is guarded to list only Lean's three
standard axioms. -/

#check @TopComb.isLocalDiffeomorph_lensSpace_mk
/--
info: 'TopComb.isLocalDiffeomorph_lensSpace_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocalDiffeomorph_lensSpace_mk

#check @TopComb.maximalAtlas_lensSpace_unique
/--
info: 'TopComb.maximalAtlas_lensSpace_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.maximalAtlas_lensSpace_unique

#check @TopComb.TwistedProduct.inductionHomeomorphOfLocallyCompact
/--
info: 'TopComb.TwistedProduct.inductionHomeomorphOfLocallyCompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.inductionHomeomorphOfLocallyCompact

#check @TopComb.TwistedProduct.inductionHomeomorphOfCompactSubgroup
/--
info: 'TopComb.TwistedProduct.inductionHomeomorphOfCompactSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.inductionHomeomorphOfCompactSubgroup

#check @TopComb.TwistedProduct.hasLocalSection_of_isOpen
/--
info: 'TopComb.TwistedProduct.hasLocalSection_of_isOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.hasLocalSection_of_isOpen

#check @TopComb.TwistedProduct.inductionHomeomorphOfLocalSection
/--
info: 'TopComb.TwistedProduct.inductionHomeomorphOfLocalSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.inductionHomeomorphOfLocalSection

#check @TopComb.Coinduced.coinductionHomeomorph
/--
info: 'TopComb.Coinduced.coinductionHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinduced.coinductionHomeomorph

#check @TopComb.curryEquivariantHomeomorph
/--
info: 'TopComb.curryEquivariantHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.curryEquivariantHomeomorph

#check @TopComb.curryEquivariantHomeomorphOfLocallyCompact
/--
info: 'TopComb.curryEquivariantHomeomorphOfLocallyCompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.curryEquivariantHomeomorphOfLocallyCompact

#check @TopComb.curryHomotopyClasses
/--
info: 'TopComb.curryHomotopyClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.curryHomotopyClasses

#check @TopComb.curryHomotopyClasses_natural
/--
info: 'TopComb.curryHomotopyClasses_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.curryHomotopyClasses_natural

#check @TopComb.pointedExpEquiv
/--
info: 'TopComb.pointedExpEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedExpEquiv

#check @TopComb.pointedExpClasses
/--
info: 'TopComb.pointedExpClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedExpClasses

#check @TopComb.pointedExpClasses_natural
/--
info: 'TopComb.pointedExpClasses_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedExpClasses_natural

#check @TopComb.exists_tendsto_isometryEquiv
/--
info: 'TopComb.exists_tendsto_isometryEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tendsto_isometryEquiv

#check @TopComb.properSMul_isometryGroup
/--
info: 'TopComb.properSMul_isometryGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.properSMul_isometryGroup

#check @TopComb.properSMul_isometryGroup_of_properSpace
/--
info: 'TopComb.properSMul_isometryGroup_of_properSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.properSMul_isometryGroup_of_properSpace

#check @TopComb.locallyCompactSpace_isometryGroup
/--
info: 'TopComb.locallyCompactSpace_isometryGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.locallyCompactSpace_isometryGroup

#check @TopComb.IsLocallySmooth.exists_fixedPoints_stabilizer_eq
/--
info: 'TopComb.IsLocallySmooth.exists_fixedPoints_stabilizer_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.exists_fixedPoints_stabilizer_eq

#check @TopComb.exists_fixedPoints_stabilizer_eq_of_contMDiffConstSMul
/--
info: 'TopComb.exists_fixedPoints_stabilizer_eq_of_contMDiffConstSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fixedPoints_stabilizer_eq_of_contMDiffConstSMul

#check @TopComb.lorentzSphereMulAction
/--
info: 'TopComb.lorentzSphereMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzSphereMulAction

#check @TopComb.continuousSMul_lorentzSphere
/--
info: 'TopComb.continuousSMul_lorentzSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_lorentzSphere

#check @TopComb.poincareHomeomorph
/--
info: 'TopComb.poincareHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poincareHomeomorph

#check @TopComb.poincareBallMulAction
/--
info: 'TopComb.poincareBallMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poincareBallMulAction

#check @TopComb.continuousSMul_poincareBall
/--
info: 'TopComb.continuousSMul_poincareBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_poincareBall

#check @TopComb.poincareBall_smul_homeomorph
/--
info: 'TopComb.poincareBall_smul_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poincareBall_smul_homeomorph

#check @TopComb.poincareBall_smul_sphere
/--
info: 'TopComb.poincareBall_smul_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poincareBall_smul_sphere

#check @TopComb.poincareBall_smul_unique
/--
info: 'TopComb.poincareBall_smul_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poincareBall_smul_unique

#check @TopComb.lorentzForm_fderiv_poincareInverse
/--
info: 'TopComb.lorentzForm_fderiv_poincareInverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzForm_fderiv_poincareInverse

#check @TopComb.conformalGroup
/--
info: 'TopComb.conformalGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conformalGroup

#check @TopComb.inner_mfderiv_lorentzSphere_smul
/--
info: 'TopComb.inner_mfderiv_lorentzSphere_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_mfderiv_lorentzSphere_smul

#check @TopComb.lorentzConformalHom
/--
info: 'TopComb.lorentzConformalHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzConformalHom

#check @TopComb.lorentzConformalHom_injective
/--
info: 'TopComb.lorentzConformalHom_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzConformalHom_injective

#check @TopComb.tendsto_lorentzDilation
/--
info: 'TopComb.tendsto_lorentzDilation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tendsto_lorentzDilation

#check @TopComb.not_properSMul_conformalGroup
/--
info: 'TopComb.not_properSMul_conformalGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_properSMul_conformalGroup

#check @TopComb.isEmbedding_sphereToQuadric
/--
info: 'TopComb.isEmbedding_sphereToQuadric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmbedding_sphereToQuadric

#check @TopComb.mk_mem_range_sphereToQuadric_iff
/--
info: 'TopComb.mk_mem_range_sphereToQuadric_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_range_sphereToQuadric_iff

#check @TopComb.quadricBilin_sphereVector_eq_zero_iff
/--
info: 'TopComb.quadricBilin_sphereVector_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quadricBilin_sphereVector_eq_zero_iff

#check @TopComb.quadricMetric_sphereVector
/--
info: 'TopComb.quadricMetric_sphereVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quadricMetric_sphereVector

#check @TopComb.quadricMetric_mulVec
/--
info: 'TopComb.quadricMetric_mulVec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quadricMetric_mulVec

#check @TopComb.quadricConformalHom
/--
info: 'TopComb.quadricConformalHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quadricConformalHom

#check @TopComb.sphereToQuadric_quadricConformalHom
/--
info: 'TopComb.sphereToQuadric_quadricConformalHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereToQuadric_quadricConformalHom

#check @TopComb.exists_isotopy_of_pow_eq_one
/--
info: 'TopComb.exists_isotopy_of_pow_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isotopy_of_pow_eq_one

#check @TopComb.det_pos_of_isotopy
/--
info: 'TopComb.det_pos_of_isotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_pos_of_isotopy

#check @TopComb.alcoveTorusMap_eq_iff
/--
info: 'TopComb.alcoveTorusMap_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.alcoveTorusMap_eq_iff

#check @TopComb.det_alcoveRotation
/--
info: 'TopComb.det_alcoveRotation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_alcoveRotation

#check @TopComb.isHomeomorphicTrivialFiberBundle_symmetricProductDet_iff
/--
info: 'TopComb.isHomeomorphicTrivialFiberBundle_symmetricProductDet_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomeomorphicTrivialFiberBundle_symmetricProductDet_iff

#check @TopComb.closedMoebiusBandHomeomorph
/--
info: 'TopComb.closedMoebiusBandHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.closedMoebiusBandHomeomorph
