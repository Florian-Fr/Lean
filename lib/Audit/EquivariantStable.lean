module

import TopComb.KTheory.EquivariantStable.BottProducts
import TopComb.KTheory.EquivariantStable.CompactSpaces
import TopComb.KTheory.EquivariantStable.ComplexBottProducts
import TopComb.KTheory.EquivariantStable.DegreeSuspensions
import TopComb.KTheory.EquivariantStable.EulerClasses
import TopComb.KTheory.EquivariantStable.ScalarExtensions
import TopComb.KTheory.EquivariantStable.SelfMapCoefficients
import TopComb.KTheory.EquivariantStable.SphereSequence
import TopComb.KTheory.EquivariantStable.StableTheory
import TopComb.KTheory.EquivariantStable.StemCharacters
import TopComb.KTheory.EquivariantStable.StemOperations

/-! # Axiom audit of equivariant K-theory as a stable equivariant cohomology theory

The files in `TopComb/KTheory/EquivariantStable`: the Bott classes are multiplicative and natural
for linear isomorphisms, the stable theory of the groups `K̃_G^m(X)`, its Euler classes and the
localization theorem, the operation of the Burnside ring, and the Gysin sequence. Each
`#print axioms` is guarded to list only Lean's three standard axioms. -/

#check @TopComb.EquivariantStable.pull_congr
/--
info: 'TopComb.EquivariantStable.pull_congr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.pull_congr

#check @TopComb.EquivariantStable.pull_pull
/--
info: 'TopComb.EquivariantStable.pull_pull'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.pull_pull

#check @TopComb.EquivariantStable.pull_square
/--
info: 'TopComb.EquivariantStable.pull_square'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.pull_square

#check @TopComb.EquivariantStable.linSphereHom
/--
info: 'TopComb.EquivariantStable.linSphereHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.linSphereHom

#check @TopComb.EquivariantStable.sphereSumHom
/--
info: 'TopComb.EquivariantStable.sphereSumHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.sphereSumHom

#check @TopComb.EquivariantStable.lambda_repObj_congr
/--
info: 'TopComb.EquivariantStable.lambda_repObj_congr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.lambda_repObj_congr

#check @TopComb.EquivariantStable.lambda_repObj_sum
/--
info: 'TopComb.EquivariantStable.lambda_repObj_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.lambda_repObj_sum

#check @TopComb.EquivariantStable.scalarExtEquiv
/--
info: 'TopComb.EquivariantStable.scalarExtEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.scalarExtEquiv

#check @TopComb.EquivariantStable.pull_linSphereHom_repBottK
/--
info: 'TopComb.EquivariantStable.pull_linSphereHom_repBottK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.pull_linSphereHom_repBottK

#check @TopComb.EquivariantStable.scalarExtSum
/--
info: 'TopComb.EquivariantStable.scalarExtSum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.scalarExtSum

#check @TopComb.EquivariantStable.pull_sphereSumHom_repBottK
/--
info: 'TopComb.EquivariantStable.pull_sphereSumHom_repBottK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.pull_sphereSumHom_repBottK

#check @TopComb.EquivariantStable.compactT2
/--
info: 'TopComb.EquivariantStable.compactT2'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.compactT2

#check @TopComb.EquivariantStable.isCompactT2_sub
/--
info: 'TopComb.EquivariantStable.isCompactT2_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.isCompactT2_sub

#check @TopComb.EquivariantStable.compactT2_addBasepoint
/--
info: 'TopComb.EquivariantStable.compactT2_addBasepoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.compactT2_addBasepoint

#check @TopComb.EquivariantStable.isCompactT2_relSmash
/--
info: 'TopComb.EquivariantStable.isCompactT2_relSmash'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.isCompactT2_relSmash

#check @TopComb.EquivariantStable.compactSpace_sphere
/--
info: 'TopComb.EquivariantStable.compactSpace_sphere'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.compactSpace_sphere

#check @TopComb.EquivariantStable.t2Space_sphere
/--
info: 'TopComb.EquivariantStable.t2Space_sphere'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.t2Space_sphere

#check @TopComb.EquivariantStable.isCompactT2_sphereSmash
/--
info: 'TopComb.EquivariantStable.isCompactT2_sphereSmash'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.isCompactT2_sphereSmash

#check @TopComb.EquivariantStable.isTransferStable_compactT2
/--
info: 'TopComb.EquivariantStable.isTransferStable_compactT2'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.isTransferStable_compactT2

#check @TopComb.EquivariantStable.compactK
/--
info: 'TopComb.EquivariantStable.compactK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.compactK

#check @TopComb.EquivariantStable.pull_linSphereHom_complexBottK
/--
info: 'TopComb.EquivariantStable.pull_linSphereHom_complexBottK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.pull_linSphereHom_complexBottK

#check @TopComb.EquivariantStable.pull_sphereSumHom_complexBottK
/--
info: 'TopComb.EquivariantStable.pull_sphereSumHom_complexBottK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.pull_sphereSumHom_complexBottK

#check @TopComb.EquivariantStable.resRep
/--
info: 'TopComb.EquivariantStable.resRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.resRep

#check @TopComb.EquivariantStable.resSphereHom
/--
info: 'TopComb.EquivariantStable.resSphereHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.resSphereHom

#check @TopComb.EquivariantStable.ResModel
/--
info: 'TopComb.EquivariantStable.ResModel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.ResModel

#check @TopComb.EquivariantStable.resK_complexBottK
/--
info: 'TopComb.EquivariantStable.resK_complexBottK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.resK_complexBottK

#check @TopComb.EquivariantStable.complexProd
/--
info: 'TopComb.EquivariantStable.complexProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.complexProd

#check @TopComb.EquivariantStable.pull_prodMap_complexProd
/--
info: 'TopComb.EquivariantStable.pull_prodMap_complexProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.pull_prodMap_complexProd

#check @TopComb.EquivariantStable.complexThom_eq_iff
/--
info: 'TopComb.EquivariantStable.complexThom_eq_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.complexThom_eq_iff

#check @TopComb.EquivariantStable.complexThom_congr
/--
info: 'TopComb.EquivariantStable.complexThom_congr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.complexThom_congr

#check @TopComb.EquivariantStable.doubleQuot
/--
info: 'TopComb.EquivariantStable.doubleQuot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.doubleQuot

#check @TopComb.EquivariantStable.pull_doubleQuot_complexThom
/--
info: 'TopComb.EquivariantStable.pull_doubleQuot_complexThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.pull_doubleQuot_complexThom

#check @TopComb.EquivariantStable.eq_of_pull_doubleQuot
/--
info: 'TopComb.EquivariantStable.eq_of_pull_doubleQuot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.eq_of_pull_doubleQuot

#check @TopComb.EquivariantStable.complexThom_prod
/--
info: 'TopComb.EquivariantStable.complexThom_prod'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.complexThom_prod

#check @TopComb.EquivariantStable.rightSuspension
/--
info: 'TopComb.EquivariantStable.rightSuspension'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.rightSuspension

#check @TopComb.EquivariantStable.rightSuspensionInv
/--
info: 'TopComb.EquivariantStable.rightSuspensionInv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.rightSuspensionInv

#check @TopComb.EquivariantStable.lowerK
/--
info: 'TopComb.EquivariantStable.lowerK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.lowerK

#check @TopComb.EquivariantStable.pointedBott_natural
/--
info: 'TopComb.EquivariantStable.pointedBott_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.pointedBott_natural

#check @TopComb.EquivariantStable.raiseK
/--
info: 'TopComb.EquivariantStable.raiseK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.raiseK

#check @TopComb.EquivariantStable.complexDegreeThom
/--
info: 'TopComb.EquivariantStable.complexDegreeThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.complexDegreeThom

#check @TopComb.EquivariantStable.complexDegreeThom_congr
/--
info: 'TopComb.EquivariantStable.complexDegreeThom_congr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.complexDegreeThom_congr

#check @TopComb.EquivariantStable.modelMap
/--
info: 'TopComb.EquivariantStable.modelMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.modelMap

#check @TopComb.EquivariantStable.complexDegreeThom_eq
/--
info: 'TopComb.EquivariantStable.complexDegreeThom_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.complexDegreeThom_eq

#check @TopComb.EquivariantStable.repTwist_suspensionProd
/--
info: 'TopComb.EquivariantStable.repTwist_suspensionProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.repTwist_suspensionProd

#check @TopComb.EquivariantStable.complexDegreeThom_prod
/--
info: 'TopComb.EquivariantStable.complexDegreeThom_prod'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.complexDegreeThom_prod

#check @TopComb.EquivariantStable.complexDegreeThom_lowerK
/--
info: 'TopComb.EquivariantStable.complexDegreeThom_lowerK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.complexDegreeThom_lowerK

#check @TopComb.EquivariantStable.pointedBott_complexDegreeThom
/--
info: 'TopComb.EquivariantStable.pointedBott_complexDegreeThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.pointedBott_complexDegreeThom

#check @TopComb.EquivariantStable.complexDegreeThom_raiseK
/--
info: 'TopComb.EquivariantStable.complexDegreeThom_raiseK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.complexDegreeThom_raiseK

#check @TopComb.EquivariantStable.suspensionCone
/--
info: 'TopComb.EquivariantStable.suspensionCone'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.suspensionCone

#check @TopComb.EquivariantStable.exact_suspension_coneIncl
/--
info: 'TopComb.EquivariantStable.exact_suspension_coneIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.exact_suspension_coneIncl

#check @TopComb.EquivariantStable.eulerElement
/--
info: 'TopComb.EquivariantStable.eulerElement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.eulerElement

#check @TopComb.EquivariantStable.character_eulerElement_ne_zero
/--
info: 'TopComb.EquivariantStable.character_eulerElement_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.character_eulerElement_ne_zero

#check @TopComb.EquivariantStable.reducedKMap_zeroSection_complexDegreeThom
/--
info: 'TopComb.EquivariantStable.reducedKMap_zeroSection_complexDegreeThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.reducedKMap_zeroSection_complexDegreeThom

#check @TopComb.EquivariantStable.stableK_eulerMap_apply
/--
info: 'TopComb.EquivariantStable.stableK_eulerMap_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.stableK_eulerMap_apply

#check @TopComb.EquivariantStable.eulerElement_smul_eq_zero
/--
info: 'TopComb.EquivariantStable.eulerElement_smul_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.eulerElement_smul_eq_zero

#check @TopComb.EquivariantStable.exists_restriction_eq_eulerElement_smul
/--
info: 'TopComb.EquivariantStable.exists_restriction_eq_eulerElement_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.exists_restriction_eq_eulerElement_smul

#check @TopComb.EquivariantStable.eulerElement_smul_eq_zero_of_restriction
/--
info: 'TopComb.EquivariantStable.eulerElement_smul_eq_zero_of_restriction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.eulerElement_smul_eq_zero_of_restriction

#check @TopComb.EquivariantStable.exists_localization
/--
info: 'TopComb.EquivariantStable.exists_localization'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.exists_localization

#check @TopComb.EquivariantStable.bijective_localizedRes_compactK
/--
info: 'TopComb.EquivariantStable.bijective_localizedRes_compactK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.bijective_localizedRes_compactK

#check @TopComb.EquivariantStable.eq_zero_of_extensions
/--
info: 'TopComb.EquivariantStable.eq_zero_of_extensions'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.eq_zero_of_extensions

#check @TopComb.EquivariantStable.scalarChar
/--
info: 'TopComb.EquivariantStable.scalarChar'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.scalarChar

#check @TopComb.EquivariantStable.eq_zero_of_smul_eq
/--
info: 'TopComb.EquivariantStable.eq_zero_of_smul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.eq_zero_of_smul_eq

#check @TopComb.EquivariantStable.eq_one_of_scalarExt
/--
info: 'TopComb.EquivariantStable.eq_one_of_scalarExt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.eq_one_of_scalarExt

#check @TopComb.EquivariantStable.selfMapHom
/--
info: 'TopComb.EquivariantStable.selfMapHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.selfMapHom

#check @TopComb.EquivariantStable.pull_smul
/--
info: 'TopComb.EquivariantStable.pull_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.pull_smul

#check @TopComb.EquivariantStable.pull_infty_complexBottK
/--
info: 'TopComb.EquivariantStable.pull_infty_complexBottK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.pull_infty_complexBottK

#check @TopComb.EquivariantStable.pull_origin_complexBottK
/--
info: 'TopComb.EquivariantStable.pull_origin_complexBottK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.pull_origin_complexBottK

#check @TopComb.EquivariantStable.exists_smul_complexBottK_eq
/--
info: 'TopComb.EquivariantStable.exists_smul_complexBottK_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.exists_smul_complexBottK_eq

#check @TopComb.EquivariantStable.smul_complexBottK_injective
/--
info: 'TopComb.EquivariantStable.smul_complexBottK_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.smul_complexBottK_injective

#check @TopComb.EquivariantStable.exists_pull_selfMap_complexBottK
/--
info: 'TopComb.EquivariantStable.exists_pull_selfMap_complexBottK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.exists_pull_selfMap_complexBottK

#check @TopComb.EquivariantStable.selfMapSmash
/--
info: 'TopComb.EquivariantStable.selfMapSmash'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.selfMapSmash

#check @TopComb.EquivariantStable.reducedKMap_smash_complexThom
/--
info: 'TopComb.EquivariantStable.reducedKMap_smash_complexThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.reducedKMap_smash_complexThom

#check @TopComb.EquivariantStable.reducedKMap_smash_complexDegreeThom
/--
info: 'TopComb.EquivariantStable.reducedKMap_smash_complexDegreeThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.reducedKMap_smash_complexDegreeThom

#check @TopComb.EquivariantStable.exact_sphere_sphereBoundary
/--
info: 'TopComb.EquivariantStable.exact_sphere_sphereBoundary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.exact_sphere_sphereBoundary

#check @TopComb.EquivariantStable.exact_sphereBoundary_eulerElement
/--
info: 'TopComb.EquivariantStable.exact_sphereBoundary_eulerElement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.exact_sphereBoundary_eulerElement

#check @TopComb.EquivariantStable.exists_eq_eulerElement_smul
/--
info: 'TopComb.EquivariantStable.exists_eq_eulerElement_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.exists_eq_eulerElement_smul

#check @TopComb.EquivariantStable.halfIncl
/--
info: 'TopComb.EquivariantStable.halfIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.halfIncl

#check @TopComb.EquivariantStable.isClopenDecomposition_halfIncl
/--
info: 'TopComb.EquivariantStable.isClopenDecomposition_halfIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.isClopenDecomposition_halfIncl

#check @TopComb.EquivariantStable.sphereSnd
/--
info: 'TopComb.EquivariantStable.sphereSnd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.sphereSnd

#check @TopComb.EquivariantStable.pull_sphere_eq_zero_iff
/--
info: 'TopComb.EquivariantStable.pull_sphere_eq_zero_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.pull_sphere_eq_zero_iff

#check @TopComb.EquivariantStable.productBundleK_sphere_eq_zero_iff
/--
info: 'TopComb.EquivariantStable.productBundleK_sphere_eq_zero_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.productBundleK_sphere_eq_zero_iff

#check @TopComb.EquivariantStable.suspendedK
/--
info: 'TopComb.EquivariantStable.suspendedK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.suspendedK

#check @TopComb.EquivariantStable.degreeShift
/--
info: 'TopComb.EquivariantStable.degreeShift'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.degreeShift

#check @TopComb.EquivariantStable.degreeShift_app_comp
/--
info: 'TopComb.EquivariantStable.degreeShift_app_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.degreeShift_app_comp

#check @TopComb.EquivariantStable.lowerHom
/--
info: 'TopComb.EquivariantStable.lowerHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.lowerHom

#check @TopComb.EquivariantStable.raiseHom
/--
info: 'TopComb.EquivariantStable.raiseHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.raiseHom

#check @TopComb.EquivariantStable.thomHom
/--
info: 'TopComb.EquivariantStable.thomHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.thomHom

#check @TopComb.EquivariantStable.integralSuspension
/--
info: 'TopComb.EquivariantStable.integralSuspension'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.integralSuspension

#check @TopComb.EquivariantStable.stableK
/--
info: 'TopComb.EquivariantStable.stableK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.stableK

#check @TopComb.EquivariantStable.pull_summand_complexBottK
/--
info: 'TopComb.EquivariantStable.pull_summand_complexBottK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.pull_summand_complexBottK

#check @TopComb.EquivariantStable.isCompl_ker_range
/--
info: 'TopComb.EquivariantStable.isCompl_ker_range'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.isCompl_ker_range

#check @TopComb.EquivariantStable.fixedSpace
/--
info: 'TopComb.EquivariantStable.fixedSpace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.fixedSpace

#check @TopComb.EquivariantStable.fixedSpaceRep
/--
info: 'TopComb.EquivariantStable.fixedSpaceRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.fixedSpaceRep

#check @TopComb.EquivariantStable.movedSpaceRep
/--
info: 'TopComb.EquivariantStable.movedSpaceRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.movedSpaceRep

#check @TopComb.EquivariantStable.fixedSpaceEquiv
/--
info: 'TopComb.EquivariantStable.fixedSpaceEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.fixedSpaceEquiv

#check @TopComb.EquivariantStable.fixedSphereIncl
/--
info: 'TopComb.EquivariantStable.fixedSphereIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.fixedSphereIncl

#check @TopComb.EquivariantStable.pull_fixedSphereIncl_complexBottK
/--
info: 'TopComb.EquivariantStable.pull_fixedSphereIncl_complexBottK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.pull_fixedSphereIncl_complexBottK

#check @TopComb.EquivariantStable.character_eulerElement_movedSpaceRep
/--
info: 'TopComb.EquivariantStable.character_eulerElement_movedSpaceRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.character_eulerElement_movedSpaceRep

#check @TopComb.EquivariantStable.character_selfMap_coefficient
/--
info: 'TopComb.EquivariantStable.character_selfMap_coefficient'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.character_selfMap_coefficient

#check @TopComb.EquivariantStable.pull_selfMap_eq_linearization
/--
info: 'TopComb.EquivariantStable.pull_selfMap_eq_linearization'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.pull_selfMap_eq_linearization

#check @TopComb.EquivariantStable.burnside_smul_stableK
/--
info: 'TopComb.EquivariantStable.burnside_smul_stableK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.burnside_smul_stableK

#check @TopComb.EquivariantStable.stemIndex_smul_stableK
/--
info: 'TopComb.EquivariantStable.stemIndex_smul_stableK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.stemIndex_smul_stableK

#check @TopComb.EquivariantStable.stem_smul_stableK
/--
info: 'TopComb.EquivariantStable.stem_smul_stableK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.stem_smul_stableK

#check @TopComb.EquivariantStable.stemClass_eq_intCast
/--
info: 'TopComb.EquivariantStable.stemClass_eq_intCast'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.stemClass_eq_intCast

#check @TopComb.EquivariantStable.pull_selfMap_of_subsingleton
/--
info: 'TopComb.EquivariantStable.pull_selfMap_of_subsingleton'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.pull_selfMap_of_subsingleton
