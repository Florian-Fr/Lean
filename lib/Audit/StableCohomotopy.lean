module

import TopComb.EquivariantHomotopy.StableCohomotopy.CohomologyTriangle
import TopComb.EquivariantHomotopy.StableCohomotopy.GradingChange
import TopComb.EquivariantHomotopy.StableCohomotopy.LocalizedAction
import TopComb.EquivariantHomotopy.StableCohomotopy.PairCohomologyMackeyStructure
import TopComb.EquivariantHomotopy.StableCohomotopy.Realification

/-! # Axiom audit of stable equivariant cohomotopy and Mackey structures for pairs

Prints the definitions and results of `EquivariantHomotopy/StableCohomotopy/` (stable equivariant
cohomotopy as a stable cohomology theory, changes of the grading, the action of stable cohomotopy
on localized groups, the exact triangle of a localization in cohomology and the Mackey functors of
pairs, after T. tom Dieck, *Transformation Groups*, Sections II.6, II.9 and III.3) and checks that
each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/StableCohomotopy.lean`.
-/

#check @TopComb.CofinalSequence.isoSwap
/--
info: 'TopComb.CofinalSequence.isoSwap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.isoSwap

#check @TopComb.CofinalSequence.isoSwap_smul
/--
info: 'TopComb.CofinalSequence.isoSwap_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.isoSwap_smul

#check @TopComb.StableCohomologyTheory.toLocalizedPiece
/--
info: 'TopComb.StableCohomologyTheory.toLocalizedPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.toLocalizedPiece

#check @TopComb.StableCohomologyTheory.localizedPieceMap
/--
info: 'TopComb.StableCohomologyTheory.localizedPieceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.localizedPieceMap

#check @TopComb.StableCohomologyTheory.coe_localizedPieceMap
/--
info: 'TopComb.StableCohomologyTheory.coe_localizedPieceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.coe_localizedPieceMap

#check @TopComb.StableCohomologyTheory.toLocalizedPiece_naturality
/--
info: 'TopComb.StableCohomologyTheory.toLocalizedPiece_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.toLocalizedPiece_naturality

#check @TopComb.StableCohomologyTheory.sphereGroup
/--
info: 'TopComb.StableCohomologyTheory.sphereGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.sphereGroup

#check @TopComb.StableCohomologyTheory.degree_succ
/--
info: 'TopComb.StableCohomologyTheory.degree_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.degree_succ

#check @TopComb.StableCohomologyTheory.gysinStep
/--
info: 'TopComb.StableCohomologyTheory.gysinStep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.gysinStep

#check @TopComb.StableCohomologyTheory.of_gysinStep
/--
info: 'TopComb.StableCohomologyTheory.of_gysinStep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.of_gysinStep

#check @TopComb.StableCohomologyTheory.gysinTransition
/--
info: 'TopComb.StableCohomologyTheory.gysinTransition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.gysinTransition

#check @TopComb.StableCohomologyTheory.gysinTransition_self
/--
info: 'TopComb.StableCohomologyTheory.gysinTransition_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.gysinTransition_self

#check @TopComb.StableCohomologyTheory.gysinTransition_succ
/--
info: 'TopComb.StableCohomologyTheory.gysinTransition_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.gysinTransition_succ

#check @TopComb.StableCohomologyTheory.directedSystem_gysinTransition
/--
info: 'TopComb.StableCohomologyTheory.directedSystem_gysinTransition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.directedSystem_gysinTransition

#check @TopComb.StableCohomologyTheory.SphereLimit
/--
info: 'TopComb.StableCohomologyTheory.SphereLimit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.SphereLimit

#check @TopComb.StableCohomologyTheory.sphereRes
/--
info: 'TopComb.StableCohomologyTheory.sphereRes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.sphereRes

#check @TopComb.StableCohomologyTheory.gysinTransition_sphereRes
/--
info: 'TopComb.StableCohomologyTheory.gysinTransition_sphereRes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.gysinTransition_sphereRes

#check @TopComb.StableCohomologyTheory.gysinBoundary_gysinTransition
/--
info: 'TopComb.StableCohomologyTheory.gysinBoundary_gysinTransition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.gysinBoundary_gysinTransition

#check @TopComb.StableCohomologyTheory.toSphereLimitAt
/--
info: 'TopComb.StableCohomologyTheory.toSphereLimitAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.toSphereLimitAt

#check @TopComb.StableCohomologyTheory.toSphereLimitAt_eulerTransition
/--
info: 'TopComb.StableCohomologyTheory.toSphereLimitAt_eulerTransition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.toSphereLimitAt_eulerTransition

#check @TopComb.StableCohomologyTheory.toSphereLimit
/--
info: 'TopComb.StableCohomologyTheory.toSphereLimit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.toSphereLimit

#check @TopComb.StableCohomologyTheory.toSphereLimit_of
/--
info: 'TopComb.StableCohomologyTheory.toSphereLimit_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.toSphereLimit_of

#check @TopComb.StableCohomologyTheory.toSphereLimit_frac
/--
info: 'TopComb.StableCohomologyTheory.toSphereLimit_frac' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.toSphereLimit_frac

#check @TopComb.StableCohomologyTheory.sphereLimitBoundary
/--
info: 'TopComb.StableCohomologyTheory.sphereLimitBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.sphereLimitBoundary

#check @TopComb.StableCohomologyTheory.sphereLimitBoundary_of
/--
info: 'TopComb.StableCohomologyTheory.sphereLimitBoundary_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.sphereLimitBoundary_of

#check @TopComb.StableCohomologyTheory.toLocalizedPiece_eq
/--
info: 'TopComb.StableCohomologyTheory.toLocalizedPiece_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.toLocalizedPiece_eq

#check @TopComb.StableCohomologyTheory.exact_toLocalizedPiece
/--
info: 'TopComb.StableCohomologyTheory.exact_toLocalizedPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.exact_toLocalizedPiece

#check @TopComb.StableCohomologyTheory.exact_toSphereLimit
/--
info: 'TopComb.StableCohomologyTheory.exact_toSphereLimit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.exact_toSphereLimit

#check @TopComb.StableCohomologyTheory.exact_sphereLimitBoundary
/--
info: 'TopComb.StableCohomologyTheory.exact_sphereLimitBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.exact_sphereLimitBoundary

#check @TopComb.StableCohomologyTheory.sphereGroupMap
/--
info: 'TopComb.StableCohomologyTheory.sphereGroupMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.sphereGroupMap

#check @TopComb.StableCohomologyTheory.gysinTransition_naturality
/--
info: 'TopComb.StableCohomologyTheory.gysinTransition_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.gysinTransition_naturality

#check @TopComb.StableCohomologyTheory.sphereLimitMapAt
/--
info: 'TopComb.StableCohomologyTheory.sphereLimitMapAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.sphereLimitMapAt

#check @TopComb.StableCohomologyTheory.sphereLimitMapAt_gysinTransition
/--
info: 'TopComb.StableCohomologyTheory.sphereLimitMapAt_gysinTransition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.sphereLimitMapAt_gysinTransition

#check @TopComb.StableCohomologyTheory.sphereLimitMap
/--
info: 'TopComb.StableCohomologyTheory.sphereLimitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.sphereLimitMap

#check @TopComb.StableCohomologyTheory.sphereLimitMap_of
/--
info: 'TopComb.StableCohomologyTheory.sphereLimitMap_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.sphereLimitMap_of

#check @TopComb.StableCohomologyTheory.toSphereLimit_naturality
/--
info: 'TopComb.StableCohomologyTheory.toSphereLimit_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.toSphereLimit_naturality

#check @TopComb.StableCohomologyTheory.sphereLimitBoundary_naturality
/--
info: 'TopComb.StableCohomologyTheory.sphereLimitBoundary_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.sphereLimitBoundary_naturality

#check @TopComb.PointedEquivariantMap.comp_inverse_eq
/--
info: 'TopComb.PointedEquivariantMap.comp_inverse_eq' depends on axioms:
[Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedEquivariantMap.comp_inverse_eq

#check @TopComb.sphereSumMap_comp_repSmashMap
/--
info: 'TopComb.sphereSumMap_comp_repSmashMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSumMap_comp_repSmashMap

#check @TopComb.StableClasses.map_sphereSumInv_shift
/--
info: 'TopComb.StableClasses.map_sphereSumInv_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.map_sphereSumInv_shift

#check @TopComb.DegreePair.pullSum
/--
info: 'TopComb.DegreePair.pullSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePair.pullSum

#check @TopComb.DegreePair.pullSum_apply
/--
info: 'TopComb.DegreePair.pullSum_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePair.pullSum_apply

#check @TopComb.DegreePair.pullSum_transition
/--
info: 'TopComb.DegreePair.pullSum_transition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePair.pullSum_transition

#check @TopComb.copairOf
/--
info: 'TopComb.copairOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.copairOf

#check @TopComb.degree_copairOf
/--
info: 'TopComb.degree_copairOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degree_copairOf

#check @TopComb.degree_copairOf_eq
/--
info: 'TopComb.degree_copairOf_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degree_copairOf_eq

#check @TopComb.degree_pullSum
/--
info: 'TopComb.degree_pullSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degree_pullSum

#check @TopComb.degree_pullSum_pullSum
/--
info: 'TopComb.degree_pullSum_pullSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degree_pullSum_pullSum

#check @TopComb.cosuspend
/--
info: 'TopComb.cosuspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosuspend

#check @TopComb.pullSum_cosuspend
/--
info: 'TopComb.pullSum_cosuspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pullSum_cosuspend

#check @TopComb.pullSum_pullSum_cosuspend
/--
info: 'TopComb.pullSum_pullSum_cosuspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pullSum_pullSum_cosuspend

#check @TopComb.transition_eq_of_pullSum
/--
info: 'TopComb.transition_eq_of_pullSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transition_eq_of_pullSum

#check @TopComb.classesComap
/--
info: 'TopComb.classesComap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classesComap

#check @TopComb.classesComap_id
/--
info: 'TopComb.classesComap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classesComap_id

#check @TopComb.classesComap_comp
/--
info: 'TopComb.classesComap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classesComap_comp

#check @TopComb.transition_classesComap
/--
info: 'TopComb.transition_classesComap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transition_classesComap

#check @TopComb.cosuspend_naturality
/--
info: 'TopComb.cosuspend_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosuspend_naturality

#check @TopComb.pullSum_classesComap
/--
info: 'TopComb.pullSum_classesComap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pullSum_classesComap

#check @TopComb.transition_eq_of_pullSum₂
/--
info: 'TopComb.transition_eq_of_pullSum₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transition_eq_of_pullSum₂

#check @TopComb.cosuspend_prod
/--
info: 'TopComb.cosuspend_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosuspend_prod

#check @TopComb.sphereSumMap_comp_twist
/--
info: 'TopComb.sphereSumMap_comp_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSumMap_comp_twist

#check @TopComb.pullSum_twist
/--
info: 'TopComb.pullSum_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pullSum_twist

#check @TopComb.cosuspend_twist
/--
info: 'TopComb.cosuspend_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosuspend_twist

#check @TopComb.cosuspend_congr
/--
info: 'TopComb.cosuspend_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosuspend_congr

#check @TopComb.codegreeFunctor
/--
info: 'TopComb.codegreeFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.codegreeFunctor

#check @TopComb.codegreeFunctor_map_apply
/--
info: 'TopComb.codegreeFunctor_map_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.codegreeFunctor_map_apply

#check @TopComb.eqToHom_codegreeFunctor_apply
/--
info: 'TopComb.eqToHom_codegreeFunctor_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eqToHom_codegreeFunctor_apply

#check @TopComb.cosuspendHom
/--
info: 'TopComb.cosuspendHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosuspendHom

#check @TopComb.isIso_cosuspendHom
/--
info: 'TopComb.isIso_cosuspendHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_cosuspendHom

#check @TopComb.cosuspendHom_naturality
/--
info: 'TopComb.cosuspendHom_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosuspendHom_naturality

#check @TopComb.cosuspendHom_prod
/--
info: 'TopComb.cosuspendHom_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosuspendHom_prod

#check @TopComb.cosuspendHom_twist
/--
info: 'TopComb.cosuspendHom_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosuspendHom_twist

#check @TopComb.cosuspendHom_congr
/--
info: 'TopComb.cosuspendHom_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosuspendHom_congr

#check @TopComb.codegreeFunctor_exact
/--
info: 'TopComb.codegreeFunctor_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.codegreeFunctor_exact

#check @TopComb.stableCohomotopyTheory
/--
info: 'TopComb.stableCohomotopyTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableCohomotopyTheory

#check @TopComb.stableCohomotopy
/--
info: 'TopComb.stableCohomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableCohomotopy

#check @TopComb.stableCohomotopyTheoryEquiv
/--
info: 'TopComb.stableCohomotopyTheoryEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableCohomotopyTheoryEquiv

#check @TopComb.stableCohomotopyTheoryEquiv_map
/--
info: 'TopComb.stableCohomotopyTheoryEquiv_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableCohomotopyTheoryEquiv_map

#check @TopComb.gradedToClasses_comap
/--
info: 'TopComb.gradedToClasses_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedToClasses_comap

#check @TopComb.degree_integerPair_neg
/--
info: 'TopComb.degree_integerPair_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degree_integerPair_neg

#check @TopComb.stableCohomotopyTheoryIntEquiv
/--
info: 'TopComb.stableCohomotopyTheoryIntEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableCohomotopyTheoryIntEquiv

#check @TopComb.stableCohomotopyTheoryIntEquiv_map
/--
info: 'TopComb.stableCohomotopyTheoryIntEquiv_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableCohomotopyTheoryIntEquiv_map

#check @TopComb.fiberFunctor
/--
info: 'TopComb.fiberFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberFunctor

#check @TopComb.fiberOf
/--
info: 'TopComb.fiberOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberOf

#check @TopComb.fiberFunctor_map_fiberOf
/--
info: 'TopComb.fiberFunctor_map_fiberOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberFunctor_map_fiberOf

#check @TopComb.fiberFunctor_hom_ext
/--
info: 'TopComb.fiberFunctor_hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberFunctor_hom_ext

#check @TopComb.fiberOf_eqToHom
/--
info: 'TopComb.fiberOf_eqToHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberOf_eqToHom

#check @TopComb.eqToHom_fiberOf
/--
info: 'TopComb.eqToHom_fiberOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eqToHom_fiberOf

#check @TopComb.fiberFunctor_exact
/--
info: 'TopComb.fiberFunctor_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberFunctor_exact

#check @TopComb.fiberShift
/--
info: 'TopComb.fiberShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberShift

#check @TopComb.fiberShift_fiberOf
/--
info: 'TopComb.fiberShift_fiberOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberShift_fiberOf

#check @TopComb.isIso_fiberShift
/--
info: 'TopComb.isIso_fiberShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_fiberShift

#check @TopComb.fiberShift_naturality
/--
info: 'TopComb.fiberShift_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberShift_naturality

#check @TopComb.fiberShift_comp
/--
info: 'TopComb.fiberShift_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberShift_comp

#check @TopComb.fiberShift_map
/--
info: 'TopComb.fiberShift_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberShift_map

#check @TopComb.fiberShift_eqToHom
/--
info: 'TopComb.fiberShift_eqToHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberShift_eqToHom

#check @TopComb.fiberShift_congr
/--
info: 'TopComb.fiberShift_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberShift_congr

#check @TopComb.fiber_shift_exists
/--
info: 'TopComb.fiber_shift_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiber_shift_exists

#check @TopComb.fiber_shift_mem
/--
info: 'TopComb.fiber_shift_mem' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiber_shift_mem

#check @TopComb.repClass_prod_degree
/--
info: 'TopComb.repClass_prod_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repClass_prod_degree

#check @TopComb.StableHomologyTheory.pushGrading
/--
info: 'TopComb.StableHomologyTheory.pushGrading' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.pushGrading

#check @TopComb.StableCohomologyTheory.pushGrading
/--
info: 'TopComb.StableCohomologyTheory.pushGrading' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.pushGrading

#check @TopComb.gradingToReal
/--
info: 'TopComb.gradingToReal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradingToReal

#check @TopComb.gradingToInt
/--
info: 'TopComb.gradingToInt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradingToInt

#check @TopComb.gradingToReal_repClass
/--
info: 'TopComb.gradingToReal_repClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradingToReal_repClass

#check @TopComb.gradingToReal_int
/--
info: 'TopComb.gradingToReal_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradingToReal_int

#check @TopComb.gradingToInt_repClass
/--
info: 'TopComb.gradingToInt_repClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradingToInt_repClass

#check @TopComb.gradingToInt_int
/--
info: 'TopComb.gradingToInt_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradingToInt_int

#check @TopComb.finrank_trivialRep
/--
info: 'TopComb.finrank_trivialRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_trivialRep

#check @TopComb.realDimension_gradingToReal
/--
info: 'TopComb.realDimension_gradingToReal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realDimension_gradingToReal

#check @TopComb.StableHomologyTheory.compareSpheres
/--
info: 'TopComb.StableHomologyTheory.compareSpheres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.compareSpheres

#check @TopComb.StableHomologyTheory.compareSpheres_naturality
/--
info: 'TopComb.StableHomologyTheory.compareSpheres_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.compareSpheres_naturality

#check @TopComb.StableCohomologyTheory.compareSpheres
/--
info: 'TopComb.StableCohomologyTheory.compareSpheres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.compareSpheres

#check @TopComb.StableCohomologyTheory.compareSpheres_naturality
/--
info: 'TopComb.StableCohomologyTheory.compareSpheres_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.compareSpheres_naturality

#check @TopComb.SphereCofibre.fstPart
/--
info: 'TopComb.SphereCofibre.fstPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.fstPart

#check @TopComb.SphereCofibre.sndPart
/--
info: 'TopComb.SphereCofibre.sndPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.sndPart

#check @TopComb.SphereCofibre.continuous_fstPart
/--
info: 'TopComb.SphereCofibre.continuous_fstPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.continuous_fstPart

#check @TopComb.SphereCofibre.continuous_sndPart
/--
info: 'TopComb.SphereCofibre.continuous_sndPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.continuous_sndPart

#check @TopComb.SphereCofibre.fstPart_apply
/--
info: 'TopComb.SphereCofibre.fstPart_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.fstPart_apply

#check @TopComb.SphereCofibre.sndPart_apply
/--
info: 'TopComb.SphereCofibre.sndPart_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.sndPart_apply

#check @TopComb.SphereCofibre.fstPart_real_smul
/--
info: 'TopComb.SphereCofibre.fstPart_real_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.fstPart_real_smul

#check @TopComb.SphereCofibre.sndPart_real_smul
/--
info: 'TopComb.SphereCofibre.sndPart_real_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.sndPart_real_smul

#check @TopComb.SphereCofibre.eq_zero_of_parts
/--
info: 'TopComb.SphereCofibre.eq_zero_of_parts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.eq_zero_of_parts

#check @TopComb.SphereCofibre.symm_smul
/--
info: 'TopComb.SphereCofibre.symm_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.symm_smul

#check @TopComb.SphereCofibre.fstPart_smul
/--
info: 'TopComb.SphereCofibre.fstPart_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.fstPart_smul

#check @TopComb.SphereCofibre.sndPart_smul
/--
info: 'TopComb.SphereCofibre.sndPart_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.sndPart_smul

#check @TopComb.SphereCofibre.exists_gauge_le
/--
info: 'TopComb.SphereCofibre.exists_gauge_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.exists_gauge_le

#check @TopComb.SphereCofibre.excess
/--
info: 'TopComb.SphereCofibre.excess' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.excess

#check @TopComb.SphereCofibre.continuous_excess
/--
info: 'TopComb.SphereCofibre.continuous_excess' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.continuous_excess

#check @TopComb.SphereCofibre.collapseFun
/--
info: 'TopComb.SphereCofibre.collapseFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.collapseFun

#check @TopComb.SphereCofibre.continuous_collapseFun
/--
info: 'TopComb.SphereCofibre.continuous_collapseFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.continuous_collapseFun

#check @TopComb.SphereCofibre.excess_smul
/--
info: 'TopComb.SphereCofibre.excess_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.excess_smul

#check @TopComb.SphereCofibre.dirElim_smul
/--
info: 'TopComb.SphereCofibre.dirElim_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.dirElim_smul

#check @TopComb.SphereCofibre.collapse
/--
info: 'TopComb.SphereCofibre.collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.collapse

#check @TopComb.SphereCofibre.collapse_pt
/--
info: 'TopComb.SphereCofibre.collapse_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.collapse_pt

#check @TopComb.SphereCofibre.collapse_naturality
/--
info: 'TopComb.SphereCofibre.collapse_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.collapse_naturality

#check @TopComb.SphereCofibre.collapse_comp_proj
/--
info: 'TopComb.SphereCofibre.collapse_comp_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.collapse_comp_proj

#check @TopComb.SphereCofibre.target
/--
info: 'TopComb.SphereCofibre.target' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.target

#check @TopComb.SphereCofibre.compressFun
/--
info: 'TopComb.SphereCofibre.compressFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.compressFun

#check @TopComb.SphereCofibre.compressFun_of_nonpos
/--
info: 'TopComb.SphereCofibre.compressFun_of_nonpos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.compressFun_of_nonpos

#check @TopComb.SphereCofibre.compressFun_of_fade
/--
info: 'TopComb.SphereCofibre.compressFun_of_fade' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.compressFun_of_fade

#check @TopComb.SphereCofibre.compressFun_of_le
/--
info: 'TopComb.SphereCofibre.compressFun_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.compressFun_of_le

#check @TopComb.SphereCofibre.compressFun_of_ge
/--
info: 'TopComb.SphereCofibre.compressFun_of_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.compressFun_of_ge

#check @TopComb.SphereCofibre.compressFun_pt
/--
info: 'TopComb.SphereCofibre.compressFun_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.compressFun_pt

#check @TopComb.SphereCofibre.compressFun_smul
/--
info: 'TopComb.SphereCofibre.compressFun_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.compressFun_smul

#check @TopComb.SphereCofibre.homotopic_of_compressFun
/--
info: 'TopComb.SphereCofibre.homotopic_of_compressFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.homotopic_of_compressFun

#check @TopComb.SphereCofibre.shrinkFun
/--
info: 'TopComb.SphereCofibre.shrinkFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.shrinkFun

#check @TopComb.SphereCofibre.continuous_shrinkFun
/--
info: 'TopComb.SphereCofibre.continuous_shrinkFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.continuous_shrinkFun

#check @TopComb.SphereCofibre.shrinkFun_smul
/--
info: 'TopComb.SphereCofibre.shrinkFun_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.shrinkFun_smul

#check @TopComb.SphereCofibre.shrink
/--
info: 'TopComb.SphereCofibre.shrink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.shrink

#check @TopComb.SphereCofibre.homotopic_shrink
/--
info: 'TopComb.SphereCofibre.homotopic_shrink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.homotopic_shrink

#check @TopComb.SphereCofibre.suspension_boundary_mk
/--
info: 'TopComb.SphereCofibre.suspension_boundary_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.suspension_boundary_mk

#check @TopComb.SphereCofibre.boundary_collapse_mk
/--
info: 'TopComb.SphereCofibre.boundary_collapse_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.boundary_collapse_mk

#check @TopComb.SphereCofibre.boundary_comp_collapse
/--
info: 'TopComb.SphereCofibre.boundary_comp_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.boundary_comp_collapse

#check @TopComb.StableCohomologyTheory.map_op_comp_apply
/--
info: 'TopComb.StableCohomologyTheory.map_op_comp_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.map_op_comp_apply

#check @TopComb.StableCohomologyTheory.map_op_id_apply
/--
info: 'TopComb.StableCohomologyTheory.map_op_id_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.map_op_id_apply

#check @TopComb.StableCohomologyTheory.map_op_congr
/--
info: 'TopComb.StableCohomologyTheory.map_op_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.map_op_congr

#check @TopComb.StableCohomologyTheory.bijective_map_op_of_homotopic
/--
info: 'TopComb.StableCohomologyTheory.bijective_map_op_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.bijective_map_op_of_homotopic

#check @TopComb.StableCohomologyTheory.map_op_apply_eq_zero
/--
info: 'TopComb.StableCohomologyTheory.map_op_apply_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.map_op_apply_eq_zero

#check @TopComb.StableCohomologyTheory.inclCone
/--
info: 'TopComb.StableCohomologyTheory.inclCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.inclCone

#check @TopComb.StableCohomologyTheory.collapseCone
/--
info: 'TopComb.StableCohomologyTheory.collapseCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.collapseCone

#check @TopComb.StableCohomologyTheory.lineMap
/--
info: 'TopComb.StableCohomologyTheory.lineMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.lineMap

#check @TopComb.StableCohomologyTheory.exact_map_cone
/--
info: 'TopComb.StableCohomologyTheory.exact_map_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.exact_map_cone

#check @TopComb.StableCohomologyTheory.exact_coneToLine
/--
info: 'TopComb.StableCohomologyTheory.exact_coneToLine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.exact_coneToLine

#check @TopComb.StableCohomologyTheory.exact_lineMap
/--
info: 'TopComb.StableCohomologyTheory.exact_lineMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.exact_lineMap

#check @TopComb.StableCohomologyTheory.lineSusp
/--
info: 'TopComb.StableCohomologyTheory.lineSusp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.lineSusp

#check @TopComb.StableCohomologyTheory.lineSusp_of
/--
info: 'TopComb.StableCohomologyTheory.lineSusp_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.lineSusp_of

#check @TopComb.StableCohomologyTheory.lineSusp_naturality
/--
info: 'TopComb.StableCohomologyTheory.lineSusp_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.lineSusp_naturality

#check @TopComb.StableCohomologyTheory.lineSusp_susp
/--
info: 'TopComb.StableCohomologyTheory.lineSusp_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.lineSusp_susp

#check @TopComb.StableCohomologyTheory.sphereObj
/--
info: 'TopComb.StableCohomologyTheory.sphereObj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.sphereObj

#check @TopComb.StableCohomologyTheory.sphereProj
/--
info: 'TopComb.StableCohomologyTheory.sphereProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.sphereProj

#check @TopComb.StableCohomologyTheory.sphereMap
/--
info: 'TopComb.StableCohomologyTheory.sphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.sphereMap

#check @TopComb.StableCohomologyTheory.boundaryHom
/--
info: 'TopComb.StableCohomologyTheory.boundaryHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.boundaryHom

#check @TopComb.StableCohomologyTheory.bijective_map_toCone
/--
info: 'TopComb.StableCohomologyTheory.bijective_map_toCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.bijective_map_toCone

#check @TopComb.StableCohomologyTheory.exact_zeroHom_sphereProj
/--
info: 'TopComb.StableCohomologyTheory.exact_zeroHom_sphereProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.exact_zeroHom_sphereProj

#check @TopComb.StableCohomologyTheory.exact_boundary_zeroHom
/--
info: 'TopComb.StableCohomologyTheory.exact_boundary_zeroHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.exact_boundary_zeroHom

#check @TopComb.StableCohomologyTheory.exact_lineMap_boundary
/--
info: 'TopComb.StableCohomologyTheory.exact_lineMap_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.exact_lineMap_boundary

#check @TopComb.StableCohomologyTheory.gysinBoundary
/--
info: 'TopComb.StableCohomologyTheory.gysinBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.gysinBoundary

#check @TopComb.StableCohomologyTheory.gysinBoundary_comp_σRep
/--
info: 'TopComb.StableCohomologyTheory.gysinBoundary_comp_σRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.gysinBoundary_comp_σRep

#check @TopComb.StableCohomologyTheory.exact_sphere_gysinBoundary
/--
info: 'TopComb.StableCohomologyTheory.exact_sphere_gysinBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.exact_sphere_gysinBoundary

#check @TopComb.StableCohomologyTheory.exact_gysinBoundary_euler
/--
info: 'TopComb.StableCohomologyTheory.exact_gysinBoundary_euler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.exact_gysinBoundary_euler

#check @TopComb.StableCohomologyTheory.exact_euler_sphere
/--
info: 'TopComb.StableCohomologyTheory.exact_euler_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.exact_euler_sphere

#check @TopComb.StableCohomologyTheory.susp_gysinBoundary
/--
info: 'TopComb.StableCohomologyTheory.susp_gysinBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.susp_gysinBoundary

#check @TopComb.StableCohomologyTheory.collapseHom
/--
info: 'TopComb.StableCohomologyTheory.collapseHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.collapseHom

#check @TopComb.StableCohomologyTheory.gysin
/--
info: 'TopComb.StableCohomologyTheory.gysin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.gysin

#check @TopComb.StableCohomologyTheory.gysin_apply
/--
info: 'TopComb.StableCohomologyTheory.gysin_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.gysin_apply

#check @TopComb.StableCohomologyTheory.gysinMap
/--
info: 'TopComb.StableCohomologyTheory.gysinMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.gysinMap

#check @TopComb.StableCohomologyTheory.gysin_of
/--
info: 'TopComb.StableCohomologyTheory.gysin_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.gysin_of

#check @TopComb.StableCohomologyTheory.gysin_naturality
/--
info: 'TopComb.StableCohomologyTheory.gysin_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.gysin_naturality

#check @TopComb.StableCohomologyTheory.gysin_sphereRes
/--
info: 'TopComb.StableCohomologyTheory.gysin_sphereRes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.gysin_sphereRes

#check @TopComb.StableCohomologyTheory.res_boundaryHom_gysin
/--
info: 'TopComb.StableCohomologyTheory.res_boundaryHom_gysin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.res_boundaryHom_gysin

#check @TopComb.StableCohomologyTheory.gysinBoundary_gysin
/--
info: 'TopComb.StableCohomologyTheory.gysinBoundary_gysin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.gysinBoundary_gysin

#check @TopComb.StableCohomologyTheory.gysinBoundary_naturality
/--
info: 'TopComb.StableCohomologyTheory.gysinBoundary_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.gysinBoundary_naturality

#check @TopComb.GradedMonoidAction.scalar
/--
info: 'TopComb.GradedMonoidAction.scalar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedMonoidAction.scalar

#check @TopComb.GradedMonoidAction.scalar_of
/--
info: 'TopComb.GradedMonoidAction.scalar_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedMonoidAction.scalar_of

#check @TopComb.GradedMonoidAction.scalar_eq_of
/--
info: 'TopComb.GradedMonoidAction.scalar_eq_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedMonoidAction.scalar_eq_of

#check @TopComb.GradedMonoidAction.pieceModule
/--
info: 'TopComb.GradedMonoidAction.pieceModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedMonoidAction.pieceModule

#check @TopComb.GradedMonoidAction.coe_piece_smul
/--
info: 'TopComb.GradedMonoidAction.coe_piece_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedMonoidAction.coe_piece_smul

#check @TopComb.SphereMap
/--
info: 'TopComb.SphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereMap

#check @TopComb.PointedGSpace.sphereMapSmash
/--
info: 'TopComb.PointedGSpace.sphereMapSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.sphereMapSmash

#check @TopComb.PointedGSpace.sphereMapSmash_mk
/--
info: 'TopComb.PointedGSpace.sphereMapSmash_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.sphereMapSmash_mk

#check @TopComb.PointedGSpace.sphereMapSmash_naturality
/--
info: 'TopComb.PointedGSpace.sphereMapSmash_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.sphereMapSmash_naturality

#check @TopComb.ComplexRep.zeroProdEquiv
/--
info: 'TopComb.ComplexRep.zeroProdEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.zeroProdEquiv

#check @TopComb.ComplexRep.zeroProdEquiv_smul
/--
info: 'TopComb.ComplexRep.zeroProdEquiv_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.zeroProdEquiv_smul

#check @TopComb.StableCohomologyTheory.sphereMapHom
/--
info: 'TopComb.StableCohomologyTheory.sphereMapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.sphereMapHom

#check @TopComb.StableCohomologyTheory.susp_bijective
/--
info: 'TopComb.StableCohomologyTheory.susp_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.susp_bijective

#check @TopComb.StableCohomologyTheory.sphereOp
/--
info: 'TopComb.StableCohomologyTheory.sphereOp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.sphereOp

#check @TopComb.StableCohomologyTheory.susp_sphereOp
/--
info: 'TopComb.StableCohomologyTheory.susp_sphereOp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.susp_sphereOp

#check @TopComb.StableCohomologyTheory.exists_sphereOp_of
/--
info: 'TopComb.StableCohomologyTheory.exists_sphereOp_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.exists_sphereOp_of

#check @TopComb.StableCohomologyTheory.sphereOp_congr
/--
info: 'TopComb.StableCohomologyTheory.sphereOp_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.sphereOp_congr

#check @TopComb.StableCohomologyTheory.sphereOp_id
/--
info: 'TopComb.StableCohomologyTheory.sphereOp_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.sphereOp_id

#check @TopComb.StableCohomologyTheory.sphereOp_comp
/--
info: 'TopComb.StableCohomologyTheory.sphereOp_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.sphereOp_comp

#check @TopComb.StableCohomologyTheory.sphereOp_naturality
/--
info: 'TopComb.StableCohomologyTheory.sphereOp_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.sphereOp_naturality

#check @TopComb.StableCohomologyTheory.susp_euler_comm
/--
info: 'TopComb.StableCohomologyTheory.susp_euler_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.susp_euler_comm

#check @TopComb.StableCohomologyTheory.sphereOp_euler
/--
info: 'TopComb.StableCohomologyTheory.sphereOp_euler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.sphereOp_euler

#check @TopComb.StableCohomologyTheory.sphereOp_op
/--
info: 'TopComb.StableCohomologyTheory.sphereOp_op' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.sphereOp_op

#check @TopComb.StableCohomologyTheory.sphereOp_eq_euler
/--
info: 'TopComb.StableCohomologyTheory.sphereOp_eq_euler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.sphereOp_eq_euler

#check @TopComb.StableCohomologyTheory.localizedSphereOp
/--
info: 'TopComb.StableCohomologyTheory.localizedSphereOp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.localizedSphereOp

#check @TopComb.StableCohomologyTheory.localizedSphereOp_frac
/--
info: 'TopComb.StableCohomologyTheory.localizedSphereOp_frac' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.localizedSphereOp_frac

#check @TopComb.StableCohomologyTheory.localizedSphereOp_naturality
/--
info: 'TopComb.StableCohomologyTheory.localizedSphereOp_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.localizedSphereOp_naturality

#check @TopComb.StableCohomologyTheory.localizedSphereOp_comp
/--
info: 'TopComb.StableCohomologyTheory.localizedSphereOp_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.localizedSphereOp_comp

#check @TopComb.StableCohomologyTheory.bijective_localizedSphereOp
/--
info: 'TopComb.StableCohomologyTheory.bijective_localizedSphereOp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.bijective_localizedSphereOp

#check @TopComb.StableCohomologyTheory.eulerMap_stem_smul
/--
info: 'TopComb.StableCohomologyTheory.eulerMap_stem_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.eulerMap_stem_smul

#check @TopComb.StableCohomologyTheory.scalar_op
/--
info: 'TopComb.StableCohomologyTheory.scalar_op' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.scalar_op

#check @TopComb.StableCohomologyTheory.localizedStemModule
/--
info: 'TopComb.StableCohomologyTheory.localizedStemModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.localizedStemModule

#check @TopComb.StableCohomologyTheory.coe_stem_smul_frac
/--
info: 'TopComb.StableCohomologyTheory.coe_stem_smul_frac' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.coe_stem_smul_frac

#check @TopComb.StableCohomologyTheory.toLocalizedPiece_stem_smul
/--
info: 'TopComb.StableCohomologyTheory.toLocalizedPiece_stem_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.toLocalizedPiece_stem_smul

#check @TopComb.StableCohomologyTheory.localizedPieceMap_stem_smul
/--
info: 'TopComb.StableCohomologyTheory.localizedPieceMap_stem_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.localizedPieceMap_stem_smul

#check @TopComb.StableCohomologyTheory.coboundaryOfPair
/--
info: 'TopComb.StableCohomologyTheory.coboundaryOfPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.coboundaryOfPair

#check @TopComb.StableCohomologyTheory.coboundaryOfPair_transformation
/--
info: 'TopComb.StableCohomologyTheory.coboundaryOfPair_transformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.coboundaryOfPair_transformation

#check @TopComb.StableCohomologyTheory.smashSet_coboundaryOfPair
/--
info: 'TopComb.StableCohomologyTheory.smashSet_coboundaryOfPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.smashSet_coboundaryOfPair

#check @TopComb.StableCohomologyTheory.MackeyStructure.pairGroupIso
/--
info: 'TopComb.StableCohomologyTheory.MackeyStructure.pairGroupIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.MackeyStructure.pairGroupIso

#check @TopComb.StableCohomologyTheory.MackeyStructure.pairSubGroupIso
/--
info: 'TopComb.StableCohomologyTheory.MackeyStructure.pairSubGroupIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.MackeyStructure.pairSubGroupIso

#check @TopComb.StableCohomologyTheory.MackeyStructure.pairTransfer
/--
info: 'TopComb.StableCohomologyTheory.MackeyStructure.pairTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.MackeyStructure.pairTransfer

#check @TopComb.StableCohomologyTheory.MackeyStructure.pairSubTransfer
/--
info: 'TopComb.StableCohomologyTheory.MackeyStructure.pairSubTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.MackeyStructure.pairSubTransfer

#check @TopComb.StableCohomologyTheory.MackeyStructure.pairTransfer_naturality
/--
info: 'TopComb.StableCohomologyTheory.MackeyStructure.pairTransfer_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.MackeyStructure.pairTransfer_naturality

#check @TopComb.StableCohomologyTheory.MackeyStructure.pairTransfer_coboundary
/--
info: 'TopComb.StableCohomologyTheory.MackeyStructure.pairTransfer_coboundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.MackeyStructure.pairTransfer_coboundary

#check @TopComb.StableCohomologyTheory.MackeyStructure.pairMackeyFunctor
/--
info: 'TopComb.StableCohomologyTheory.MackeyStructure.pairMackeyFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.MackeyStructure.pairMackeyFunctor

#check @TopComb.StableCohomologyTheory.MackeyStructure.pairMackeyFunctor_pull
/--
info: 'TopComb.StableCohomologyTheory.MackeyStructure.pairMackeyFunctor_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.MackeyStructure.pairMackeyFunctor_pull

#check @TopComb.StableCohomologyTheory.MackeyStructure.pairMackeyFunctor_push
/--
info: 'TopComb.StableCohomologyTheory.MackeyStructure.pairMackeyFunctor_push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.MackeyStructure.pairMackeyFunctor_push

#check @TopComb.StableCohomologyTheory.bijective_wedge_smashSet
/--
info: 'TopComb.StableCohomologyTheory.bijective_wedge_smashSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.bijective_wedge_smashSet

#check @TopComb.MackeyFunctor.transport
/--
info: 'TopComb.MackeyFunctor.transport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.transport

#check @TopComb.comp_inv_comp_eq
/--
info: 'TopComb.comp_inv_comp_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.comp_inv_comp_eq

#check @TopComb.conj_comp_eq
/--
info: 'TopComb.conj_comp_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conj_comp_eq

#check @TopComb.GTopPair.IsPairIn
/--
info: 'TopComb.GTopPair.IsPairIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.IsPairIn

#check @TopComb.GTopPair.IsPairIn.sub
/--
info: 'TopComb.GTopPair.IsPairIn.sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.IsPairIn.sub

#check @TopComb.GTopPair.IsPairIn.space
/--
info: 'TopComb.GTopPair.IsPairIn.space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.IsPairIn.space

#check @TopComb.pairObj
/--
info: 'TopComb.pairObj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairObj

#check @TopComb.pairSubObj
/--
info: 'TopComb.pairSubObj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairSubObj

#check @TopComb.pairObjMap
/--
info: 'TopComb.pairObjMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairObjMap

#check @TopComb.pairCollapse
/--
info: 'TopComb.pairCollapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairCollapse

#check @TopComb.GTopPair.IsPairIn.setProd
/--
info: 'TopComb.GTopPair.IsPairIn.setProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.IsPairIn.setProd

#check @TopComb.pairIso
/--
info: 'TopComb.pairIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairIso

#check @TopComb.pairSubIso
/--
info: 'TopComb.pairSubIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairSubIso

#check @TopComb.StableHomologyTheory.boundaryOfPair
/--
info: 'TopComb.StableHomologyTheory.boundaryOfPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.boundaryOfPair

#check @TopComb.StableHomologyTheory.boundaryOfPair_transformation
/--
info: 'TopComb.StableHomologyTheory.boundaryOfPair_transformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.boundaryOfPair_transformation

#check @TopComb.StableHomologyTheory.smashSet_boundaryOfPair
/--
info: 'TopComb.StableHomologyTheory.smashSet_boundaryOfPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.smashSet_boundaryOfPair

#check @TopComb.StableHomologyTheory.MackeyStructure.pairTransfer
/--
info: 'TopComb.StableHomologyTheory.MackeyStructure.pairTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.MackeyStructure.pairTransfer

#check @TopComb.StableHomologyTheory.MackeyStructure.pairSubTransfer
/--
info: 'TopComb.StableHomologyTheory.MackeyStructure.pairSubTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.MackeyStructure.pairSubTransfer

#check @TopComb.StableHomologyTheory.MackeyStructure.pairTransfer_naturality
/--
info: 'TopComb.StableHomologyTheory.MackeyStructure.pairTransfer_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.MackeyStructure.pairTransfer_naturality

#check @TopComb.StableHomologyTheory.MackeyStructure.pairTransfer_boundary
/--
info: 'TopComb.StableHomologyTheory.MackeyStructure.pairTransfer_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.MackeyStructure.pairTransfer_boundary

#check @TopComb.StableHomologyTheory.MackeyStructure.pairMackeyFunctor
/--
info: 'TopComb.StableHomologyTheory.MackeyStructure.pairMackeyFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.MackeyStructure.pairMackeyFunctor

#check @TopComb.StableHomologyTheory.MackeyStructure.pairMackeyFunctor_push
/--
info: 'TopComb.StableHomologyTheory.MackeyStructure.pairMackeyFunctor_push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.MackeyStructure.pairMackeyFunctor_push

#check @TopComb.StableHomologyTheory.MackeyStructure.pairMackeyFunctor_pull
/--
info: 'TopComb.StableHomologyTheory.MackeyStructure.pairMackeyFunctor_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.MackeyStructure.pairMackeyFunctor_pull

#check @TopComb.StableHomologyTheory.isAdditive_smashSet
/--
info: 'TopComb.StableHomologyTheory.isAdditive_smashSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.isAdditive_smashSet

#check @TopComb.trace_restrictScalars_real
/--
info: 'TopComb.trace_restrictScalars_real' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_restrictScalars_real

#check @TopComb.realifyRep
/--
info: 'TopComb.realifyRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realifyRep

#check @TopComb.character_realifyRep
/--
info: 'TopComb.character_realifyRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.character_realifyRep

#check @TopComb.realification
/--
info: 'TopComb.realification' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realification

#check @TopComb.realification_of
/--
info: 'TopComb.realification_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realification_of

#check @TopComb.realClass
/--
info: 'TopComb.realClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realClass

#check @TopComb.realification_repClass
/--
info: 'TopComb.realification_repClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realification_repClass

#check @TopComb.realDimension
/--
info: 'TopComb.realDimension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realDimension

#check @TopComb.realDimension_realClass
/--
info: 'TopComb.realDimension_realClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realDimension_realClass

#check @TopComb.realification_dimension
/--
info: 'TopComb.realification_dimension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realification_dimension

#check @TopComb.SetSmash.continuous_plus_mk
/--
info: 'TopComb.SetSmash.continuous_plus_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.continuous_plus_mk

#check @TopComb.SetSmash.plusInv
/--
info: 'TopComb.SetSmash.plusInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.plusInv

#check @TopComb.SetSmash.plusIso
/--
info: 'TopComb.SetSmash.plusIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.plusIso

#check @TopComb.SetSmash.wedgeFun
/--
info: 'TopComb.SetSmash.wedgeFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.wedgeFun

#check @TopComb.SetSmash.wedgeIso
/--
info: 'TopComb.SetSmash.wedgeIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.wedgeIso

#check @TopComb.SetSmash.wedgeIncl_comp_wedgeIso
/--
info: 'TopComb.SetSmash.wedgeIncl_comp_wedgeIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.wedgeIncl_comp_wedgeIso

#check @TopComb.GTopPair.setProd
/--
info: 'TopComb.GTopPair.setProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.setProd

#check @TopComb.GTopPair.setProdMap
/--
info: 'TopComb.GTopPair.setProdMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.setProdMap

#check @TopComb.GTopPair.setProdPush
/--
info: 'TopComb.GTopPair.setProdPush' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.setProdPush

#check @TopComb.GTopPair.subIso
/--
info: 'TopComb.GTopPair.subIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.subIso

#check @TopComb.GTopPair.spaceIso
/--
info: 'TopComb.GTopPair.spaceIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.spaceIso

#check @TopComb.GTopPair.subIso_comp
/--
info: 'TopComb.GTopPair.subIso_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.subIso_comp

#check @TopComb.GTopPair.subIso_inv_comp
/--
info: 'TopComb.GTopPair.subIso_inv_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.subIso_inv_comp

#check @TopComb.GTopPair.coneIso
/--
info: 'TopComb.GTopPair.coneIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.coneIso

#check @TopComb.GTopPair.coneIso_naturality
/--
info: 'TopComb.GTopPair.coneIso_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.coneIso_naturality

#check @TopComb.GTopPair.coneIso_push
/--
info: 'TopComb.GTopPair.coneIso_push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.coneIso_push

#check @TopComb.GTopPair.coneIso_comp_coneToLine
/--
info: 'TopComb.GTopPair.coneIso_comp_coneToLine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.coneIso_comp_coneToLine

#check @TopComb.SphereCofibre.half
/--
info: 'TopComb.SphereCofibre.half' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.half

#check @TopComb.SphereCofibre.proj
/--
info: 'TopComb.SphereCofibre.proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.proj

#check @TopComb.SphereCofibre.pt
/--
info: 'TopComb.SphereCofibre.pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.pt

#check @TopComb.SphereCofibre.pt_base
/--
info: 'TopComb.SphereCofibre.pt_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.pt_base

#check @TopComb.SphereCofibre.smul_pt
/--
info: 'TopComb.SphereCofibre.smul_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.smul_pt

#check @TopComb.SphereCofibre.continuous_pt
/--
info: 'TopComb.SphereCofibre.continuous_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.continuous_pt

#check @TopComb.SphereCofibre.continuous_smash_mk
/--
info: 'TopComb.SphereCofibre.continuous_smash_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.continuous_smash_mk

#check @TopComb.SphereCofibre.fade
/--
info: 'TopComb.SphereCofibre.fade' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.fade

#check @TopComb.SphereCofibre.continuous_fade
/--
info: 'TopComb.SphereCofibre.continuous_fade' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.continuous_fade

#check @TopComb.SphereCofibre.fade_of_le
/--
info: 'TopComb.SphereCofibre.fade_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.fade_of_le

#check @TopComb.SphereCofibre.fade_of_ge
/--
info: 'TopComb.SphereCofibre.fade_of_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.fade_of_ge

#check @TopComb.SphereCofibre.fade_pos
/--
info: 'TopComb.SphereCofibre.fade_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.fade_pos

#check @TopComb.SphereCofibre.toConeFun
/--
info: 'TopComb.SphereCofibre.toConeFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.toConeFun

#check @TopComb.SphereCofibre.toConeFun_infty
/--
info: 'TopComb.SphereCofibre.toConeFun_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.toConeFun_infty

#check @TopComb.SphereCofibre.toConeFun_coe
/--
info: 'TopComb.SphereCofibre.toConeFun_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.toConeFun_coe

#check @TopComb.SphereCofibre.toConeFun_of_le
/--
info: 'TopComb.SphereCofibre.toConeFun_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.toConeFun_of_le

#check @TopComb.SphereCofibre.toConeFun_of_ge
/--
info: 'TopComb.SphereCofibre.toConeFun_of_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.toConeFun_of_ge

#check @TopComb.SphereCofibre.continuous_toConeFun
/--
info: 'TopComb.SphereCofibre.continuous_toConeFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.continuous_toConeFun

#check @TopComb.SphereCofibre.toConeFun_smul
/--
info: 'TopComb.SphereCofibre.toConeFun_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.toConeFun_smul

#check @TopComb.SphereCofibre.toConeFun_pt
/--
info: 'TopComb.SphereCofibre.toConeFun_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.toConeFun_pt

#check @TopComb.SphereCofibre.toCone
/--
info: 'TopComb.SphereCofibre.toCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.toCone

#check @TopComb.SphereCofibre.toCone_mk
/--
info: 'TopComb.SphereCofibre.toCone_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.toCone_mk

#check @TopComb.SphereCofibre.zeroSection_comp_toCone
/--
info: 'TopComb.SphereCofibre.zeroSection_comp_toCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.zeroSection_comp_toCone

#check @TopComb.SphereCofibre.slice
/--
info: 'TopComb.SphereCofibre.slice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.slice

#check @TopComb.SphereCofibre.slice_pt
/--
info: 'TopComb.SphereCofibre.slice_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.slice_pt

#check @TopComb.SphereCofibre.continuous_slice
/--
info: 'TopComb.SphereCofibre.continuous_slice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.continuous_slice

#check @TopComb.SphereCofibre.slice_zero
/--
info: 'TopComb.SphereCofibre.slice_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.slice_zero

#check @TopComb.SphereCofibre.slice_one
/--
info: 'TopComb.SphereCofibre.slice_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.slice_one

#check @TopComb.SphereCofibre.slice_base
/--
info: 'TopComb.SphereCofibre.slice_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.slice_base

#check @TopComb.SphereCofibre.continuous_slice_swap
/--
info: 'TopComb.SphereCofibre.continuous_slice_swap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.continuous_slice_swap

#check @TopComb.SphereCofibre.ofCone
/--
info: 'TopComb.SphereCofibre.ofCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.ofCone

#check @TopComb.SphereCofibre.ofCone_conePoint
/--
info: 'TopComb.SphereCofibre.ofCone_conePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.ofCone_conePoint

#check @TopComb.SphereCofibre.coneIncl_comp_ofCone
/--
info: 'TopComb.SphereCofibre.coneIncl_comp_ofCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.coneIncl_comp_ofCone

#check @TopComb.SphereCofibre.factor
/--
info: 'TopComb.SphereCofibre.factor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.factor

#check @TopComb.SphereCofibre.denom
/--
info: 'TopComb.SphereCofibre.denom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.denom

#check @TopComb.SphereCofibre.le_factor
/--
info: 'TopComb.SphereCofibre.le_factor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.le_factor

#check @TopComb.SphereCofibre.continuous_factor
/--
info: 'TopComb.SphereCofibre.continuous_factor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.continuous_factor

#check @TopComb.SphereCofibre.continuous_denom
/--
info: 'TopComb.SphereCofibre.continuous_denom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.continuous_denom

#check @TopComb.SphereCofibre.radial
/--
info: 'TopComb.SphereCofibre.radial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.radial

#check @TopComb.SphereCofibre.radial_coe
/--
info: 'TopComb.SphereCofibre.radial_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.radial_coe

#check @TopComb.SphereCofibre.denom_nonpos
/--
info: 'TopComb.SphereCofibre.denom_nonpos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.denom_nonpos

#check @TopComb.SphereCofibre.continuous_radial
/--
info: 'TopComb.SphereCofibre.continuous_radial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.continuous_radial

#check @TopComb.SphereCofibre.radial_smul
/--
info: 'TopComb.SphereCofibre.radial_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.radial_smul

#check @TopComb.SphereCofibre.toCone_comp_ofCone
/--
info: 'TopComb.SphereCofibre.toCone_comp_ofCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.toCone_comp_ofCone

#check @TopComb.SphereCofibre.reparam
/--
info: 'TopComb.SphereCofibre.reparam' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.reparam

#check @TopComb.SphereCofibre.continuous_reparam
/--
info: 'TopComb.SphereCofibre.continuous_reparam' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.continuous_reparam

#check @TopComb.SphereCofibre.reparam_zero
/--
info: 'TopComb.SphereCofibre.reparam_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.reparam_zero

#check @TopComb.SphereCofibre.reparam_one
/--
info: 'TopComb.SphereCofibre.reparam_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.reparam_one

#check @TopComb.SphereCofibre.fade_eq_reparam
/--
info: 'TopComb.SphereCofibre.fade_eq_reparam' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.fade_eq_reparam

#check @TopComb.SphereCofibre.mix
/--
info: 'TopComb.SphereCofibre.mix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.mix

#check @TopComb.SphereCofibre.continuous_mix
/--
info: 'TopComb.SphereCofibre.continuous_mix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.continuous_mix

#check @TopComb.SphereCofibre.ofCone_comp_toCone
/--
info: 'TopComb.SphereCofibre.ofCone_comp_toCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.ofCone_comp_toCone

#check @TopComb.SphereCofibre.boundary
/--
info: 'TopComb.SphereCofibre.boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.boundary

#check @TopComb.SphereCofibre.boundary_mk
/--
info: 'TopComb.SphereCofibre.boundary_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.boundary_mk

#check @TopComb.SphereCofibre.toCone_naturality
/--
info: 'TopComb.SphereCofibre.toCone_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.toCone_naturality

#check @TopComb.SphereCofibre.boundary_naturality
/--
info: 'TopComb.SphereCofibre.boundary_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCofibre.boundary_naturality

#check @TopComb.ComplexRep.Sphere
/--
info: 'TopComb.ComplexRep.Sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Sphere

#check @TopComb.ComplexRep.instTopologicalSpaceSphere
/--
info: 'TopComb.ComplexRep.instTopologicalSpaceSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.instTopologicalSpaceSphere

#check @TopComb.ComplexRep.Sphere.vec
/--
info: 'TopComb.ComplexRep.Sphere.vec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Sphere.vec

#check @TopComb.ComplexRep.Sphere.gauge_vec
/--
info: 'TopComb.ComplexRep.Sphere.gauge_vec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Sphere.gauge_vec

#check @TopComb.ComplexRep.Sphere.ext
/--
info: 'TopComb.ComplexRep.Sphere.ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Sphere.ext

#check @TopComb.ComplexRep.Sphere.continuous_vec
/--
info: 'TopComb.ComplexRep.Sphere.continuous_vec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Sphere.continuous_vec

#check @TopComb.ComplexRep.instMulActionSphere
/--
info: 'TopComb.ComplexRep.instMulActionSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.instMulActionSphere

#check @TopComb.ComplexRep.Sphere.vec_smul
/--
info: 'TopComb.ComplexRep.Sphere.vec_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Sphere.vec_smul

#check @TopComb.ComplexRep.Sphere.continuous_iff
/--
info: 'TopComb.ComplexRep.Sphere.continuous_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Sphere.continuous_iff

#check @TopComb.ComplexRep.instContinuousSMulSphereOfDiscreteTopology
/--
info: 'TopComb.ComplexRep.instContinuousSMulSphereOfDiscreteTopology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.instContinuousSMulSphereOfDiscreteTopology

#check @TopComb.ComplexRep.gauge_pos
/--
info: 'TopComb.ComplexRep.gauge_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.gauge_pos

#check @TopComb.ComplexRep.Sphere.vec_ne_zero
/--
info: 'TopComb.ComplexRep.Sphere.vec_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Sphere.vec_ne_zero

#check @TopComb.ComplexRep.dir
/--
info: 'TopComb.ComplexRep.dir' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.dir

#check @TopComb.ComplexRep.vec_dir
/--
info: 'TopComb.ComplexRep.vec_dir' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.vec_dir

#check @TopComb.ComplexRep.dir_real_smul
/--
info: 'TopComb.ComplexRep.dir_real_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.dir_real_smul

#check @TopComb.ComplexRep.dir_smul
/--
info: 'TopComb.ComplexRep.dir_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.dir_smul

#check @TopComb.ComplexRep.dir_vec
/--
info: 'TopComb.ComplexRep.dir_vec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.dir_vec

#check @TopComb.ComplexRep.dir_congr
/--
info: 'TopComb.ComplexRep.dir_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.dir_congr

#check @TopComb.ComplexRep.dirElim
/--
info: 'TopComb.ComplexRep.dirElim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.dirElim

#check @TopComb.ComplexRep.dirElim_of_ne
/--
info: 'TopComb.ComplexRep.dirElim_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.dirElim_of_ne

#check @TopComb.ComplexRep.dirElim_zero
/--
info: 'TopComb.ComplexRep.dirElim_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.dirElim_zero

#check @TopComb.ComplexRep.dirElim_of_eq_zero
/--
info: 'TopComb.ComplexRep.dirElim_of_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.dirElim_of_eq_zero

#check @TopComb.ComplexRep.dirElim_real_smul
/--
info: 'TopComb.ComplexRep.dirElim_real_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.dirElim_real_smul

#check @TopComb.ComplexRep.dirElim_eq
/--
info: 'TopComb.ComplexRep.dirElim_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.dirElim_eq

#check @TopComb.ComplexRep.apply_dirElim
/--
info: 'TopComb.ComplexRep.apply_dirElim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.apply_dirElim

#check @TopComb.ComplexRep.continuous_dirElim
/--
info: 'TopComb.ComplexRep.continuous_dirElim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.continuous_dirElim

#check @TopComb.ComplexRep.homog
/--
info: 'TopComb.ComplexRep.homog' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.homog

#check @TopComb.ComplexRep.homog_of_pos
/--
info: 'TopComb.ComplexRep.homog_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.homog_of_pos

#check @TopComb.ComplexRep.homog_of_nonpos
/--
info: 'TopComb.ComplexRep.homog_of_nonpos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.homog_of_nonpos

#check @TopComb.ComplexRep.homog_one
/--
info: 'TopComb.ComplexRep.homog_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.homog_one

#check @TopComb.ComplexRep.homog_smul
/--
info: 'TopComb.ComplexRep.homog_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.homog_smul

#check @TopComb.ComplexRep.homog_real_smul
/--
info: 'TopComb.ComplexRep.homog_real_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.homog_real_smul

#check @TopComb.ComplexRep.tendsto_infty_of_gauge
/--
info: 'TopComb.ComplexRep.tendsto_infty_of_gauge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.tendsto_infty_of_gauge

#check @TopComb.ComplexRep.lt_gauge_of_homog_eq
/--
info: 'TopComb.ComplexRep.lt_gauge_of_homog_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.lt_gauge_of_homog_eq

#check @TopComb.ComplexRep.continuous_homog
/--
info: 'TopComb.ComplexRep.continuous_homog' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.continuous_homog

#check @TopComb.ComplexRep.continuous_onePoint_prod
/--
info: 'TopComb.ComplexRep.continuous_onePoint_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.continuous_onePoint_prod

#check @TopComb.ComplexRep.eventually_infty_prod
/--
info: 'TopComb.ComplexRep.eventually_infty_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.eventually_infty_prod

#check @TopComb.ComplexRep.continuous_homog_extend
/--
info: 'TopComb.ComplexRep.continuous_homog_extend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.continuous_homog_extend

#check @TopComb.ComplexRep.continuous_extend_const
/--
info: 'TopComb.ComplexRep.continuous_extend_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.continuous_extend_const
