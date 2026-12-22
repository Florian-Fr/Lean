module

import TopComb.Algebra.CategoryModules.EIKZero
import TopComb.Algebra.CategoryModules.EIKOne
import TopComb.Algebra.CategoryModules.EIKInduction
import TopComb.Algebra.CategoryModules.EIKTensor

/-! K-groups of category modules, their EI splitting and the induction matrix. -/

#check @TopComb.EIKKind
/--
info: 'TopComb.EIKKind' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKKind

#check @TopComb.EIKKind.degreeOne
/--
info: 'TopComb.EIKKind.degreeOne' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKKind.degreeOne

#check @TopComb.EIKKind.requiresFree
/--
info: 'TopComb.EIKKind.requiresFree' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKKind.requiresFree

#check @TopComb.EIKKind.isWhitehead
/--
info: 'TopComb.EIKKind.isWhitehead' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKKind.isWhitehead

#check @TopComb.EIKKind.killsIdentity
/--
info: 'TopComb.EIKKind.killsIdentity' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKKind.killsIdentity

#check @TopComb.EIKGenerator
/--
info: 'TopComb.EIKGenerator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGenerator

#check @TopComb.EIKGenerator.signed
/--
info: 'TopComb.EIKGenerator.signed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGenerator.signed

#check @TopComb.EIKGenerator.withAut
/--
info: 'TopComb.EIKGenerator.withAut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGenerator.withAut

#check @TopComb.EIKRelation
/--
info: 'TopComb.EIKRelation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKRelation

#check @TopComb.EIKGroup
/--
info: 'TopComb.EIKGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup

#check @TopComb.categoryKZero
/--
info: 'TopComb.categoryKZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.categoryKZero

#check @TopComb.categoryFreeKZero
/--
info: 'TopComb.categoryFreeKZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.categoryFreeKZero

#check @TopComb.categoryReducedKZero
/--
info: 'TopComb.categoryReducedKZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.categoryReducedKZero

#check @TopComb.categoryKOne
/--
info: 'TopComb.categoryKOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.categoryKOne

#check @TopComb.categoryWhitehead
/--
info: 'TopComb.categoryWhitehead' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.categoryWhitehead

#check @TopComb.categoryReducedKOne
/--
info: 'TopComb.categoryReducedKOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.categoryReducedKOne

#check @TopComb.categoryReducedWhitehead
/--
info: 'TopComb.categoryReducedWhitehead' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.categoryReducedWhitehead

#check @TopComb.EIKGroup.projection
/--
info: 'TopComb.EIKGroup.projection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.projection

#check @TopComb.EIKGroup.cls
/--
info: 'TopComb.EIKGroup.cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.cls

#check @TopComb.EIKGroup.relation
/--
info: 'TopComb.EIKGroup.relation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.relation

#check @TopComb.EIKGroup.cls_iso
/--
info: 'TopComb.EIKGroup.cls_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.cls_iso

#check @TopComb.EIKGroup.cls_zero
/--
info: 'TopComb.EIKGroup.cls_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.cls_zero

#check @TopComb.EIKGroup.cls_split
/--
info: 'TopComb.EIKGroup.cls_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.cls_split

#check @TopComb.EIKGroup.cls_compose
/--
info: 'TopComb.EIKGroup.cls_compose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.cls_compose

#check @TopComb.EIKGroup.cls_identity
/--
info: 'TopComb.EIKGroup.cls_identity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.cls_identity

#check @TopComb.EIKGroup.lift
/--
info: 'TopComb.EIKGroup.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.lift

#check @TopComb.EIKGroup.lift_cls
/--
info: 'TopComb.EIKGroup.lift_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.lift_cls

#check @TopComb.EIKGroup.induction
/--
info: 'TopComb.EIKGroup.induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.induction

#check @TopComb.EIKGroup.hom_ext
/--
info: 'TopComb.EIKGroup.hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.hom_ext

#check @TopComb.EIKKind.Comparison
/--
info: 'TopComb.EIKKind.Comparison' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKKind.Comparison

#check @TopComb.EIKGenerator.reindex
/--
info: 'TopComb.EIKGenerator.reindex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGenerator.reindex

#check @TopComb.EIKGroup.cls_shortExact
/--
info: 'TopComb.EIKGroup.cls_shortExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.cls_shortExact

#check @TopComb.EIKGroup.liftReindex
/--
info: 'TopComb.EIKGroup.liftReindex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.liftReindex

#check @TopComb.EIKGroup.liftReindex_cls
/--
info: 'TopComb.EIKGroup.liftReindex_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.liftReindex_cls

#check @TopComb.EIKGroup.compare
/--
info: 'TopComb.EIKGroup.compare' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.compare

#check @TopComb.EIKGroup.compare_cls
/--
info: 'TopComb.EIKGroup.compare_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.compare_cls

#check @TopComb.EIKGroup.quotientEquiv
/--
info: 'TopComb.EIKGroup.quotientEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.quotientEquiv

#check @TopComb.EIKGroup.freeComparison
/--
info: 'TopComb.EIKGroup.freeComparison' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.freeComparison

#check @TopComb.EIKGroup.reducedComparison
/--
info: 'TopComb.EIKGroup.reducedComparison' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.reducedComparison

#check @TopComb.EIKGroup.freeToProjective
/--
info: 'TopComb.EIKGroup.freeToProjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.freeToProjective

#check @TopComb.EIKGroup.reducedKZeroEquiv
/--
info: 'TopComb.EIKGroup.reducedKZeroEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.reducedKZeroEquiv

#check @TopComb.EIKGroup.whiteheadComparison
/--
info: 'TopComb.EIKGroup.whiteheadComparison' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.whiteheadComparison

#check @TopComb.EIKGroup.signedSubgroup
/--
info: 'TopComb.EIKGroup.signedSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.signedSubgroup

#check @TopComb.EIKGroup.whiteheadEquiv
/--
info: 'TopComb.EIKGroup.whiteheadEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.whiteheadEquiv

#check @TopComb.EIKGroup.reducedOneComparison
/--
info: 'TopComb.EIKGroup.reducedOneComparison' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.reducedOneComparison

#check @TopComb.EIKGroup.reducedWhiteheadComparison
/--
info: 'TopComb.EIKGroup.reducedWhiteheadComparison' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.reducedWhiteheadComparison

#check @TopComb.EIKGroup.identitySubgroup
/--
info: 'TopComb.EIKGroup.identitySubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.identitySubgroup

#check @TopComb.EIKGroup.identitySubgroup_eq_bot
/--
info: 'TopComb.EIKGroup.identitySubgroup_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.identitySubgroup_eq_bot

#check @TopComb.EIKGroup.reducedOneEquiv
/--
info: 'TopComb.EIKGroup.reducedOneEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.reducedOneEquiv

#check @TopComb.EIKGroup.reducedWhiteheadEquiv
/--
info: 'TopComb.EIKGroup.reducedWhiteheadEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.reducedWhiteheadEquiv

#check @TopComb.IsFreeCategoryModule.biprod
/--
info: 'TopComb.IsFreeCategoryModule.biprod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFreeCategoryModule.biprod

#check @TopComb.IsFinitelyGeneratedCategoryModule.biprod
/--
info: 'TopComb.IsFinitelyGeneratedCategoryModule.biprod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFinitelyGeneratedCategoryModule.biprod

#check @TopComb.eikObjects
/--
info: 'TopComb.eikObjects' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eikObjects

#check @TopComb.EIKCategory
/--
info: 'TopComb.EIKCategory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKCategory

#check @TopComb.EIKCategory.biprodObj
/--
info: 'TopComb.EIKCategory.biprodObj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKCategory.biprodObj

#check @TopComb.EIKCategory.binaryBicone
/--
info: 'TopComb.EIKCategory.binaryBicone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKCategory.binaryBicone

#check @TopComb.EIKCategory.binaryBilimit
/--
info: 'TopComb.EIKCategory.binaryBilimit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKCategory.binaryBilimit

#check @TopComb.EIKCategory.hasBinaryBiproducts
/--
info: 'TopComb.EIKCategory.hasBinaryBiproducts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKCategory.hasBinaryBiproducts

#check @TopComb.EIKCategory.biprodIso
/--
info: 'TopComb.EIKCategory.biprodIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKCategory.biprodIso

#check @TopComb.EIKCategory.gen
/--
info: 'TopComb.EIKCategory.gen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKCategory.gen

#check @TopComb.EIKGenerator.forget
/--
info: 'TopComb.EIKGenerator.forget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGenerator.forget

#check @TopComb.EIKGroup.splitGroup
/--
info: 'TopComb.EIKGroup.splitGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.splitGroup

#check @TopComb.EIKGroup.classInvariant
/--
info: 'TopComb.EIKGroup.classInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.classInvariant

#check @TopComb.EIKGroup.fromSplit
/--
info: 'TopComb.EIKGroup.fromSplit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.fromSplit

#check @TopComb.EIKGroup.fromSplit_of
/--
info: 'TopComb.EIKGroup.fromSplit_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.fromSplit_of

#check @TopComb.EIKGroup.toSplit
/--
info: 'TopComb.EIKGroup.toSplit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.toSplit

#check @TopComb.EIKGroup.toSplit_cls
/--
info: 'TopComb.EIKGroup.toSplit_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.toSplit_cls

#check @TopComb.EIKGroup.splitEquiv
/--
info: 'TopComb.EIKGroup.splitEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.splitEquiv

#check @TopComb.EIKGenerator.ofAut
/--
info: 'TopComb.EIKGenerator.ofAut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGenerator.ofAut

#check @TopComb.KOneInvariant
/--
info: 'TopComb.KOneInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KOneInvariant

#check @TopComb.KOneInvariant.value_identity
/--
info: 'TopComb.KOneInvariant.value_identity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KOneInvariant.value_identity

#check @TopComb.KOneInvariant.lift
/--
info: 'TopComb.KOneInvariant.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KOneInvariant.lift

#check @TopComb.KOneInvariant.lift_cls
/--
info: 'TopComb.KOneInvariant.lift_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KOneInvariant.lift_cls

#check @TopComb.KOneInvariant.liftEquiv
/--
info: 'TopComb.KOneInvariant.liftEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KOneInvariant.liftEquiv

#check @TopComb.freeYoneda_free_finitelyGenerated
/--
info: 'TopComb.freeYoneda_free_finitelyGenerated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeYoneda_free_finitelyGenerated

#check @TopComb.representableKOneGen
/--
info: 'TopComb.representableKOneGen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.representableKOneGen

#check @TopComb.representableKOne_whitehead_zero
/--
info: 'TopComb.representableKOne_whitehead_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.representableKOne_whitehead_zero

#check @TopComb.PreservesRepresentableAutos
/--
info: 'TopComb.PreservesRepresentableAutos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PreservesRepresentableAutos

#check @TopComb.EIKGenerator.map
/--
info: 'TopComb.EIKGenerator.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGenerator.map

#check @TopComb.EIKGenerator.signed_map
/--
info: 'TopComb.EIKGenerator.signed_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGenerator.signed_map

#check @TopComb.EIKGroup.map_relations
/--
info: 'TopComb.EIKGroup.map_relations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.map_relations

#check @TopComb.EIKGroup.map
/--
info: 'TopComb.EIKGroup.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.map

#check @TopComb.EIKGroup.map_cls
/--
info: 'TopComb.EIKGroup.map_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.map_cls

#check @TopComb.splitting_preservesRepresentableAutos
/--
info: 'TopComb.splitting_preservesRepresentableAutos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splitting_preservesRepresentableAutos

#check @TopComb.induction_preservesRepresentableAutos
/--
info: 'TopComb.induction_preservesRepresentableAutos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.induction_preservesRepresentableAutos

#check @TopComb.EIKGenerator.pointQuotientGen
/--
info: 'TopComb.EIKGenerator.pointQuotientGen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGenerator.pointQuotientGen

#check @TopComb.EIKGroup.extension
/--
info: 'TopComb.EIKGroup.extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.extension

#check @TopComb.EIKGroup.splitAt
/--
info: 'TopComb.EIKGroup.splitAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.splitAt

#check @TopComb.EIKGroup.splitAt_extension
/--
info: 'TopComb.EIKGroup.splitAt_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.splitAt_extension

#check @TopComb.EIKGroup.splitAt_extension_other
/--
info: 'TopComb.EIKGroup.splitAt_extension_other' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.splitAt_extension_other

#check @TopComb.EIKGroup.cls_maximal
/--
info: 'TopComb.EIKGroup.cls_maximal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.cls_maximal

#check @TopComb.EIKGroup.pointSum
/--
info: 'TopComb.EIKGroup.pointSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.pointSum

#check @TopComb.EIKGroup.extensionSum
/--
info: 'TopComb.EIKGroup.extensionSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.extensionSum

#check @TopComb.EIKGroup.extensionSum_of
/--
info: 'TopComb.EIKGroup.extensionSum_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.extensionSum_of

#check @TopComb.EIKGroup.splitAt_extensionSum
/--
info: 'TopComb.EIKGroup.splitAt_extensionSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.splitAt_extensionSum

#check @TopComb.EIKGroup.extensionSum_injective
/--
info: 'TopComb.EIKGroup.extensionSum_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.extensionSum_injective

#check @TopComb.EIKGroup.cls_mem_extensionSum_range
/--
info: 'TopComb.EIKGroup.cls_mem_extensionSum_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.cls_mem_extensionSum_range

#check @TopComb.EIKGroup.extensionSum_surjective
/--
info: 'TopComb.EIKGroup.extensionSum_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.extensionSum_surjective

#check @TopComb.EIKGroup.extensionEquiv
/--
info: 'TopComb.EIKGroup.extensionEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.extensionEquiv

#check @TopComb.EIKGroup.extensionEquiv_symm_apply
/--
info: 'TopComb.EIKGroup.extensionEquiv_symm_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.extensionEquiv_symm_apply

#check @TopComb.pointFunctor
/--
info: 'TopComb.pointFunctor' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointFunctor

#check @TopComb.pointFunctorSquare
/--
info: 'TopComb.pointFunctorSquare' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointFunctorSquare

#check @TopComb.inductionAlongIso
/--
info: 'TopComb.inductionAlongIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inductionAlongIso

#check @TopComb.inductionPointIso
/--
info: 'TopComb.inductionPointIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inductionPointIso

#check @TopComb.splitInducedPointIso
/--
info: 'TopComb.splitInducedPointIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splitInducedPointIso

#check @TopComb.splitInducedPoint_zero
/--
info: 'TopComb.splitInducedPoint_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splitInducedPoint_zero

#check @TopComb.splitting_induction
/--
info: 'TopComb.splitting_induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splitting_induction

#check @TopComb.EIKGroup.inductionMap
/--
info: 'TopComb.EIKGroup.inductionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.inductionMap

#check @TopComb.EIKGroup.inductionMap_cls
/--
info: 'TopComb.EIKGroup.inductionMap_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.inductionMap_cls

#check @TopComb.EIKGroup.inductionMap_comp
/--
info: 'TopComb.EIKGroup.inductionMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.inductionMap_comp

#check @TopComb.EIKGroup.inductionMap_extension
/--
info: 'TopComb.EIKGroup.inductionMap_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.inductionMap_extension

#check @TopComb.EIKGroup.inductionMatrix
/--
info: 'TopComb.EIKGroup.inductionMatrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.inductionMatrix

#check @TopComb.EIKGroup.inductionMatrix_of
/--
info: 'TopComb.EIKGroup.inductionMatrix_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.inductionMatrix_of

#check @TopComb.EIKGroup.inductionMatrix_commutes
/--
info: 'TopComb.EIKGroup.inductionMatrix_commutes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.inductionMatrix_commutes

#check @TopComb.EIKGroup.inductionMatrix_coordinates
/--
info: 'TopComb.EIKGroup.inductionMatrix_coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.inductionMatrix_coordinates

#check @TopComb.irreducibleArrows
/--
info: 'TopComb.irreducibleArrows' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.irreducibleArrows

#check @TopComb.irreducibleOrbit
/--
info: 'TopComb.irreducibleOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.irreducibleOrbit

#check @TopComb.irreducibleIndex
/--
info: 'TopComb.irreducibleIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.irreducibleIndex

#check @TopComb.irreducibleProjection
/--
info: 'TopComb.irreducibleProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.irreducibleProjection

#check @TopComb.irreducibleProjection_single
/--
info: 'TopComb.irreducibleProjection_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.irreducibleProjection_single

#check @TopComb.irreducibleProjection_surjective
/--
info: 'TopComb.irreducibleProjection_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.irreducibleProjection_surjective

#check @TopComb.singularPart_restriction_freeYoneda
/--
info: 'TopComb.singularPart_restriction_freeYoneda' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularPart_restriction_freeYoneda

#check @TopComb.irreducibleEquiv
/--
info: 'TopComb.irreducibleEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.irreducibleEquiv

#check @TopComb.irreducibleEquiv_symm_single
/--
info: 'TopComb.irreducibleEquiv_symm_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.irreducibleEquiv_symm_single

#check @TopComb.irrPre
/--
info: 'TopComb.irrPre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.irrPre

#check @TopComb.irrPost
/--
info: 'TopComb.irrPost' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.irrPost

#check @TopComb.irreducibleModule
/--
info: 'TopComb.irreducibleModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.irreducibleModule

#check @TopComb.irreducibleBimodule
/--
info: 'TopComb.irreducibleBimodule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.irreducibleBimodule

#check @TopComb.irreducibleModuleIso
/--
info: 'TopComb.irreducibleModuleIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.irreducibleModuleIso

#check @TopComb.splittingRestrictionYonedaIso
/--
info: 'TopComb.splittingRestrictionYonedaIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splittingRestrictionYonedaIso

#check @TopComb.CatTensor.bimoduleMapRight
/--
info: 'TopComb.CatTensor.bimoduleMapRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.bimoduleMapRight

#check @TopComb.CatTensor.bimoduleMapRight_mk
/--
info: 'TopComb.CatTensor.bimoduleMapRight_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.bimoduleMapRight_mk

#check @TopComb.CatTensor.bimoduleIsoRight
/--
info: 'TopComb.CatTensor.bimoduleIsoRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.bimoduleIsoRight

#check @TopComb.CatTensor.splitMap
/--
info: 'TopComb.CatTensor.splitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.splitMap

#check @TopComb.CatTensor.splitMap_mk
/--
info: 'TopComb.CatTensor.splitMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.splitMap_mk

#check @TopComb.CatTensor.splitMap_zero
/--
info: 'TopComb.CatTensor.splitMap_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.splitMap_zero

#check @TopComb.CatTensor.splitProjection
/--
info: 'TopComb.CatTensor.splitProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.splitProjection

#check @TopComb.CatTensor.splitProjection_mk
/--
info: 'TopComb.CatTensor.splitProjection_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.splitProjection_mk

#check @TopComb.CatTensor.splitMk
/--
info: 'TopComb.CatTensor.splitMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.splitMk

#check @TopComb.CatTensor.splitBalanced
/--
info: 'TopComb.CatTensor.splitBalanced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.splitBalanced

#check @TopComb.CatTensor.splitInverse
/--
info: 'TopComb.CatTensor.splitInverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.splitInverse

#check @TopComb.CatTensor.splitInverse_mk
/--
info: 'TopComb.CatTensor.splitInverse_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.splitInverse_mk

#check @TopComb.CatTensor.splitProjection_isIso
/--
info: 'TopComb.CatTensor.splitProjection_isIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.splitProjection_isIso

#check @TopComb.CatTensor.splitIso
/--
info: 'TopComb.CatTensor.splitIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.splitIso

#check @TopComb.splittingRestrictionExtensionIso
/--
info: 'TopComb.splittingRestrictionExtensionIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splittingRestrictionExtensionIso

#check @TopComb.splitting_restriction
/--
info: 'TopComb.splitting_restriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splitting_restriction
