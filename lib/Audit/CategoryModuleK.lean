module

import TopComb.Algebra.CategoryModuleK.CokernelSplitting
import TopComb.Algebra.CategoryModuleK.FrameMatrix
import TopComb.Algebra.CategoryModuleK.GroupRingModules
import TopComb.Algebra.CategoryModuleK.IrreducibleChange
import TopComb.Algebra.CategoryModuleK.OneObjectKOne
import TopComb.Algebra.CategoryModuleK.OneObjectKZero
import TopComb.Algebra.CategoryModuleK.StableLinearGroup
import TopComb.Algebra.CategoryModuleK.Unreduced
import TopComb.Algebra.CategoryModuleK.UnreducedFunctor
import TopComb.Algebra.CategoryModuleK.UnreducedPairing

/-! Axiom audit for the groups `K₁` and `Wh` of modules over a category with the printed relations of
tom Dieck, *Transformation Groups*, Chapter I, Section 11, their pairings, and the comparison with
the `K`-groups of rings. -/

#check @TopComb.UnreducedKGroup.existsUnique_hom
/--
info: 'TopComb.UnreducedKGroup.existsUnique_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.existsUnique_hom

#check @TopComb.UnreducedKGroup.cls_compose
/--
info: 'TopComb.UnreducedKGroup.cls_compose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.cls_compose

#check @TopComb.UnreducedKGroup.cls_exact
/--
info: 'TopComb.UnreducedKGroup.cls_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.cls_exact

#check @TopComb.UnreducedKGroup.cls_signed
/--
info: 'TopComb.UnreducedKGroup.cls_signed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.cls_signed

#check @TopComb.UnreducedKGroup.prodReduced
/--
info: 'TopComb.UnreducedKGroup.prodReduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.prodReduced

#check @TopComb.UnreducedKGroup.ext_prodReduced
/--
info: 'TopComb.UnreducedKGroup.ext_prodReduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.ext_prodReduced

#check @TopComb.UnreducedKGroup.identityClasses_eq_range
/--
info: 'TopComb.UnreducedKGroup.identityClasses_eq_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.identityClasses_eq_range

#check @TopComb.UnreducedKGroup.reducedQuotientEquiv
/--
info: 'TopComb.UnreducedKGroup.reducedQuotientEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.reducedQuotientEquiv

#check @TopComb.UnreducedKGroup.reducedQuotientEquiv_mk
/--
info: 'TopComb.UnreducedKGroup.reducedQuotientEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.reducedQuotientEquiv_mk

#check @TopComb.UnreducedKGroup.signedQuotientEquiv
/--
info: 'TopComb.UnreducedKGroup.signedQuotientEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.signedQuotientEquiv

#check @TopComb.UnreducedKGroup.signedQuotientEquiv_mk
/--
info: 'TopComb.UnreducedKGroup.signedQuotientEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.signedQuotientEquiv_mk

#check @TopComb.UnreducedKGroup.map_cls
/--
info: 'TopComb.UnreducedKGroup.map_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.map_cls

#check @TopComb.UnreducedKGroup.splitAt_extension
/--
info: 'TopComb.UnreducedKGroup.splitAt_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.splitAt_extension

#check @TopComb.UnreducedKGroup.splitAt_extension_other
/--
info: 'TopComb.UnreducedKGroup.splitAt_extension_other' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.splitAt_extension_other

#check @TopComb.UnreducedKGroup.extensionEquiv
/--
info: 'TopComb.UnreducedKGroup.extensionEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.extensionEquiv

#check @TopComb.UnreducedKGroup.extensionEquiv_symm_apply
/--
info: 'TopComb.UnreducedKGroup.extensionEquiv_symm_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.extensionEquiv_symm_apply

#check @TopComb.UnreducedKGroup.inductionMap_cls
/--
info: 'TopComb.UnreducedKGroup.inductionMap_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.inductionMap_cls

#check @TopComb.UnreducedKGroup.inductionMap_extension
/--
info: 'TopComb.UnreducedKGroup.inductionMap_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.inductionMap_extension

#check @TopComb.UnreducedKGroup.splitAt_inductionMap_extension
/--
info: 'TopComb.UnreducedKGroup.splitAt_inductionMap_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.splitAt_inductionMap_extension

#check @TopComb.UnreducedKGroup.splitAt_inductionMap_extension_other
/--
info: 'TopComb.UnreducedKGroup.splitAt_inductionMap_extension_other' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.splitAt_inductionMap_extension_other

#check @TopComb.UnreducedKGroup.inductionMatrix_coordinates
/--
info: 'TopComb.UnreducedKGroup.inductionMatrix_coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.inductionMatrix_coordinates

#check @TopComb.UnreducedKGroup.restrictionMap_cls
/--
info: 'TopComb.UnreducedKGroup.restrictionMap_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.restrictionMap_cls

#check @TopComb.UnreducedKGroup.restrictionEntry_tensor
/--
info: 'TopComb.UnreducedKGroup.restrictionEntry_tensor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.restrictionEntry_tensor

#check @TopComb.UnreducedKGroup.restrictionMatrix_coordinates
/--
info: 'TopComb.UnreducedKGroup.restrictionMatrix_coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.restrictionMatrix_coordinates

#check @TopComb.UnreducedKGroup.pairing_cls
/--
info: 'TopComb.UnreducedKGroup.pairing_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.pairing_cls

#check @TopComb.UnreducedKGroup.toReduced_pairing
/--
info: 'TopComb.UnreducedKGroup.toReduced_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.toReduced_pairing

#check @TopComb.UnreducedKGroup.toFree_pairing
/--
info: 'TopComb.UnreducedKGroup.toFree_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.toFree_pairing

#check @TopComb.UnreducedKGroup.toWhitehead_pairing
/--
info: 'TopComb.UnreducedKGroup.toWhitehead_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.toWhitehead_pairing

#check @TopComb.UnreducedKGroup.freePairing_cls
/--
info: 'TopComb.UnreducedKGroup.freePairing_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.freePairing_cls

#check @TopComb.UnreducedKGroup.freePairing_components
/--
info: 'TopComb.UnreducedKGroup.freePairing_components' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.freePairing_components

#check @TopComb.UnreducedKGroup.splitAt_pairing
/--
info: 'TopComb.UnreducedKGroup.splitAt_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.splitAt_pairing

#check @TopComb.UnreducedKGroup.pairing_extension
/--
info: 'TopComb.UnreducedKGroup.pairing_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.pairing_extension

#check @TopComb.UnreducedKGroup.extensionEquiv_symm_pairing
/--
info: 'TopComb.UnreducedKGroup.extensionEquiv_symm_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnreducedKGroup.extensionEquiv_symm_pairing

#check @TopComb.splitting_pointCokernel_isZero
/--
info: 'TopComb.splitting_pointCokernel_isZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splitting_pointCokernel_isZero

#check @TopComb.splitting_pointQuotient_isIso
/--
info: 'TopComb.splitting_pointQuotient_isIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splitting_pointQuotient_isIso

#check @TopComb.splittingPointCokernelIso
/--
info: 'TopComb.splittingPointCokernelIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splittingPointCokernelIso

#check @TopComb.KOneOfRing.exists_cls
/--
info: 'TopComb.KOneOfRing.exists_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KOneOfRing.exists_cls

#check @TopComb.KOneOfRing.cls_extendGL
/--
info: 'TopComb.KOneOfRing.cls_extendGL' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KOneOfRing.cls_extendGL

#check @TopComb.KOneOfRing.cls_fromBlocks
/--
info: 'TopComb.KOneOfRing.cls_fromBlocks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KOneOfRing.cls_fromBlocks

#check @TopComb.KOneOfRing.hom_ext
/--
info: 'TopComb.KOneOfRing.hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KOneOfRing.hom_ext

#check @TopComb.KOneOfRing.mapEquiv
/--
info: 'TopComb.KOneOfRing.mapEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KOneOfRing.mapEquiv

#check @TopComb.ObjectFrame.exists_of_free
/--
info: 'TopComb.ObjectFrame.exists_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ObjectFrame.exists_of_free

#check @TopComb.oneObjectKOneEquiv
/--
info: 'TopComb.oneObjectKOneEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oneObjectKOneEquiv

#check @TopComb.oneObjectKOneEquiv_cls
/--
info: 'TopComb.oneObjectKOneEquiv_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oneObjectKOneEquiv_cls

#check @TopComb.monoidAlgebraEndEquiv
/--
info: 'TopComb.monoidAlgebraEndEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.monoidAlgebraEndEquiv

#check @TopComb.groupAlgebraEndEquiv
/--
info: 'TopComb.groupAlgebraEndEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.groupAlgebraEndEquiv

#check @TopComb.pointKOneEquiv
/--
info: 'TopComb.pointKOneEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointKOneEquiv

#check @TopComb.pointKOneEquiv_cls
/--
info: 'TopComb.pointKOneEquiv_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointKOneEquiv_cls

#check @TopComb.pointUnreducedKOneEquiv
/--
info: 'TopComb.pointUnreducedKOneEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointUnreducedKOneEquiv

#check @TopComb.coyoneda_map_bijective_of_retract
/--
info: 'TopComb.coyoneda_map_bijective_of_retract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coyoneda_map_bijective_of_retract

#check @TopComb.exists_retract_of_finite_projective
/--
info: 'TopComb.exists_retract_of_finite_projective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_retract_of_finite_projective

#check @TopComb.ringKZeroCongr
/--
info: 'TopComb.ringKZeroCongr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ringKZeroCongr

#check @TopComb.oneObjectModules_isEquivalence
/--
info: 'TopComb.oneObjectModules_isEquivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oneObjectModules_isEquivalence

#check @TopComb.oneObjectKZeroEquiv
/--
info: 'TopComb.oneObjectKZeroEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oneObjectKZeroEquiv

#check @TopComb.oneObjectKZeroEquiv_cls
/--
info: 'TopComb.oneObjectKZeroEquiv_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oneObjectKZeroEquiv_cls

#check @TopComb.pointKZeroEquiv
/--
info: 'TopComb.pointKZeroEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointKZeroEquiv

#check @TopComb.freeYonedaHomEquiv_groupAlgebra_smul
/--
info: 'TopComb.freeYonedaHomEquiv_groupAlgebra_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeYonedaHomEquiv_groupAlgebra_smul

#check @TopComb.exists_isGroupRingModule
/--
info: 'TopComb.exists_isGroupRingModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isGroupRingModule

#check @TopComb.IsGroupRingModule.nonempty_iso
/--
info: 'TopComb.IsGroupRingModule.nonempty_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGroupRingModule.nonempty_iso

#check @TopComb.pointKZeroEquiv_cls
/--
info: 'TopComb.pointKZeroEquiv_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointKZeroEquiv_cls

#check @TopComb.DiscreteFundamental.restrictBase_injective_iff
/--
info: 'TopComb.DiscreteFundamental.restrictBase_injective_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.restrictBase_injective_iff

#check @TopComb.DiscreteFundamental.arrow_mem_irreducibleArrows_iff
/--
info: 'TopComb.DiscreteFundamental.arrow_mem_irreducibleArrows_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.arrow_mem_irreducibleArrows_iff

#check @TopComb.DiscreteFundamental.openChange_mem_irreducibleArrows_iff
/--
info: 'TopComb.DiscreteFundamental.openChange_mem_irreducibleArrows_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.openChange_mem_irreducibleArrows_iff
