module

import TopComb.BurnsideRingLie.KTheoryLocalization.BundleSplitting
import TopComb.BurnsideRingLie.KTheoryLocalization.FiniteComparison
import TopComb.BurnsideRingLie.KTheoryLocalization.VectorBundleK

/-!
# Audit: localization of equivariant K-theory of compact Lie groups

The main statements about the localization of the representation ring and of `K_G(X)` at the prime
ideals of the Burnside ring of a compact Lie group, and their axioms.
-/

#check @TopComb.toLocalizedPi_bijective
/--
info: 'TopComb.toLocalizedPi_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toLocalizedPi_bijective

#check @TopComb.toLocalizedPiRingHom
/--
info: 'TopComb.toLocalizedPiRingHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toLocalizedPiRingHom

#check @TopComb.primePowerResidual_eq_pResidual
/--
info: 'TopComb.primePowerResidual_eq_pResidual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.primePowerResidual_eq_pResidual

#check @TopComb.isPrimePowerNormal_primePowerResidual_of_isClosed
/--
info: 'TopComb.isPrimePowerNormal_primePowerResidual_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrimePowerNormal_primePowerResidual_of_isClosed

#check @TopComb.isClosed_primePowerResidual
/--
info: 'TopComb.isClosed_primePowerResidual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_primePowerResidual

#check @TopComb.primePowerResidual_primePowerResidual
/--
info: 'TopComb.primePowerResidual_primePowerResidual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.primePowerResidual_primePowerResidual

#check @TopComb.isPRegularCartan_iff_residual_eq_self
/--
info: 'TopComb.isPRegularCartan_iff_residual_eq_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPRegularCartan_iff_residual_eq_self

#check @TopComb.finite_cartanClasses
/--
info: 'TopComb.finite_cartanClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_cartanClasses

#check @TopComb.finite_regularCartanClasses
/--
info: 'TopComb.finite_regularCartanClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_regularCartanClasses

#check @TopComb.SubgroupSpace.isLeast_residual
/--
info: 'TopComb.SubgroupSpace.isLeast_residual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.isLeast_residual

#check @TopComb.SubgroupSpace.residual_residual
/--
info: 'TopComb.SubgroupSpace.residual_residual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.residual_residual

#check @TopComb.LieBurnsideRing.primeIdeal_residual
/--
info: 'TopComb.LieBurnsideRing.primeIdeal_residual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.primeIdeal_residual

#check @TopComb.LieBurnsideRing.finite_normalizerQuotient_residual
/--
info: 'TopComb.LieBurnsideRing.finite_normalizerQuotient_residual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.finite_normalizerQuotient_residual

#check @TopComb.LieBurnsideRing.exists_primeIdeal_eq_not_dvd
/--
info: 'TopComb.LieBurnsideRing.exists_primeIdeal_eq_not_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.exists_primeIdeal_eq_not_dvd

#check @TopComb.LieBurnsideRing.mk_eq_mk_of_residual_eq_self
/--
info: 'TopComb.LieBurnsideRing.mk_eq_mk_of_residual_eq_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mk_eq_mk_of_residual_eq_self

#check @TopComb.LieBurnsideRing.exists_isPRegularCartan_primeIdeal_eq
/--
info: 'TopComb.LieBurnsideRing.exists_isPRegularCartan_primeIdeal_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.exists_isPRegularCartan_primeIdeal_eq

#check @TopComb.LieBurnsideRing.mk_eq_mk_of_isPRegularCartan
/--
info: 'TopComb.LieBurnsideRing.mk_eq_mk_of_isPRegularCartan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mk_eq_mk_of_isPRegularCartan

#check @TopComb.LieBurnsideRing.eulerCharacter_eq_zero_iff_cartanClasses
/--
info: 'TopComb.LieBurnsideRing.eulerCharacter_eq_zero_iff_cartanClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.eulerCharacter_eq_zero_iff_cartanClasses

#check @TopComb.LieBurnsideRing.nontrivial_localized_contRepRing_iff
/--
info: 'TopComb.LieBurnsideRing.nontrivial_localized_contRepRing_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.nontrivial_localized_contRepRing_iff

#check @TopComb.LieBurnsideRing.nontrivial_localized_contRepRing_iff_exists
/--
info: 'TopComb.LieBurnsideRing.nontrivial_localized_contRepRing_iff_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.nontrivial_localized_contRepRing_iff_exists

#check @TopComb.LieBurnsideRing.nontrivial_localized_contRepRing_iff_of_not_dvd
/--
info: 'TopComb.LieBurnsideRing.nontrivial_localized_contRepRing_iff_of_not_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.nontrivial_localized_contRepRing_iff_of_not_dvd

#check @TopComb.LieBurnsideRing.nontrivial_localized_contRepRing_of_isPRegularCartan
/--
info: 'TopComb.LieBurnsideRing.nontrivial_localized_contRepRing_of_isPRegularCartan'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.nontrivial_localized_contRepRing_of_isPRegularCartan

#check @TopComb.LieBurnsideRing.nontrivial_localized_contRepRing_zero_iff
/--
info: 'TopComb.LieBurnsideRing.nontrivial_localized_contRepRing_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.nontrivial_localized_contRepRing_zero_iff

#check @TopComb.LieBurnsideRing.nontrivial_localized_contRepRing_bot
/--
info: 'TopComb.LieBurnsideRing.nontrivial_localized_contRepRing_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.nontrivial_localized_contRepRing_bot

#check @TopComb.LieBurnsideRing.toCartanPi_bijective
/--
info: 'TopComb.LieBurnsideRing.toCartanPi_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.toCartanPi_bijective

#check @TopComb.LieBurnsideRing.cartanPiRingEquiv
/--
info: 'TopComb.LieBurnsideRing.cartanPiRingEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.cartanPiRingEquiv

#check @TopComb.LieBurnsideRing.subsingleton_localized_of_not_exists
/--
info: 'TopComb.LieBurnsideRing.subsingleton_localized_of_not_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.subsingleton_localized_of_not_exists

#check @TopComb.LieBurnsideRing.equivariantKSplitting
/--
info: 'TopComb.LieBurnsideRing.equivariantKSplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.equivariantKSplitting

#check @TopComb.LieBurnsideRing.equivariantKSplitting_mk
/--
info: 'TopComb.LieBurnsideRing.equivariantKSplitting_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.equivariantKSplitting_mk

#check @TopComb.LieBurnsideRing.equivariantKSplitting_natural
/--
info: 'TopComb.LieBurnsideRing.equivariantKSplitting_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.equivariantKSplitting_natural

#check @TopComb.LieBurnsideRing.nontrivial_localized_equivariantK
/--
info: 'TopComb.LieBurnsideRing.nontrivial_localized_equivariantK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.nontrivial_localized_equivariantK

#check @TopComb.LieBurnsideRing.nontrivial_localized_equivariantK_of_fixed
/--
info: 'TopComb.LieBurnsideRing.nontrivial_localized_equivariantK_of_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.nontrivial_localized_equivariantK_of_fixed

#check @TopComb.LieBurnsideRing.exists_nontrivial_localized_equivariantK_self
/--
info: 'TopComb.LieBurnsideRing.exists_nontrivial_localized_equivariantK_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.exists_nontrivial_localized_equivariantK_self

#check @TopComb.LieBurnsideRing.comap_finiteEquiv_primeIdeal
/--
info: 'TopComb.LieBurnsideRing.comap_finiteEquiv_primeIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.comap_finiteEquiv_primeIdeal

#check @TopComb.LieBurnsideRing.regularCartanClassesEquiv
/--
info: 'TopComb.LieBurnsideRing.regularCartanClassesEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.regularCartanClassesEquiv

#check @TopComb.LieBurnsideRing.nontrivial_localized_contRepRing_finite
/--
info: 'TopComb.LieBurnsideRing.nontrivial_localized_contRepRing_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.nontrivial_localized_contRepRing_finite

#check @TopComb.LieBurnsideRing.finiteKEquiv
/--
info: 'TopComb.LieBurnsideRing.finiteKEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.finiteKEquiv

#check @TopComb.LieBurnsideRing.finiteKEquiv_smul
/--
info: 'TopComb.LieBurnsideRing.finiteKEquiv_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.finiteKEquiv_smul

#check @TopComb.OrthogonalTwo.nontrivial_localized_contRepRing_dihedral_one
/--
info: 'TopComb.OrthogonalTwo.nontrivial_localized_contRepRing_dihedral_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.nontrivial_localized_contRepRing_dihedral_one

#check @TopComb.representationBundleK
/--
info: 'TopComb.representationBundleK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.representationBundleK

#check @TopComb.forgetEquivariantK
/--
info: 'TopComb.forgetEquivariantK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forgetEquivariantK

#check @TopComb.RepresentationBundle.exists_complement
/--
info: 'TopComb.RepresentationBundle.exists_complement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepresentationBundle.exists_complement

#check @TopComb.equivariantK_exists_bundle_sub_product
/--
info: 'TopComb.equivariantK_exists_bundle_sub_product' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantK_exists_bundle_sub_product

#check @TopComb.equivariantKEquivContinuousK
/--
info: 'TopComb.equivariantKEquivContinuousK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantKEquivContinuousK

#check @TopComb.pullEquivariantK
/--
info: 'TopComb.pullEquivariantK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pullEquivariantK

#check @TopComb.pullEquivariantK_homotopy
/--
info: 'TopComb.pullEquivariantK_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pullEquivariantK_homotopy

#check @TopComb.fibreCharacterK_representationBundleK
/--
info: 'TopComb.fibreCharacterK_representationBundleK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fibreCharacterK_representationBundleK

#check @TopComb.EquivariantVectorBundle.regular_iff_exists_map
/--
info: 'TopComb.EquivariantVectorBundle.regular_iff_exists_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.regular_iff_exists_map

#check @TopComb.EquivariantVectorBundle.exists_retract_of_compactLie
/--
info: 'TopComb.EquivariantVectorBundle.exists_retract_of_compactLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.exists_retract_of_compactLie

#check @TopComb.EquivariantVectorBundle.representationBundleEquivalence
/--
info: 'TopComb.EquivariantVectorBundle.representationBundleEquivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.representationBundleEquivalence

#check @TopComb.EquivariantVectorBundle.kGroupEquiv
/--
info: 'TopComb.EquivariantVectorBundle.kGroupEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.kGroupEquiv

#check @TopComb.EquivariantVectorBundle.kGroupEquiv_cls
/--
info: 'TopComb.EquivariantVectorBundle.kGroupEquiv_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.kGroupEquiv_cls

#check @TopComb.EquivariantVectorBundle.kGroupEquiv_trivial
/--
info: 'TopComb.EquivariantVectorBundle.kGroupEquiv_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.kGroupEquiv_trivial

#check @TopComb.EquivariantVectorBundle.kGroupEquiv_pull
/--
info: 'TopComb.EquivariantVectorBundle.kGroupEquiv_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.kGroupEquiv_pull
