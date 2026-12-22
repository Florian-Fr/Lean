module

import TopComb.BurnsideRing.CartanFiniteness
import TopComb.BurnsideRing.CartanBundleSupport

/-! Axiom checks for Cartan subgroups, linearization, and the K-theory splitting in IV §10. -/

#check @TopComb.BurnsideRing.isFiniteRegularCartan_congr
/--
info: 'TopComb.BurnsideRing.isFiniteRegularCartan_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isFiniteRegularCartan_congr

#check @TopComb.BurnsideRing.isCartanSubgroup_iff
/--
info: 'TopComb.BurnsideRing.isCartanSubgroup_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isCartanSubgroup_iff

#check @TopComb.BurnsideRing.isPRegularCartan_iff
/--
info: 'TopComb.BurnsideRing.isPRegularCartan_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isPRegularCartan_iff

#check @TopComb.BurnsideRing.finite_cartanClasses
/--
info: 'TopComb.BurnsideRing.finite_cartanClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.finite_cartanClasses

#check @TopComb.BurnsideRing.pResidual_eq_self_of_not_dvd_card
/--
info: 'TopComb.BurnsideRing.pResidual_eq_self_of_not_dvd_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pResidual_eq_self_of_not_dvd_card

#check @TopComb.BurnsideRing.primeIdeal_eq_iff_isConjugate_pResidual
/--
info: 'TopComb.BurnsideRing.primeIdeal_eq_iff_isConjugate_pResidual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.primeIdeal_eq_iff_isConjugate_pResidual

#check @TopComb.BurnsideRing.regularCartanClass_eq
/--
info: 'TopComb.BurnsideRing.regularCartanClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.regularCartanClass_eq

#check @TopComb.BurnsideRing.exists_zpowers_primeIdeal_iff
/--
info: 'TopComb.BurnsideRing.exists_zpowers_primeIdeal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_zpowers_primeIdeal_iff

#check @TopComb.BurnsideRing.IsCartanSubgroup.le_of_le_normalizer
/--
info: 'TopComb.BurnsideRing.IsCartanSubgroup.le_of_le_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IsCartanSubgroup.le_of_le_normalizer

#check @TopComb.BurnsideRing.dense_zpowers_iff_closedZpowers
/--
info: 'TopComb.BurnsideRing.dense_zpowers_iff_closedZpowers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.dense_zpowers_iff_closedZpowers

#check @TopComb.BurnsideRing.finite_cartanSubgroups_of_central
/--
info: 'TopComb.BurnsideRing.finite_cartanSubgroups_of_central' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.finite_cartanSubgroups_of_central

#check @TopComb.BurnsideRing.isCartanSubgroup_of_isMaximalTorus
/--
info: 'TopComb.BurnsideRing.isCartanSubgroup_of_isMaximalTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isCartanSubgroup_of_isMaximalTorus

#check @TopComb.BurnsideRing.isCartanSubgroup_iff_isMaximalTorus
/--
info: 'TopComb.BurnsideRing.isCartanSubgroup_iff_isMaximalTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isCartanSubgroup_iff_isMaximalTorus

#check @TopComb.BurnsideRing.cartanClasses_eq_singleton
/--
info: 'TopComb.BurnsideRing.cartanClasses_eq_singleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.cartanClasses_eq_singleton

#check @TopComb.BurnsideRing.exists_nhds_conj_mem_centralizer
/--
info: 'TopComb.BurnsideRing.exists_nhds_conj_mem_centralizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_nhds_conj_mem_centralizer

#check @TopComb.BurnsideRing.exists_nhds_conj_mem_component
/--
info: 'TopComb.BurnsideRing.exists_nhds_conj_mem_component' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_nhds_conj_mem_component

#check @TopComb.BurnsideRing.exists_torus_conj_mem
/--
info: 'TopComb.BurnsideRing.exists_torus_conj_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_torus_conj_mem

#check @TopComb.BurnsideRing.isConjugate_closedZpowers
/--
info: 'TopComb.BurnsideRing.isConjugate_closedZpowers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isConjugate_closedZpowers

#check @TopComb.BurnsideRing.closedZpowers_eq_of_mem_torus
/--
info: 'TopComb.BurnsideRing.closedZpowers_eq_of_mem_torus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.closedZpowers_eq_of_mem_torus

#check @TopComb.BurnsideRing.exists_nhds_cartanClass
/--
info: 'TopComb.BurnsideRing.exists_nhds_cartanClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_nhds_cartanClass

#check @TopComb.BurnsideRing.finite_cartanClasses_of_compactLie
/--
info: 'TopComb.BurnsideRing.finite_cartanClasses_of_compactLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.finite_cartanClasses_of_compactLie

#check @TopComb.BurnsideRing.fixedPointsSet_zpowers
/--
info: 'TopComb.BurnsideRing.fixedPointsSet_zpowers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fixedPointsSet_zpowers

#check @TopComb.BurnsideRing.character_permutationClass
/--
info: 'TopComb.BurnsideRing.character_permutationClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.character_permutationClass

#check @TopComb.BurnsideRing.character_linearizationAdd
/--
info: 'TopComb.BurnsideRing.character_linearizationAdd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.character_linearizationAdd

#check @TopComb.BurnsideRing.linearization
/--
info: 'TopComb.BurnsideRing.linearization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.linearization

#check @TopComb.BurnsideRing.character_linearization
/--
info: 'TopComb.BurnsideRing.character_linearization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.character_linearization

#check @TopComb.BurnsideRing.linearization_classOf
/--
info: 'TopComb.BurnsideRing.linearization_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.linearization_classOf

#check @TopComb.BurnsideRing.linearization_eq_zero_iff
/--
info: 'TopComb.BurnsideRing.linearization_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.linearization_eq_zero_iff

#check @TopComb.BurnsideRing.linearization_res
/--
info: 'TopComb.BurnsideRing.linearization_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.linearization_res

#check @TopComb.BurnsideRing.ker_linearization_le_iff_mark
/--
info: 'TopComb.BurnsideRing.ker_linearization_le_iff_mark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ker_linearization_le_iff_mark

#check @TopComb.BurnsideRing.nontrivial_localizedModule_algebra_iff
/--
info: 'TopComb.BurnsideRing.nontrivial_localizedModule_algebra_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.nontrivial_localizedModule_algebra_iff

#check @TopComb.BurnsideRing.nontrivial_localizedModule_repRing_at_prime
/--
info: 'TopComb.BurnsideRing.nontrivial_localizedModule_repRing_at_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.nontrivial_localizedModule_repRing_at_prime

#check @TopComb.BurnsideRing.ker_linearization_le_iff
/--
info: 'TopComb.BurnsideRing.ker_linearization_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ker_linearization_le_iff

#check @TopComb.BurnsideRing.nontrivial_localizedModule_repRing_zero_iff
/--
info: 'TopComb.BurnsideRing.nontrivial_localizedModule_repRing_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.nontrivial_localizedModule_repRing_zero_iff

#check @TopComb.BurnsideRing.nontrivial_localizedModule_repRing_iff
/--
info: 'TopComb.BurnsideRing.nontrivial_localizedModule_repRing_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.nontrivial_localizedModule_repRing_iff

#check @TopComb.BurnsideRing.pToMark_mk
/--
info: 'TopComb.BurnsideRing.pToMark_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pToMark_mk

#check @TopComb.BurnsideRing.pToMark_eq_zero_iff
/--
info: 'TopComb.BurnsideRing.pToMark_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pToMark_eq_zero_iff

#check @TopComb.BurnsideRing.pToMark_eq_zero_iff_block
/--
info: 'TopComb.BurnsideRing.pToMark_eq_zero_iff_block' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pToMark_eq_zero_iff_block

#check @TopComb.BurnsideRing.pToMark_block
/--
info: 'TopComb.BurnsideRing.pToMark_block' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pToMark_block

#check @TopComb.BurnsideRing.surjective_pToMark
/--
info: 'TopComb.BurnsideRing.surjective_pToMark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.surjective_pToMark

#check @TopComb.BurnsideRing.exists_regularCartanClass
/--
info: 'TopComb.BurnsideRing.exists_regularCartanClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_regularCartanClass

#check @TopComb.BurnsideRing.surjective_pToCartan
/--
info: 'TopComb.BurnsideRing.surjective_pToCartan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.surjective_pToCartan

#check @TopComb.BurnsideRing.injective_pToCartan
/--
info: 'TopComb.BurnsideRing.injective_pToCartan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.injective_pToCartan

#check @TopComb.BurnsideRing.subsingleton_localizedModule_of_not_cartan
/--
info: 'TopComb.BurnsideRing.subsingleton_localizedModule_of_not_cartan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.subsingleton_localizedModule_of_not_cartan

#check @TopComb.BurnsideRing.cartanProductEquiv
/--
info: 'TopComb.BurnsideRing.cartanProductEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.cartanProductEquiv

#check @TopComb.BurnsideRing.cartanProductEquiv_mk
/--
info: 'TopComb.BurnsideRing.cartanProductEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.cartanProductEquiv_mk

#check @TopComb.BurnsideRing.pToCartan_natural
/--
info: 'TopComb.BurnsideRing.pToCartan_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pToCartan_natural

#check @TopComb.BurnsideRing.pToMark_mul
/--
info: 'TopComb.BurnsideRing.pToMark_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pToMark_mul

#check @TopComb.BurnsideRing.cartanRingEquiv
/--
info: 'TopComb.BurnsideRing.cartanRingEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.cartanRingEquiv

#check @TopComb.BurnsideRing.cartanRingEquiv_apply
/--
info: 'TopComb.BurnsideRing.cartanRingEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.cartanRingEquiv_apply

#check @TopComb.BurnsideRing.fromPointK_of
/--
info: 'TopComb.BurnsideRing.fromPointK_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fromPointK_of

#check @TopComb.BurnsideRing.discreteKCartanEquiv
/--
info: 'TopComb.BurnsideRing.discreteKCartanEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.discreteKCartanEquiv

#check @TopComb.BurnsideRing.discreteKCartanEquiv_apply
/--
info: 'TopComb.BurnsideRing.discreteKCartanEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.discreteKCartanEquiv_apply

#check @TopComb.BurnsideRing.pullK_bundleClass
/--
info: 'TopComb.BurnsideRing.pullK_bundleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pullK_bundleClass

#check @TopComb.BurnsideRing.pullK_fromPointK
/--
info: 'TopComb.BurnsideRing.pullK_fromPointK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pullK_fromPointK

#check @TopComb.BurnsideRing.discreteKCartanEquiv_natural
/--
info: 'TopComb.BurnsideRing.discreteKCartanEquiv_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.discreteKCartanEquiv_natural

#check @TopComb.BurnsideRing.fibreK_bundleClass
/--
info: 'TopComb.BurnsideRing.fibreK_bundleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fibreK_bundleClass

#check @TopComb.BurnsideRing.fibreK_fromPointK
/--
info: 'TopComb.BurnsideRing.fibreK_fromPointK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fibreK_fromPointK

#check @TopComb.BurnsideRing.fibreKEquiv
/--
info: 'TopComb.BurnsideRing.fibreKEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fibreKEquiv

#check @TopComb.BurnsideRing.nonempty_iso_of_groupoid
/--
info: 'TopComb.BurnsideRing.nonempty_iso_of_groupoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.nonempty_iso_of_groupoid

#check @TopComb.BurnsideRing.nonempty_bundle_iso_of_fibre_character
/--
info: 'TopComb.BurnsideRing.nonempty_bundle_iso_of_fibre_character' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.nonempty_bundle_iso_of_fibre_character

#check @TopComb.BurnsideRing.discreteK_eq_zero_iff
/--
info: 'TopComb.BurnsideRing.discreteK_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.discreteK_eq_zero_iff

#check @TopComb.BurnsideRing.mem_ker_discreteK_iff
/--
info: 'TopComb.BurnsideRing.mem_ker_discreteK_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mem_ker_discreteK_iff

#check @TopComb.BurnsideRing.nontrivial_localizedModule_discreteK_iff_stabilizer
/--
info: 'TopComb.BurnsideRing.nontrivial_localizedModule_discreteK_iff_stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.nontrivial_localizedModule_discreteK_iff_stabilizer

#check @TopComb.BurnsideRing.nontrivial_localizedModule_discreteK_iff
/--
info: 'TopComb.BurnsideRing.nontrivial_localizedModule_discreteK_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.nontrivial_localizedModule_discreteK_iff
