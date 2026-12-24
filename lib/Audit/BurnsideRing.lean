module

import TopComb.BurnsideRing.Congruences
import TopComb.BurnsideRing.DoubleCoset
import TopComb.BurnsideRing.Idempotents
import TopComb.BurnsideRing.Induction
import TopComb.BurnsideRing.LocallyConstantSpectrum
import TopComb.BurnsideRing.Rational
import TopComb.BurnsideRing.CongruenceCoefficients
import TopComb.BurnsideRing.Localization
import TopComb.BurnsideRing.Over
import TopComb.BurnsideRing.OverQuotient
import TopComb.BurnsideRing.CyclicCongruences
import TopComb.BurnsideRing.QuotientNormal
import TopComb.BurnsideRing.MultiplicativeInduction
import TopComb.BurnsideRing.NormalFixedPoints
import TopComb.BurnsideRing.FamilyIdeals
import TopComb.BurnsideRing.LocalSplitting

/-!
# Axiom audit for the Burnside ring of a finite group

`BurnsideRing/`: the Burnside ring `A(G)` of a finite group, its marks, functoriality, prime
ideals, congruences, idempotents, induction, the Burnside groups `A(G; X)` of `G`-sets over `X`
(with `A(G; G/H) ≅ A(H)`), multiplicative induction, orbits of normal subgroups,
the rational Burnside ring, the spectrum of `C(X, K)`, localizations, fixed points of normal
subgroups and the ideals `A(G; F)` of families (T. tom Dieck, *Transformation Groups*, I(2.18)
and IV §§2, 4, 5, 7, 9, 10, finite groups), and `GroupTheory/PResidual.lean`. Every guarded
axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.BurnsideRing.ghostHom_injective

/--
info: 'TopComb.BurnsideRing.ghostHom_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ghostHom_injective

#check @TopComb.BurnsideRing.mark_classOf

/--
info: 'TopComb.BurnsideRing.mark_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mark_classOf

#check @TopComb.BurnsideRing.classOf_sum

/--
info: 'TopComb.BurnsideRing.classOf_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.classOf_sum

#check @TopComb.BurnsideRing.classOf_prod

/--
info: 'TopComb.BurnsideRing.classOf_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.classOf_prod

#check @TopComb.BurnsideRing.classOf_quotient

/--
info: 'TopComb.BurnsideRing.classOf_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.classOf_quotient

#check @TopComb.BurnsideRing.classOf_eq_classOf_iff

/--
info: 'TopComb.BurnsideRing.classOf_eq_classOf_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.classOf_eq_classOf_iff

#check @TopComb.BurnsideRing.eq_classOf_sub_classOf

/--
info: 'TopComb.BurnsideRing.eq_classOf_sub_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.eq_classOf_sub_classOf

#check @TopComb.BurnsideRing.classOf_eq_sum_orbitClass

/--
info: 'TopComb.BurnsideRing.classOf_eq_sum_orbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.classOf_eq_sum_orbitClass

#check @TopComb.BurnsideRing.coeff_classOf_apply

/--
info: 'TopComb.BurnsideRing.coeff_classOf_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.coeff_classOf_apply

#check @TopComb.BurnsideRing.coeff_orbitClass_mul_orbitClass_nonneg

/--
info: 'TopComb.BurnsideRing.coeff_orbitClass_mul_orbitClass_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.coeff_orbitClass_mul_orbitClass_nonneg

#check @TopComb.BurnsideRing.basis_apply

/--
info: 'TopComb.BurnsideRing.basis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.basis_apply

#check @TopComb.BurnsideRing.markBasis_ne_zero_iff

/--
info: 'TopComb.BurnsideRing.markBasis_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.markBasis_ne_zero_iff

#check @TopComb.BurnsideRing.markBasis_mk_self

/--
info: 'TopComb.BurnsideRing.markBasis_mk_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.markBasis_mk_self

#check @TopComb.BurnsideRing.mark_eq_of_isConjugate

/--
info: 'TopComb.BurnsideRing.mark_eq_of_isConjugate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mark_eq_of_isConjugate

#check @TopComb.orbitsProdQuotientEquiv

/--
info: 'TopComb.orbitsProdQuotientEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitsProdQuotientEquiv

#check @TopComb.orbitsQuotientEquivDoubleCoset

/--
info: 'TopComb.orbitsQuotientEquivDoubleCoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitsQuotientEquivDoubleCoset

#check @TopComb.BurnsideRing.mark_res

/--
info: 'TopComb.BurnsideRing.mark_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mark_res

#check @TopComb.BurnsideRing.res_classOf

/--
info: 'TopComb.BurnsideRing.res_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.res_classOf

#check @TopComb.BurnsideRing.mark_fixedPointHom

/--
info: 'TopComb.BurnsideRing.mark_fixedPointHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mark_fixedPointHom

#check @TopComb.BurnsideRing.fixedPointHom_classOf

/--
info: 'TopComb.BurnsideRing.fixedPointHom_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fixedPointHom_classOf

#check @TopComb.pResidual_le_of_forall_pow_mem

/--
info: 'TopComb.pResidual_le_of_forall_pow_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pResidual_le_of_forall_pow_mem

#check @TopComb.exists_pow_mem_pResidual

/--
info: 'TopComb.exists_pow_mem_pResidual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pow_mem_pResidual

#check @TopComb.le_normalizer_pResidual

/--
info: 'TopComb.le_normalizer_pResidual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_normalizer_pResidual

#check @TopComb.pResidual_conj

/--
info: 'TopComb.pResidual_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pResidual_conj

#check @TopComb.BurnsideRing.primeIdeal_isPrime

/--
info: 'TopComb.BurnsideRing.primeIdeal_isPrime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.primeIdeal_isPrime

#check @TopComb.BurnsideRing.orbitClass_mul_eq

/--
info: 'TopComb.BurnsideRing.orbitClass_mul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.orbitClass_mul_eq

#check @TopComb.BurnsideRing.existsUnique_primeIdeal_eq

/--
info: 'TopComb.BurnsideRing.existsUnique_primeIdeal_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.existsUnique_primeIdeal_eq

#check @TopComb.BurnsideRing.exists_eq_mark_of_isDomain

/--
info: 'TopComb.BurnsideRing.exists_eq_mark_of_isDomain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_eq_mark_of_isDomain

#check @TopComb.BurnsideRing.mark_sub_mark_dvd

/--
info: 'TopComb.BurnsideRing.mark_sub_mark_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mark_sub_mark_dvd

#check @TopComb.BurnsideRing.primeIdeal_eq_of_pow_mem

/--
info: 'TopComb.BurnsideRing.primeIdeal_eq_of_pow_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.primeIdeal_eq_of_pow_mem

#check @TopComb.BurnsideRing.exists_defining

/--
info: 'TopComb.BurnsideRing.exists_defining' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_defining

#check @TopComb.BurnsideRing.primeIdeal_eq_iff

/--
info: 'TopComb.BurnsideRing.primeIdeal_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.primeIdeal_eq_iff

#check @TopComb.BurnsideRing.exists_conj_eq_pResidual

/--
info: 'TopComb.BurnsideRing.exists_conj_eq_pResidual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_conj_eq_pResidual

#check @TopComb.BurnsideRing.card_dvd_finsum_mark_zpowers

/--
info: 'TopComb.BurnsideRing.card_dvd_finsum_mark_zpowers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.card_dvd_finsum_mark_zpowers

#check @TopComb.BurnsideRing.weylCard_dvd_card_fixedPointsSet

/--
info: 'TopComb.BurnsideRing.weylCard_dvd_card_fixedPointsSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.weylCard_dvd_card_fixedPointsSet

#check @TopComb.BurnsideRing.ghostBasis_apply

/--
info: 'TopComb.BurnsideRing.ghostBasis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ghostBasis_apply

#check @TopComb.BurnsideRing.card_smul_mem_range_ghostHom

/--
info: 'TopComb.BurnsideRing.card_smul_mem_range_ghostHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.card_smul_mem_range_ghostHom

#check @TopComb.BurnsideRing.mem_range_ghostHom_iff

/--
info: 'TopComb.BurnsideRing.mem_range_ghostHom_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mem_range_ghostHom_iff
#check @TopComb.commutator_solvableResidual

/--
info: 'TopComb.commutator_solvableResidual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.commutator_solvableResidual

#check @TopComb.solvableResidual_eq_of_commutator_le

/--
info: 'TopComb.solvableResidual_eq_of_commutator_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solvableResidual_eq_of_commutator_le

#check @TopComb.BurnsideRing.mark_solvableResidual

/--
info: 'TopComb.BurnsideRing.mark_solvableResidual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mark_solvableResidual

#check @TopComb.BurnsideRing.idempotent_mem_range_iff

/--
info: 'TopComb.BurnsideRing.idempotent_mem_range_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.idempotent_mem_range_iff

#check @TopComb.BurnsideRing.bijective_primitiveIdempotent

/--
info: 'TopComb.BurnsideRing.bijective_primitiveIdempotent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.bijective_primitiveIdempotent

#check @TopComb.BurnsideRing.isSolvable_iff_idempotents

/--
info: 'TopComb.BurnsideRing.isSolvable_iff_idempotents' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isSolvable_iff_idempotents

#check @TopComb.card_fixedPointsSet_indGSet

/--
info: 'TopComb.card_fixedPointsSet_indGSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_fixedPointsSet_indGSet

#check @TopComb.BurnsideRing.mark_ind

/--
info: 'TopComb.BurnsideRing.mark_ind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mark_ind

#check @TopComb.BurnsideRing.ind_classOf

/--
info: 'TopComb.BurnsideRing.ind_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ind_classOf

#check @TopComb.BurnsideRing.card_dvd_sum_mu_mark

/--
info: 'TopComb.BurnsideRing.card_dvd_sum_mu_mark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.card_dvd_sum_mu_mark

#check @TopComb.LocallyConstantSpectrum.exists_eq_pointPrime

/--
info: 'TopComb.LocallyConstantSpectrum.exists_eq_pointPrime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConstantSpectrum.exists_eq_pointPrime

#check @TopComb.LocallyConstantSpectrum.pointPrime_bijective

/--
info: 'TopComb.LocallyConstantSpectrum.pointPrime_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConstantSpectrum.pointPrime_bijective

#check @TopComb.LocallyConstantSpectrum.pointPrimeHomeomorph

/--
info: 'TopComb.LocallyConstantSpectrum.pointPrimeHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConstantSpectrum.pointPrimeHomeomorph

#check @TopComb.BurnsideRing.bijective_rationalGhost

/--
info: 'TopComb.BurnsideRing.bijective_rationalGhost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.bijective_rationalGhost

#check @TopComb.BurnsideRing.comap_rationalGhost_evalPrime

/--
info: 'TopComb.BurnsideRing.comap_rationalGhost_evalPrime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.comap_rationalGhost_evalPrime

#check @TopComb.BurnsideRing.bijective_evalPrime

/--
info: 'TopComb.BurnsideRing.bijective_evalPrime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.bijective_evalPrime

#check @TopComb.BurnsideRing.bijective_rationalPrime

/--
info: 'TopComb.BurnsideRing.bijective_rationalPrime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.bijective_rationalPrime

#check @TopComb.BurnsideRing.congruenceCoeff_self

/--
info: 'TopComb.BurnsideRing.congruenceCoeff_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.congruenceCoeff_self

#check @TopComb.BurnsideRing.exists_of_congruenceCoeff_ne_zero

/--
info: 'TopComb.BurnsideRing.exists_of_congruenceCoeff_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_of_congruenceCoeff_ne_zero

#check @TopComb.BurnsideRing.card_dvd_sum_congruenceCoeff_mark

/--
info: 'TopComb.BurnsideRing.card_dvd_sum_congruenceCoeff_mark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.card_dvd_sum_congruenceCoeff_mark

#check @TopComb.BurnsideRing.ind_mul_res

/--
info: 'TopComb.BurnsideRing.ind_mul_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ind_mul_res

#check @TopComb.BurnsideRing.primeIdeal_eq_of_ker_mark_le

/--
info: 'TopComb.BurnsideRing.primeIdeal_eq_of_ker_mark_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.primeIdeal_eq_of_ker_mark_le

#check @TopComb.BurnsideRing.exists_ker_mark_le_of_ker_res_le

/--
info: 'TopComb.BurnsideRing.exists_ker_mark_le_of_ker_res_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_ker_mark_le_of_ker_res_le

#check @TopComb.BurnsideRing.nontrivial_localizedModule_markModule_iff

/--
info: 'TopComb.BurnsideRing.nontrivial_localizedModule_markModule_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.nontrivial_localizedModule_markModule_iff

#check @TopComb.BurnsideRing.ker_res_le_primeIdeal_iff

/--
info: 'TopComb.BurnsideRing.ker_res_le_primeIdeal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ker_res_le_primeIdeal_iff

#check @TopComb.BurnsideRing.nontrivial_localizedModule_resBurnside_iff

/--
info: 'TopComb.BurnsideRing.nontrivial_localizedModule_resBurnside_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.nontrivial_localizedModule_resBurnside_iff

#check @TopComb.BurnsideRing.ind_classOf_quotient

/--
info: 'TopComb.BurnsideRing.ind_classOf_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ind_classOf_quotient

#check @TopComb.BurnsideRing.exists_intCast_eq_add_sum_ind

/--
info: 'TopComb.BurnsideRing.exists_intCast_eq_add_sum_ind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_intCast_eq_add_sum_ind

#check @TopComb.BurnsideOver.markOver_classOver
/--
info: 'TopComb.BurnsideOver.markOver_classOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.markOver_classOver

#check @TopComb.BurnsideOver.ext_markOver
/--
info: 'TopComb.BurnsideOver.ext_markOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.ext_markOver

#check @TopComb.BurnsideOver.classOver_quotMap
/--
info: 'TopComb.BurnsideOver.classOver_quotMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.classOver_quotMap

#check @TopComb.BurnsideOver.classOver_congr
/--
info: 'TopComb.BurnsideOver.classOver_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.classOver_congr

#check @TopComb.BurnsideOver.classOver_of_isCompl
/--
info: 'TopComb.BurnsideOver.classOver_of_isCompl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.classOver_of_isCompl

#check @TopComb.BurnsideOver.markOver_push
/--
info: 'TopComb.BurnsideOver.markOver_push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.markOver_push

#check @TopComb.BurnsideOver.markOver_pull
/--
info: 'TopComb.BurnsideOver.markOver_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.markOver_pull

#check @TopComb.BurnsideOver.markOver_mul
/--
info: 'TopComb.BurnsideOver.markOver_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.markOver_mul

#check @TopComb.BurnsideOver.classOver_mul
/--
info: 'TopComb.BurnsideOver.classOver_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.classOver_mul

#check @TopComb.BurnsideOver.instCommRing
/--
info: 'TopComb.BurnsideOver.instCommRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.instCommRing

#check @TopComb.BurnsideOver.markOver_smul
/--
info: 'TopComb.BurnsideOver.markOver_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.markOver_smul

#check @TopComb.BurnsideOver.pointEquiv
/--
info: 'TopComb.BurnsideOver.pointEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.pointEquiv

#check @TopComb.BurnsideOver.mark_pointEquiv
/--
info: 'TopComb.BurnsideOver.mark_pointEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.mark_pointEquiv

#check @TopComb.BurnsideOver.pointEquiv_classOver
/--
info: 'TopComb.BurnsideOver.pointEquiv_classOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.pointEquiv_classOver

#check @TopComb.BurnsideOver.quotientEquiv
/--
info: 'TopComb.BurnsideOver.quotientEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.quotientEquiv

#check @TopComb.BurnsideOver.mark_quotientEquiv
/--
info: 'TopComb.BurnsideOver.mark_quotientEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.mark_quotientEquiv

#check @TopComb.BurnsideOver.quotientEquiv_classOver
/--
info: 'TopComb.BurnsideOver.quotientEquiv_classOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.quotientEquiv_classOver

#check @TopComb.BurnsideOver.quotientEquiv_symm_classOf
/--
info: 'TopComb.BurnsideOver.quotientEquiv_symm_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.quotientEquiv_symm_classOf

#check @TopComb.BurnsideOver.pointEquiv_push
/--
info: 'TopComb.BurnsideOver.pointEquiv_push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.pointEquiv_push

#check @TopComb.BurnsideOver.quotientEquiv_pull
/--
info: 'TopComb.BurnsideOver.quotientEquiv_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.quotientEquiv_pull

#check @TopComb.card_conjugates
/--
info: 'TopComb.card_conjugates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_conjugates

#check @TopComb.card_zpowers_isConjugate
/--
info: 'TopComb.card_zpowers_isConjugate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_zpowers_isConjugate

#check @TopComb.BurnsideRing.card_dvd_sum_generators_mark
/--
info: 'TopComb.BurnsideRing.card_dvd_sum_generators_mark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.card_dvd_sum_generators_mark

#check @TopComb.BurnsideRing.weylCard_dvd_sum_generators_mark
/--
info: 'TopComb.BurnsideRing.weylCard_dvd_sum_generators_mark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.weylCard_dvd_sum_generators_mark

#check @TopComb.BurnsideRing.quotientNormalHom_classOf
/--
info: 'TopComb.BurnsideRing.quotientNormalHom_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.quotientNormalHom_classOf

#check @TopComb.card_mulActionHom
/--
info: 'TopComb.card_mulActionHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_mulActionHom

#check @TopComb.MulInd.card_fixedPointsSet
/--
info: 'TopComb.MulInd.card_fixedPointsSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MulInd.card_fixedPointsSet

#check @TopComb.BurnsideRing.exists_ghostHom_eq_mulIndMark
/--
info: 'TopComb.BurnsideRing.exists_ghostHom_eq_mulIndMark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_ghostHom_eq_mulIndMark

#check @TopComb.BurnsideRing.mark_mulInd
/--
info: 'TopComb.BurnsideRing.mark_mulInd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mark_mulInd

#check @TopComb.BurnsideRing.mulInd_classOf
/--
info: 'TopComb.BurnsideRing.mulInd_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mulInd_classOf

#check @TopComb.BurnsideRing.mulInd_mul
/--
info: 'TopComb.BurnsideRing.mulInd_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mulInd_mul

#check @TopComb.BurnsideRing.mulInd_one
/--
info: 'TopComb.BurnsideRing.mulInd_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mulInd_one

#check @TopComb.BurnsideRing.normalFixedHom_surjective
/--
info: 'TopComb.BurnsideRing.normalFixedHom_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.normalFixedHom_surjective

#check @TopComb.BurnsideRing.ker_normalFixedHom
/--
info: 'TopComb.BurnsideRing.ker_normalFixedHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ker_normalFixedHom

#check @TopComb.bijective_isLocalizedModule_map
/--
info: 'TopComb.bijective_isLocalizedModule_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_isLocalizedModule_map

#check @TopComb.BurnsideRing.exists_mul_eq_zero_of_primeIdeal_ne
/--
info: 'TopComb.BurnsideRing.exists_mul_eq_zero_of_primeIdeal_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_mul_eq_zero_of_primeIdeal_ne

#check @TopComb.BurnsideRing.nontrivial_localizedModule_localization_iff
/--
info: 'TopComb.BurnsideRing.nontrivial_localizedModule_localization_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.nontrivial_localizedModule_localization_iff

#check @TopComb.BurnsideRing.restrict_offBlock_eq
/--
info: 'TopComb.BurnsideRing.restrict_offBlock_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.restrict_offBlock_eq

#check @TopComb.BurnsideRing.exists_familyQuotient_ringEquiv
/--
info: 'TopComb.BurnsideRing.exists_familyQuotient_ringEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_familyQuotient_ringEquiv

#check @TopComb.BurnsideRing.bijective_map_familyIdeal_subtype
/--
info: 'TopComb.BurnsideRing.bijective_map_familyIdeal_subtype' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.bijective_map_familyIdeal_subtype

#check @TopComb.BurnsideRing.bijective_map_familyQuotient_mkQ
/--
info: 'TopComb.BurnsideRing.bijective_map_familyQuotient_mkQ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.bijective_map_familyQuotient_mkQ

#check @TopComb.BurnsideRing.exists_mul_sub_mem
/--
info: 'TopComb.BurnsideRing.exists_mul_sub_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_mul_sub_mem

#check @TopComb.BurnsideRing.isLocalizedModule_familyQuotient
/--
info: 'TopComb.BurnsideRing.isLocalizedModule_familyQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isLocalizedModule_familyQuotient

#check @TopComb.bijective_toPiLocalized
/--
info: 'TopComb.bijective_toPiLocalized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_toPiLocalized

#check @TopComb.BurnsideRing.eq_primeIdeal_or_eq_ker
/--
info: 'TopComb.BurnsideRing.eq_primeIdeal_or_eq_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.eq_primeIdeal_or_eq_ker

#check @TopComb.BurnsideRing.exists_mul_eq_zero_of_isMaximal
/--
info: 'TopComb.BurnsideRing.exists_mul_eq_zero_of_isMaximal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_mul_eq_zero_of_isMaximal

#check @TopComb.BurnsideRing.bijective_toPiLocalized_burnside
/--
info: 'TopComb.BurnsideRing.bijective_toPiLocalized_burnside' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.bijective_toPiLocalized_burnside

#check @TopComb.BurnsideRing.subconjFamily
/--
info: 'TopComb.BurnsideRing.subconjFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.subconjFamily

#check @TopComb.BurnsideRing.primeFamily
/--
info: 'TopComb.BurnsideRing.primeFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.primeFamily

#check @TopComb.BurnsideRing.familyIdeal
/--
info: 'TopComb.BurnsideRing.familyIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.familyIdeal

#check @TopComb.BurnsideRing.FamilyQuotient
/--
info: 'TopComb.BurnsideRing.FamilyQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.FamilyQuotient
