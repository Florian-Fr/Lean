module

import TopComb.Algebra.LocalizedIntegers
import TopComb.Cech.InvolutionParity.CoefficientSequence
import TopComb.Cech.InvolutionParity.InvariantRank
import TopComb.Cech.InvolutionParity.LocalizedCoefficients
import TopComb.Cech.InvolutionParity.Parity
import TopComb.Cech.InvolutionParity.RestrictScalars
import TopComb.Cohomology.BorelInvolution.ClassifyingSpace
import TopComb.Cohomology.BorelInvolution.Complexes
import TopComb.Cohomology.BorelInvolution.FixedPoints
import TopComb.Cohomology.BorelInvolution.Localization
import TopComb.Cohomology.BorelInvolution.Reduction
import TopComb.Cohomology.BorelInvolution.TrivialAction

/-! Parity of fixed point dimensions of involutions and integral Borel cohomology of involutions:
each `#print axioms` is guarded to list only Lean's three standard axioms. -/

#check TopComb.isPrime_span_natCast
/--
info: 'TopComb.isPrime_span_natCast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrime_span_natCast

#check TopComb.LocalizedInt
/--
info: 'TopComb.LocalizedInt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalizedInt

#check TopComb.isUnit_localizedInt_of_not_dvd
/--
info: 'TopComb.isUnit_localizedInt_of_not_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isUnit_localizedInt_of_not_dvd

#check TopComb.natCast_mem_jacobson_localizedInt
/--
info: 'TopComb.natCast_mem_jacobson_localizedInt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natCast_mem_jacobson_localizedInt

#check TopComb.localizedReduction
/--
info: 'TopComb.localizedReduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localizedReduction

#check TopComb.localizedReduction_intCast
/--
info: 'TopComb.localizedReduction_intCast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localizedReduction_intCast

#check TopComb.exists_eq_nsmul_of_localizedReduction_eq_zero
/--
info: 'TopComb.exists_eq_nsmul_of_localizedReduction_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_nsmul_of_localizedReduction_eq_zero

#check TopComb.localizedInt_eq_zero_of_nsmul
/--
info: 'TopComb.localizedInt_eq_zero_of_nsmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localizedInt_eq_zero_of_nsmul

#check TopComb.Cech.coefficientMap_comp
/--
info: 'TopComb.Cech.coefficientMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coefficientMap_comp

#check TopComb.Cech.shortExact_cochains
/--
info: 'TopComb.Cech.shortExact_cochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.shortExact_cochains

#check TopComb.Cech.nerveConnecting
/--
info: 'TopComb.Cech.nerveConnecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveConnecting

#check TopComb.Cech.nerveConnecting_naturality
/--
info: 'TopComb.Cech.nerveConnecting_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveConnecting_naturality

#check TopComb.Cech.connectingNatTrans
/--
info: 'TopComb.Cech.connectingNatTrans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.connectingNatTrans

#check TopComb.Cech.coefficientConnecting
/--
info: 'TopComb.Cech.coefficientConnecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coefficientConnecting

#check TopComb.Cech.exact_coefficientMap_f_g
/--
info: 'TopComb.Cech.exact_coefficientMap_f_g' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_coefficientMap_f_g

#check TopComb.Cech.exact_coefficientMap_g_connecting
/--
info: 'TopComb.Cech.exact_coefficientMap_g_connecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_coefficientMap_g_connecting

#check TopComb.Cech.exact_connecting_coefficientMap_f
/--
info: 'TopComb.Cech.exact_connecting_coefficientMap_f' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_connecting_coefficientMap_f

#check TopComb.Cech.injective_coefficientMap_f_zero
/--
info: 'TopComb.Cech.injective_coefficientMap_f_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_coefficientMap_f_zero

#check TopComb.invariantsFinrank
/--
info: 'TopComb.invariantsFinrank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.invariantsFinrank

#check TopComb.finrank_invariants_eq_iff_sub_mem_torsion
/--
info: 'TopComb.finrank_invariants_eq_iff_sub_mem_torsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_invariants_eq_iff_sub_mem_torsion

#check TopComb.finrank_eq_finrank_of_transfer
/--
info: 'TopComb.finrank_eq_finrank_of_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_eq_finrank_of_transfer

#check TopComb.Cech.finrank_quotient_cohomology_eq_invariants
/--
info: 'TopComb.Cech.finrank_quotient_cohomology_eq_invariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_quotient_cohomology_eq_invariants

#check TopComb.Cech.finrank_int_le_finrank_mod
/--
info: 'TopComb.Cech.finrank_int_le_finrank_mod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_int_le_finrank_mod

#check TopComb.Cech.gradedEulerChar_of_isModCohomologyDisk
/--
info: 'TopComb.Cech.gradedEulerChar_of_isModCohomologyDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gradedEulerChar_of_isModCohomologyDisk

#check TopComb.Cech.cohomologyFG_quotient_of_card_eq_prime
/--
info: 'TopComb.Cech.cohomologyFG_quotient_of_card_eq_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyFG_quotient_of_card_eq_prime

#check TopComb.Cech.eulerChar_add_fixed_eq_sum_invariants
/--
info: 'TopComb.Cech.eulerChar_add_fixed_eq_sum_invariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_add_fixed_eq_sum_invariants

#check TopComb.forall_eq_iff_of_generator
/--
info: 'TopComb.forall_eq_iff_of_generator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_eq_iff_of_generator

#check TopComb.subsingleton_of_forall_eq_nsmul
/--
info: 'TopComb.subsingleton_of_forall_eq_nsmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_of_forall_eq_nsmul

#check TopComb.eq_zero_of_nsmul_eq_zero_of_divisible
/--
info: 'TopComb.eq_zero_of_nsmul_eq_zero_of_divisible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_nsmul_eq_zero_of_divisible

#check TopComb.mem_torsion_int_iff_exists_nsmul
/--
info: 'TopComb.mem_torsion_int_iff_exists_nsmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_torsion_int_iff_exists_nsmul

#check TopComb.exists_zsmul_add_zsmul_eq_zero
/--
info: 'TopComb.exists_zsmul_add_zsmul_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_zsmul_add_zsmul_eq_zero

#check TopComb.Cech.localizedCoeff
/--
info: 'TopComb.Cech.localizedCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.localizedCoeff

#check TopComb.Cech.localizedIntCoeff
/--
info: 'TopComb.Cech.localizedIntCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.localizedIntCoeff

#check TopComb.Cech.intToLocalized
/--
info: 'TopComb.Cech.intToLocalized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.intToLocalized

#check TopComb.Cech.localizedToMod
/--
info: 'TopComb.Cech.localizedToMod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.localizedToMod

#check TopComb.Cech.intToLocalized_comp_localizedToMod
/--
info: 'TopComb.Cech.intToLocalized_comp_localizedToMod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.intToLocalized_comp_localizedToMod

#check TopComb.Cech.localizedShortComplex
/--
info: 'TopComb.Cech.localizedShortComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.localizedShortComplex

#check TopComb.Cech.localizedShortComplex_shortExact
/--
info: 'TopComb.Cech.localizedShortComplex_shortExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.localizedShortComplex_shortExact

#check TopComb.Cech.subsingleton_modCoeff_of_isModCohomologyDisk
/--
info: 'TopComb.Cech.subsingleton_modCoeff_of_isModCohomologyDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_modCoeff_of_isModCohomologyDisk

#check TopComb.Cech.exists_nsmul_eq_of_isModCohomologyDisk
/--
info: 'TopComb.Cech.exists_nsmul_eq_of_isModCohomologyDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_nsmul_eq_of_isModCohomologyDisk

#check TopComb.Cech.eq_zero_of_prime_nsmul_eq_zero
/--
info: 'TopComb.Cech.eq_zero_of_prime_nsmul_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_prime_nsmul_eq_zero

#check TopComb.Cech.exists_eq_prime_nsmul_of_reduction
/--
info: 'TopComb.Cech.exists_eq_prime_nsmul_of_reduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_eq_prime_nsmul_of_reduction

#check TopComb.Cech.localizedCohomologyEquiv
/--
info: 'TopComb.Cech.localizedCohomologyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.localizedCohomologyEquiv

#check TopComb.Cech.subsingleton_localized_of_isModCohomologyDisk
/--
info: 'TopComb.Cech.subsingleton_localized_of_isModCohomologyDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_localized_of_isModCohomologyDisk

#check TopComb.Cech.localized_eq_zero_of_nsmul
/--
info: 'TopComb.Cech.localized_eq_zero_of_nsmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.localized_eq_zero_of_nsmul

#check TopComb.Cech.forall_smul_eq_iff_trivialModTorsion
/--
info: 'TopComb.Cech.forall_smul_eq_iff_trivialModTorsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.forall_smul_eq_iff_trivialModTorsion

#check TopComb.TrivialModTorsion
/--
info: 'TopComb.TrivialModTorsion' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialModTorsion

#check TopComb.invariantsFinrank_eq_iff_trivialModTorsion
/--
info: 'TopComb.invariantsFinrank_eq_iff_trivialModTorsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.invariantsFinrank_eq_iff_trivialModTorsion

#check TopComb.invariantsFinrank_le
/--
info: 'TopComb.invariantsFinrank_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.invariantsFinrank_le

#check TopComb.even_sub_iff_neg_one_pow_eq
/--
info: 'TopComb.even_sub_iff_neg_one_pow_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.even_sub_iff_neg_one_pow_eq

#check TopComb.Cech.eq_zero_of_nsmul_eq_zero_zero
/--
info: 'TopComb.Cech.eq_zero_of_nsmul_eq_zero_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_nsmul_eq_zero_zero

#check TopComb.Cech.finrank_cohomology_zero_pos
/--
info: 'TopComb.Cech.finrank_cohomology_zero_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_cohomology_zero_pos

#check TopComb.Cech.finrank_of_isModCohomologyDisk
/--
info: 'TopComb.Cech.finrank_of_isModCohomologyDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_of_isModCohomologyDisk

#check TopComb.Cech.finrank_of_isModCohomologySphere
/--
info: 'TopComb.Cech.finrank_of_isModCohomologySphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_of_isModCohomologySphere

#check TopComb.Cech.finrank_int_of_isModCohomologyDisk
/--
info: 'TopComb.Cech.finrank_int_of_isModCohomologyDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_int_of_isModCohomologyDisk

#check TopComb.Cech.even_sub_iff_trivialModTorsion
/--
info: 'TopComb.Cech.even_sub_iff_trivialModTorsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.even_sub_iff_trivialModTorsion

#check TopComb.Cech.odd_sub_iff_not_trivialModTorsion
/--
info: 'TopComb.Cech.odd_sub_iff_not_trivialModTorsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.odd_sub_iff_not_trivialModTorsion

#check TopComb.Cech.sphere_parity_iff_trivialModTorsion
/--
info: 'TopComb.Cech.sphere_parity_iff_trivialModTorsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sphere_parity_iff_trivialModTorsion

#check TopComb.Cech.restrictInt
/--
info: 'TopComb.Cech.restrictInt' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrictInt

#check TopComb.Cech.castChain
/--
info: 'TopComb.Cech.castChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.castChain

#check TopComb.Cech.castChain_apply
/--
info: 'TopComb.Cech.castChain_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.castChain_apply

#check TopComb.Cech.castChain_single
/--
info: 'TopComb.Cech.castChain_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.castChain_single

#check TopComb.Cech.castChain_smul
/--
info: 'TopComb.Cech.castChain_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.castChain_smul

#check TopComb.Cech.castChain_boundary
/--
info: 'TopComb.Cech.castChain_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.castChain_boundary

#check TopComb.Cech.castChain_map
/--
info: 'TopComb.Cech.castChain_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.castChain_map

#check TopComb.Cech.integralCochain
/--
info: 'TopComb.Cech.integralCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.integralCochain

#check TopComb.Cech.integralCochainLinear
/--
info: 'TopComb.Cech.integralCochainLinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.integralCochainLinear

#check TopComb.Cech.integralCochainMap
/--
info: 'TopComb.Cech.integralCochainMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.integralCochainMap

#check TopComb.Cech.bijective_integralCochainLinear
/--
info: 'TopComb.Cech.bijective_integralCochainLinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_integralCochainLinear

#check TopComb.Cech.isIso_integralCochainMap
/--
info: 'TopComb.Cech.isIso_integralCochainMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_integralCochainMap

#check TopComb.Cech.nerveIntegralCohomologyIso
/--
info: 'TopComb.Cech.nerveIntegralCohomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveIntegralCohomologyIso

#check TopComb.Cech.integralCochainMap_naturality
/--
info: 'TopComb.Cech.integralCochainMap_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.integralCochainMap_naturality

#check TopComb.Cech.nerveIntegralCohomologyIso_naturality
/--
info: 'TopComb.Cech.nerveIntegralCohomologyIso_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveIntegralCohomologyIso_naturality

#check TopComb.Cech.integralCohomologyNatIso
/--
info: 'TopComb.Cech.integralCohomologyNatIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.integralCohomologyNatIso

#check TopComb.Cech.integralCohomologyIso
/--
info: 'TopComb.Cech.integralCohomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.integralCohomologyIso

#check TopComb.Cech.map_toCohomology_integralCohomologyIso_hom
/--
info: 'TopComb.Cech.map_toCohomology_integralCohomologyIso_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.map_toCohomology_integralCohomologyIso_hom

#check TopComb.Cech.integralCohomologyIso_naturality
/--
info: 'TopComb.Cech.integralCohomologyIso_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.integralCohomologyIso_naturality

#check TopComb.BorelInvolution.transferC
/--
info: 'TopComb.BorelInvolution.transferC' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.transferC

#check TopComb.BorelInvolution.values_transferC
/--
info: 'TopComb.BorelInvolution.values_transferC' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.values_transferC

#check TopComb.BorelInvolution.transferC_d
/--
info: 'TopComb.BorelInvolution.transferC_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.transferC_d

#check TopComb.BorelInvolution.transferC_pullC
/--
info: 'TopComb.BorelInvolution.transferC_pullC' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.transferC_pullC

#check TopComb.BorelInvolution.two_nsmul_eq_zero
/--
info: 'TopComb.BorelInvolution.two_nsmul_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.two_nsmul_eq_zero

#check TopComb.BorelInvolution.eq_zero_or_eq_classT
/--
info: 'TopComb.BorelInvolution.eq_zero_or_eq_classT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.eq_zero_or_eq_classT

#check TopComb.BorelInvolution.classT_ne_zero
/--
info: 'TopComb.BorelInvolution.classT_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.classT_ne_zero

#check TopComb.BorelInvolution.classT_cup_eq_zero
/--
info: 'TopComb.BorelInvolution.classT_cup_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.classT_cup_eq_zero

#check TopComb.BorelInvolution.TotalBase
/--
info: 'TopComb.BorelInvolution.TotalBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.TotalBase

#check TopComb.BorelInvolution.inclBase
/--
info: 'TopComb.BorelInvolution.inclBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.inclBase

#check TopComb.BorelInvolution.toLaurent
/--
info: 'TopComb.BorelInvolution.toLaurent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.toLaurent

#check TopComb.BorelInvolution.toLaurent_incl
/--
info: 'TopComb.BorelInvolution.toLaurent_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.toLaurent_incl

#check TopComb.BorelInvolution.toLaurent_cup
/--
info: 'TopComb.BorelInvolution.toLaurent_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.toLaurent_cup

#check TopComb.BorelInvolution.toLaurent_classT
/--
info: 'TopComb.BorelInvolution.toLaurent_classT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.toLaurent_classT

#check TopComb.BorelInvolution.mulT
/--
info: 'TopComb.BorelInvolution.mulT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.mulT

#check TopComb.BorelInvolution.mulT_incl
/--
info: 'TopComb.BorelInvolution.mulT_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.mulT_incl

#check TopComb.BorelInvolution.toLaurent_mulT
/--
info: 'TopComb.BorelInvolution.toLaurent_mulT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.toLaurent_mulT

#check TopComb.BorelInvolution.coeff_smul_T
/--
info: 'TopComb.BorelInvolution.coeff_smul_T' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.coeff_smul_T

#check TopComb.BorelInvolution.toLaurent_eq_zero_iff
/--
info: 'TopComb.BorelInvolution.toLaurent_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.toLaurent_eq_zero_iff

#check TopComb.BorelInvolution.exists_evR_eq
/--
info: 'TopComb.BorelInvolution.exists_evR_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.exists_evR_eq

#check TopComb.BorelInvolution.exists_toLaurent_eq
/--
info: 'TopComb.BorelInvolution.exists_toLaurent_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.exists_toLaurent_eq

#check TopComb.BorelInvolution.t2Space_of_univ
/--
info: 'TopComb.BorelInvolution.t2Space_of_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.t2Space_of_univ

#check TopComb.BorelInvolution.taut_and_finiteType
/--
info: 'TopComb.BorelInvolution.taut_and_finiteType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.taut_and_finiteType

#check TopComb.BorelInvolution.powersT
/--
info: 'TopComb.BorelInvolution.powersT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.powersT

#check TopComb.BorelInvolution.evR_one
/--
info: 'TopComb.BorelInvolution.evR_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.evR_one

#check TopComb.BorelInvolution.evR_powers
/--
info: 'TopComb.BorelInvolution.evR_powers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.evR_powers

#check TopComb.BorelInvolution.exists_mem_powersT
/--
info: 'TopComb.BorelInvolution.exists_mem_powersT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.exists_mem_powersT

#check TopComb.BorelInvolution.actionR_mul
/--
info: 'TopComb.BorelInvolution.actionR_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.actionR_mul

#check TopComb.BorelInvolution.TotalBorelR
/--
info: 'TopComb.BorelInvolution.TotalBorelR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.TotalBorelR

#check TopComb.BorelInvolution.relations
/--
info: 'TopComb.BorelInvolution.relations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.relations

#check TopComb.BorelInvolution.Special
/--
info: 'TopComb.BorelInvolution.Special' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.Special

#check TopComb.BorelInvolution.special
/--
info: 'TopComb.BorelInvolution.special' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.special

#check TopComb.BorelInvolution.special_actionR
/--
info: 'TopComb.BorelInvolution.special_actionR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.special_actionR

#check TopComb.BorelInvolution.special_powers
/--
info: 'TopComb.BorelInvolution.special_powers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.special_powers

#check TopComb.BorelInvolution.special_classT
/--
info: 'TopComb.BorelInvolution.special_classT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.special_classT

#check TopComb.BorelInvolution.liftSpecial
/--
info: 'TopComb.BorelInvolution.liftSpecial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.liftSpecial

#check TopComb.BorelInvolution.liftSpecial_special
/--
info: 'TopComb.BorelInvolution.liftSpecial_special' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.liftSpecial_special

#check TopComb.BorelInvolution.exists_special_add
/--
info: 'TopComb.BorelInvolution.exists_special_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.exists_special_add

#check TopComb.BorelInvolution.exists_special_eq
/--
info: 'TopComb.BorelInvolution.exists_special_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.exists_special_eq

#check TopComb.BorelInvolution.smul_fixedSet
/--
info: 'TopComb.BorelInvolution.smul_fixedSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.smul_fixedSet

#check TopComb.BorelInvolution.resR
/--
info: 'TopComb.BorelInvolution.resR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.resR

#check TopComb.BorelInvolution.resR_actionR
/--
info: 'TopComb.BorelInvolution.resR_actionR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.resR_actionR

#check TopComb.BorelInvolution.fixedPart
/--
info: 'TopComb.BorelInvolution.fixedPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.fixedPart

#check TopComb.BorelInvolution.fixedPart_apply
/--
info: 'TopComb.BorelInvolution.fixedPart_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.fixedPart_apply

#check TopComb.BorelInvolution.evenPart_smul
/--
info: 'TopComb.BorelInvolution.evenPart_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.evenPart_smul

#check TopComb.BorelInvolution.fixedPart_actionR
/--
info: 'TopComb.BorelInvolution.fixedPart_actionR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.fixedPart_actionR

#check TopComb.BorelInvolution.toFixedPoints
/--
info: 'TopComb.BorelInvolution.toFixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.toFixedPoints

#check TopComb.BorelInvolution.toFixedPoints_special
/--
info: 'TopComb.BorelInvolution.toFixedPoints_special' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.toFixedPoints_special

#check TopComb.BorelInvolution.exists_powersT_action_eq_zero
/--
info: 'TopComb.BorelInvolution.exists_powersT_action_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.exists_powersT_action_eq_zero

#check TopComb.BorelInvolution.exists_resR_eq
/--
info: 'TopComb.BorelInvolution.exists_resR_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.exists_resR_eq

#check TopComb.BorelInvolution.special_eq_zero
/--
info: 'TopComb.BorelInvolution.special_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.special_eq_zero

#check TopComb.BorelInvolution.fixedPart_component
/--
info: 'TopComb.BorelInvolution.fixedPart_component' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.fixedPart_component

#check TopComb.BorelInvolution.fixedPart_eq_zero_of_add
/--
info: 'TopComb.BorelInvolution.fixedPart_eq_zero_of_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.fixedPart_eq_zero_of_add

#check TopComb.BorelInvolution.exists_fixedPart_eq
/--
info: 'TopComb.BorelInvolution.exists_fixedPart_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.exists_fixedPart_eq

#check TopComb.BorelInvolution.injective_toFixedPoints
/--
info: 'TopComb.BorelInvolution.injective_toFixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.injective_toFixedPoints

#check TopComb.BorelInvolution.surjective_toFixedPoints
/--
info: 'TopComb.BorelInvolution.surjective_toFixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.surjective_toFixedPoints

#check TopComb.localizedResidueTwo
/--
info: 'TopComb.localizedResidueTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localizedResidueTwo

#check TopComb.BorelInvolution.ordinaryCup
/--
info: 'TopComb.BorelInvolution.ordinaryCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.ordinaryCup

#check TopComb.BorelInvolution.ordinaryCup_incl
/--
info: 'TopComb.BorelInvolution.ordinaryCup_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.ordinaryCup_incl

#check TopComb.BorelInvolution.cupH_map
/--
info: 'TopComb.BorelInvolution.cupH_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.cupH_map

#check TopComb.BorelInvolution.action_fromFiber
/--
info: 'TopComb.BorelInvolution.action_fromFiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.action_fromFiber

#check TopComb.BorelInvolution.contract_cup
/--
info: 'TopComb.BorelInvolution.contract_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.contract_cup

#check TopComb.BorelInvolution.bot_mem_borelFamily_powersT
/--
info: 'TopComb.BorelInvolution.bot_mem_borelFamily_powersT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.bot_mem_borelFamily_powersT

#check TopComb.BorelInvolution.isFiniteSType_powersT
/--
info: 'TopComb.BorelInvolution.isFiniteSType_powersT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.isFiniteSType_powersT

#check TopComb.BorelInvolution.fixedPointsEquiv
/--
info: 'TopComb.BorelInvolution.fixedPointsEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.fixedPointsEquiv

#check TopComb.BorelInvolution.fixedPointsEquiv_special
/--
info: 'TopComb.BorelInvolution.fixedPointsEquiv_special' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.fixedPointsEquiv_special

#check TopComb.BorelInvolution.fixedPointsEquiv_component
/--
info: 'TopComb.BorelInvolution.fixedPointsEquiv_component' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.fixedPointsEquiv_component

#check TopComb.BorelInvolution.fixedPointsEval
/--
info: 'TopComb.BorelInvolution.fixedPointsEval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.fixedPointsEval

#check TopComb.BorelInvolution.fixedPointsEval_special
/--
info: 'TopComb.BorelInvolution.fixedPointsEval_special' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.fixedPointsEval_special

#check TopComb.BorelInvolution.fixedPointsEval_apply
/--
info: 'TopComb.BorelInvolution.fixedPointsEval_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.fixedPointsEval_apply

#check TopComb.BorelInvolution.bijective_id_add_squareTotal
/--
info: 'TopComb.BorelInvolution.bijective_id_add_squareTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.bijective_id_add_squareTotal

#check TopComb.BorelInvolution.bijective_fixedPointsEval
/--
info: 'TopComb.BorelInvolution.bijective_fixedPointsEval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.bijective_fixedPointsEval

#check TopComb.BorelInvolution.fixedPointsEval_cup
/--
info: 'TopComb.BorelInvolution.fixedPointsEval_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.fixedPointsEval_cup

#check TopComb.BorelInvolution.squareTotal_ordinaryCup
/--
info: 'TopComb.BorelInvolution.squareTotal_ordinaryCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.squareTotal_ordinaryCup

#check TopComb.BorelInvolution.toFixedPoints_cup
/--
info: 'TopComb.BorelInvolution.toFixedPoints_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.toFixedPoints_cup

#check TopComb.ResidueTwo
/--
info: 'TopComb.ResidueTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo

#check TopComb.intResidueTwo
/--
info: 'TopComb.intResidueTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intResidueTwo

#check TopComb.ResidueTwo.Cochains
/--
info: 'TopComb.ResidueTwo.Cochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.Cochains

#check TopComb.ResidueTwo.Coho
/--
info: 'TopComb.ResidueTwo.Coho' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.Coho

#check TopComb.ResidueTwo.values
/--
info: 'TopComb.ResidueTwo.values' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.values

#check TopComb.ResidueTwo.ext_values
/--
info: 'TopComb.ResidueTwo.ext_values' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.ext_values

#check TopComb.ResidueTwo.values_d
/--
info: 'TopComb.ResidueTwo.values_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.values_d

#check TopComb.ResidueTwo.values_smul
/--
info: 'TopComb.ResidueTwo.values_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.values_smul

#check TopComb.ResidueTwo.d_d
/--
info: 'TopComb.ResidueTwo.d_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.d_d

#check TopComb.ResidueTwo.cls
/--
info: 'TopComb.ResidueTwo.cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.cls

#check TopComb.ResidueTwo.exists_cls
/--
info: 'TopComb.ResidueTwo.exists_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.exists_cls

#check TopComb.ResidueTwo.cls_eq_iff
/--
info: 'TopComb.ResidueTwo.cls_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.cls_eq_iff

#check TopComb.ResidueTwo.cls_congr
/--
info: 'TopComb.ResidueTwo.cls_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.cls_congr

#check TopComb.ResidueTwo.cls_add
/--
info: 'TopComb.ResidueTwo.cls_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.cls_add

#check TopComb.ResidueTwo.cls_smul
/--
info: 'TopComb.ResidueTwo.cls_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.cls_smul

#check TopComb.ResidueTwo.cls_eq_zero
/--
info: 'TopComb.ResidueTwo.cls_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.cls_eq_zero

#check TopComb.ResidueTwo.pullC
/--
info: 'TopComb.ResidueTwo.pullC' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.pullC

#check TopComb.ResidueTwo.values_pullC
/--
info: 'TopComb.ResidueTwo.values_pullC' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.values_pullC

#check TopComb.ResidueTwo.d_pullC
/--
info: 'TopComb.ResidueTwo.d_pullC' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.d_pullC

#check TopComb.ResidueTwo.pullC_zero
/--
info: 'TopComb.ResidueTwo.pullC_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.pullC_zero

#check TopComb.ResidueTwo.map_cls
/--
info: 'TopComb.ResidueTwo.map_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.map_cls

#check TopComb.ResidueTwo.cupC
/--
info: 'TopComb.ResidueTwo.cupC' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.cupC

#check TopComb.ResidueTwo.values_cupC
/--
info: 'TopComb.ResidueTwo.values_cupC' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.values_cupC

#check TopComb.ResidueTwo.cupC_zero_left
/--
info: 'TopComb.ResidueTwo.cupC_zero_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.cupC_zero_left

#check TopComb.ResidueTwo.cupC_zero_right
/--
info: 'TopComb.ResidueTwo.cupC_zero_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.cupC_zero_right

#check TopComb.ResidueTwo.d_cupC
/--
info: 'TopComb.ResidueTwo.d_cupC' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.d_cupC

#check TopComb.ResidueTwo.cupH
/--
info: 'TopComb.ResidueTwo.cupH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.cupH

#check TopComb.ResidueTwo.d_cupC_eq_zero
/--
info: 'TopComb.ResidueTwo.d_cupC_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.d_cupC_eq_zero

#check TopComb.ResidueTwo.cup_cls
/--
info: 'TopComb.ResidueTwo.cup_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.cup_cls

#check TopComb.ResidueTwo.eq_of_two_nsmul_eq
/--
info: 'TopComb.ResidueTwo.eq_of_two_nsmul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.eq_of_two_nsmul_eq

#check TopComb.ResidueTwo.redC
/--
info: 'TopComb.ResidueTwo.redC' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.redC

#check TopComb.ResidueTwo.values_redC
/--
info: 'TopComb.ResidueTwo.values_redC' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.values_redC

#check TopComb.ResidueTwo.redC_d
/--
info: 'TopComb.ResidueTwo.redC_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.redC_d

#check TopComb.ResidueTwo.redC_d'
/--
info: 'TopComb.ResidueTwo.redC_d'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.redC_d'

#check TopComb.ResidueTwo.redC_pullC
/--
info: 'TopComb.ResidueTwo.redC_pullC' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.redC_pullC

#check TopComb.ResidueTwo.redC_cupC
/--
info: 'TopComb.ResidueTwo.redC_cupC' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.redC_cupC

#check TopComb.ResidueTwo.exists_redC
/--
info: 'TopComb.ResidueTwo.exists_redC' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.exists_redC

#check TopComb.ResidueTwo.exists_two_nsmul
/--
info: 'TopComb.ResidueTwo.exists_two_nsmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.exists_two_nsmul

#check TopComb.ResidueTwo.redC_two_nsmul
/--
info: 'TopComb.ResidueTwo.redC_two_nsmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.redC_two_nsmul

#check TopComb.ResidueTwo.d_redC_eq_zero
/--
info: 'TopComb.ResidueTwo.d_redC_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.d_redC_eq_zero

#check TopComb.ResidueTwo.cls_redC_congr
/--
info: 'TopComb.ResidueTwo.cls_redC_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.cls_redC_congr

#check TopComb.ResidueTwo.reduce
/--
info: 'TopComb.ResidueTwo.reduce' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.reduce

#check TopComb.ResidueTwo.reduce_cls
/--
info: 'TopComb.ResidueTwo.reduce_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.reduce_cls

#check TopComb.ResidueTwo.reduce_map
/--
info: 'TopComb.ResidueTwo.reduce_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.reduce_map

#check TopComb.ResidueTwo.reduce_cup
/--
info: 'TopComb.ResidueTwo.reduce_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.reduce_cup

#check TopComb.ResidueTwo.reduce_smul
/--
info: 'TopComb.ResidueTwo.reduce_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.reduce_smul

#check TopComb.ResidueTwo.exists_eq_two_nsmul
/--
info: 'TopComb.ResidueTwo.exists_eq_two_nsmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.exists_eq_two_nsmul

#check TopComb.ResidueTwo.exists_half
/--
info: 'TopComb.ResidueTwo.exists_half' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.exists_half

#check TopComb.ResidueTwo.d_half
/--
info: 'TopComb.ResidueTwo.d_half' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.d_half

#check TopComb.ResidueTwo.cls_half_congr
/--
info: 'TopComb.ResidueTwo.cls_half_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.cls_half_congr

#check TopComb.ResidueTwo.exists_lift
/--
info: 'TopComb.ResidueTwo.exists_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.exists_lift

#check TopComb.ResidueTwo.d_redC_of_half
/--
info: 'TopComb.ResidueTwo.d_redC_of_half' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.d_redC_of_half

#check TopComb.ResidueTwo.bockstein
/--
info: 'TopComb.ResidueTwo.bockstein' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.bockstein

#check TopComb.ResidueTwo.bockstein_cls
/--
info: 'TopComb.ResidueTwo.bockstein_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.bockstein_cls

#check TopComb.ResidueTwo.bockstein_map
/--
info: 'TopComb.ResidueTwo.bockstein_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.bockstein_map

#check TopComb.ResidueTwo.two_nsmul_bockstein
/--
info: 'TopComb.ResidueTwo.two_nsmul_bockstein' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.two_nsmul_bockstein

#check TopComb.ResidueTwo.bockstein_reduce
/--
info: 'TopComb.ResidueTwo.bockstein_reduce' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.bockstein_reduce

#check TopComb.ResidueTwo.square
/--
info: 'TopComb.ResidueTwo.square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.square

#check TopComb.ResidueTwo.square_apply
/--
info: 'TopComb.ResidueTwo.square_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.square_apply

#check TopComb.ResidueTwo.square_map
/--
info: 'TopComb.ResidueTwo.square_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.square_map

#check TopComb.ResidueTwo.square_reduce
/--
info: 'TopComb.ResidueTwo.square_reduce' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.square_reduce

#check TopComb.ResidueTwo.square_square
/--
info: 'TopComb.ResidueTwo.square_square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.square_square

#check TopComb.ResidueTwo.nsmul_cupC_left
/--
info: 'TopComb.ResidueTwo.nsmul_cupC_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.nsmul_cupC_left

#check TopComb.ResidueTwo.nsmul_cupC_right
/--
info: 'TopComb.ResidueTwo.nsmul_cupC_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.nsmul_cupC_right

#check TopComb.ResidueTwo.square_cup
/--
info: 'TopComb.ResidueTwo.square_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.square_cup

#check TopComb.ResidueTwo.square_one
/--
info: 'TopComb.ResidueTwo.square_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ResidueTwo.square_one

#check TopComb.BorelInvolution.classT
/--
info: 'TopComb.BorelInvolution.classT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.classT

#check TopComb.BorelInvolution.reduce_classT
/--
info: 'TopComb.BorelInvolution.reduce_classT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.reduce_classT

#check TopComb.BorelInvolution.two_nsmul_classT
/--
info: 'TopComb.BorelInvolution.two_nsmul_classT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.two_nsmul_classT

#check TopComb.BorelInvolution.cup_self_ne_zero
/--
info: 'TopComb.BorelInvolution.cup_self_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.cup_self_ne_zero

#check TopComb.BorelInvolution.ev
/--
info: 'TopComb.BorelInvolution.ev' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.ev

#check TopComb.BorelInvolution.ev_s
/--
info: 'TopComb.BorelInvolution.ev_s' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.ev_s

#check TopComb.BorelInvolution.ev_cup
/--
info: 'TopComb.BorelInvolution.ev_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.ev_cup

#check TopComb.BorelInvolution.ev_sPow
/--
info: 'TopComb.BorelInvolution.ev_sPow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.ev_sPow

#check TopComb.BorelInvolution.eq_ev_smul
/--
info: 'TopComb.BorelInvolution.eq_ev_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.eq_ev_smul

#check TopComb.BorelInvolution.ev_square
/--
info: 'TopComb.BorelInvolution.ev_square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.ev_square

#check TopComb.BorelInvolution.evEven
/--
info: 'TopComb.BorelInvolution.evEven' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.evEven

#check TopComb.BorelInvolution.evOdd
/--
info: 'TopComb.BorelInvolution.evOdd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.evOdd

#check TopComb.BorelInvolution.evEven_square
/--
info: 'TopComb.BorelInvolution.evEven_square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.evEven_square

#check TopComb.BorelInvolution.reduce_eq_zero_of_odd
/--
info: 'TopComb.BorelInvolution.reduce_eq_zero_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.reduce_eq_zero_of_odd

#check TopComb.BorelInvolution.evR
/--
info: 'TopComb.BorelInvolution.evR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.evR

#check TopComb.BorelInvolution.evR_apply
/--
info: 'TopComb.BorelInvolution.evR_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.evR_apply

#check TopComb.BorelInvolution.evR_classT
/--
info: 'TopComb.BorelInvolution.evR_classT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.evR_classT

#check TopComb.BorelInvolution.evR_of_odd
/--
info: 'TopComb.BorelInvolution.evR_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.evR_of_odd

#check TopComb.BorelInvolution.evR_cup
/--
info: 'TopComb.BorelInvolution.evR_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.evR_cup

#check TopComb.BorelInvolution.reduce_eq_zero_of_evR
/--
info: 'TopComb.BorelInvolution.reduce_eq_zero_of_evR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.reduce_eq_zero_of_evR

#check TopComb.BorelInvolution.actionR
/--
info: 'TopComb.BorelInvolution.actionR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.actionR

#check TopComb.BorelInvolution.reduce_actionR
/--
info: 'TopComb.BorelInvolution.reduce_actionR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.reduce_actionR

#check TopComb.BorelInvolution.squareTotal
/--
info: 'TopComb.BorelInvolution.squareTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.squareTotal

#check TopComb.BorelInvolution.squareTotal_incl
/--
info: 'TopComb.BorelInvolution.squareTotal_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.squareTotal_incl

#check TopComb.BorelInvolution.squareTotal_squareTotal
/--
info: 'TopComb.BorelInvolution.squareTotal_squareTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.squareTotal_squareTotal

#check TopComb.BorelInvolution.contract_square
/--
info: 'TopComb.BorelInvolution.contract_square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.contract_square

#check TopComb.BorelInvolution.contract_ev
/--
info: 'TopComb.BorelInvolution.contract_ev' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.contract_ev

#check TopComb.BorelInvolution.injective_contract_ev
/--
info: 'TopComb.BorelInvolution.injective_contract_ev' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.injective_contract_ev

#check TopComb.BorelInvolution.evenPart
/--
info: 'TopComb.BorelInvolution.evenPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.evenPart

#check TopComb.BorelInvolution.evenPart_apply
/--
info: 'TopComb.BorelInvolution.evenPart_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.evenPart_apply

#check TopComb.BorelInvolution.contract_evOdd_reduce
/--
info: 'TopComb.BorelInvolution.contract_evOdd_reduce' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.contract_evOdd_reduce

#check TopComb.BorelInvolution.contract_eta_reduce
/--
info: 'TopComb.BorelInvolution.contract_eta_reduce' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.contract_eta_reduce

#check TopComb.BorelInvolution.classT_action_eq_zero
/--
info: 'TopComb.BorelInvolution.classT_action_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.classT_action_eq_zero

#check TopComb.BorelInvolution.evenPart_bockstein
/--
info: 'TopComb.BorelInvolution.evenPart_bockstein' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.evenPart_bockstein

#check TopComb.BorelInvolution.evenPart_actionR
/--
info: 'TopComb.BorelInvolution.evenPart_actionR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.evenPart_actionR

#check TopComb.BorelInvolution.evenPart_component
/--
info: 'TopComb.BorelInvolution.evenPart_component' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelInvolution.evenPart_component
