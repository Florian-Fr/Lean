module

import TopComb.Cech.Acyclic

/-! # Axiom audit of the library: acyclicity of orbit spaces in Čech cohomology

Prints the statements on the coefficient sequence `0 → ℤ → ℤ → ℤ_q → 0` in Čech cohomology (the
Bockstein map and its exact sequence, and `Ȟ(X, A; 𝔽_q)` from integral cochains) and on the
acyclicity of orbit spaces of finite groups (Theorem III.7.12 of Bredon's *Introduction to Compact
Transformation Groups*, with mod `p` acyclicity for groups of order `p`, `p`-groups and finite
groups), and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CechAcyclic.lean`. -/

#check TopComb.Smith.cohomologyMap_comp_homologyMap_linearYonedaObjMap
/-- info: 'TopComb.Smith.cohomologyMap_comp_homologyMap_linearYonedaObjMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyMap_comp_homologyMap_linearYonedaObjMap

#check TopComb.Cech.coefficientNatTrans
/-- info: 'TopComb.Cech.coefficientNatTrans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coefficientNatTrans

#check TopComb.Cech.coefficientMap
/-- info: 'TopComb.Cech.coefficientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coefficientMap

#check TopComb.Cech.toCohomology_coefficientMap
/-- info: 'TopComb.Cech.toCohomology_coefficientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomology_coefficientMap

#check TopComb.Cech.cohomologyMap_comp_coefficientMap
/-- info: 'TopComb.Cech.cohomologyMap_comp_coefficientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_comp_coefficientMap

#check TopComb.Cech.coefficientMap_nsmul_id
/-- info: 'TopComb.Cech.coefficientMap_nsmul_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coefficientMap_nsmul_id

#check TopComb.Cech.intCoeff
/-- info: 'TopComb.Cech.intCoeff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.intCoeff

#check TopComb.Cech.modCoeff
/-- info: 'TopComb.Cech.modCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.modCoeff

#check TopComb.Cech.reductionLinear
/-- info: 'TopComb.Cech.reductionLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reductionLinear

#check TopComb.Cech.reductionCoeff
/-- info: 'TopComb.Cech.reductionCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reductionCoeff

#check TopComb.Cech.reductionCoeff_apply
/-- info: 'TopComb.Cech.reductionCoeff_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reductionCoeff_apply

#check TopComb.Cech.coeffShortComplex
/-- info: 'TopComb.Cech.coeffShortComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coeffShortComplex

#check TopComb.Cech.coeffShortComplex_shortExact
/-- info: 'TopComb.Cech.coeffShortComplex_shortExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coeffShortComplex_shortExact

#check TopComb.Cech.projective_relChainComplex_X
/-- info: 'TopComb.Cech.projective_relChainComplex_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.projective_relChainComplex_X

#check TopComb.Cech.cochainCoeffShortExact
/-- info: 'TopComb.Cech.cochainCoeffShortExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cochainCoeffShortExact

#check TopComb.Cech.nerveBockstein
/-- info: 'TopComb.Cech.nerveBockstein' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveBockstein

#check TopComb.Cech.nerveBockstein_naturality
/-- info: 'TopComb.Cech.nerveBockstein_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveBockstein_naturality

#check TopComb.Cech.bocksteinNatTrans
/-- info: 'TopComb.Cech.bocksteinNatTrans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bocksteinNatTrans

#check TopComb.Cech.bockstein
/-- info: 'TopComb.Cech.bockstein' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bockstein

#check TopComb.Cech.exact_coefficientMap_mul_reduction
/-- info: 'TopComb.Cech.exact_coefficientMap_mul_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_coefficientMap_mul_reduction

#check TopComb.Cech.exact_coefficientMap_reduction_bockstein
/-- info: 'TopComb.Cech.exact_coefficientMap_reduction_bockstein' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_coefficientMap_reduction_bockstein

#check TopComb.Cech.exact_bockstein_coefficientMap_mul
/-- info: 'TopComb.Cech.exact_bockstein_coefficientMap_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_bockstein_coefficientMap_mul

#check TopComb.Cech.injective_coefficientMap_mul_zero
/-- info: 'TopComb.Cech.injective_coefficientMap_mul_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_coefficientMap_mul_zero

#check TopComb.Cech.coefficientMap_mul_apply
/-- info: 'TopComb.Cech.coefficientMap_mul_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coefficientMap_mul_apply

#check TopComb.Cech.reduction_map
/-- info: 'TopComb.Cech.reduction_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reduction_map

#check TopComb.Cech.reduction_smul
/-- info: 'TopComb.Cech.reduction_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reduction_smul

#check TopComb.Cech.reductionCochain
/-- info: 'TopComb.Cech.reductionCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reductionCochain

#check TopComb.Cech.reductionCochain_apply
/-- info: 'TopComb.Cech.reductionCochain_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reductionCochain_apply

#check TopComb.Cech.cochainReductionLinear
/-- info: 'TopComb.Cech.cochainReductionLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cochainReductionLinear

#check TopComb.Cech.cochainReduction
/-- info: 'TopComb.Cech.cochainReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cochainReduction

#check TopComb.Cech.bijective_cochainReductionLinear
/-- info: 'TopComb.Cech.bijective_cochainReductionLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cochainReductionLinear

#check TopComb.Cech.isIso_cochainReduction
/-- info: 'TopComb.Cech.isIso_cochainReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cochainReduction

#check TopComb.Cech.nerveModCohomologyIso
/-- info: 'TopComb.Cech.nerveModCohomologyIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveModCohomologyIso

#check TopComb.Cech.cochainReduction_naturality
/-- info: 'TopComb.Cech.cochainReduction_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cochainReduction_naturality

#check TopComb.Cech.nerveModCohomologyIso_naturality
/-- info: 'TopComb.Cech.nerveModCohomologyIso_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveModCohomologyIso_naturality

#check TopComb.Cech.modCohomologyNatIso
/-- info: 'TopComb.Cech.modCohomologyNatIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.modCohomologyNatIso

#check TopComb.Cech.modCohomologyIso
/-- info: 'TopComb.Cech.modCohomologyIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.modCohomologyIso

#check TopComb.Cech.map_toCohomology_modCohomologyIso_hom
/-- info: 'TopComb.Cech.map_toCohomology_modCohomologyIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.map_toCohomology_modCohomologyIso_hom

#check TopComb.Cech.modCohomologyIso_naturality
/-- info: 'TopComb.Cech.modCohomologyIso_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.modCohomologyIso_naturality

#check TopComb.Cech.t2Space_orbitRel_quotient_of_finite
/-- info: 'TopComb.Cech.t2Space_orbitRel_quotient_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.t2Space_orbitRel_quotient_of_finite

#check TopComb.Cech.paracompactSpace_orbitRel_quotient_of_finite
/-- info: 'TopComb.Cech.paracompactSpace_orbitRel_quotient_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.paracompactSpace_orbitRel_quotient_of_finite

#check TopComb.Cech.continuousConstSMul_quotient_orbitRel
/-- info: 'TopComb.Cech.continuousConstSMul_quotient_orbitRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuousConstSMul_quotient_orbitRel

#check TopComb.Cech.quotientQuotientHomeomorph
/-- info: 'TopComb.Cech.quotientQuotientHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotientQuotientHomeomorph

#check TopComb.Cech.quotientHomeomorphOfSubsingleton
/-- info: 'TopComb.Cech.quotientHomeomorphOfSubsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotientHomeomorphOfSubsingleton

#check TopComb.Cech.quotient_isModCohomologyDisk_of_card_eq_prime
/-- info: 'TopComb.Cech.quotient_isModCohomologyDisk_of_card_eq_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotient_isModCohomologyDisk_of_card_eq_prime

#check TopComb.Cech.nonempty_of_isModCohomologyDisk
/-- info: 'TopComb.Cech.nonempty_of_isModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_of_isModCohomologyDisk

#check TopComb.Cech.quotient_isModCohomologyDisk_of_card
/-- info: 'TopComb.Cech.quotient_isModCohomologyDisk_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotient_isModCohomologyDisk_of_card

#check TopComb.Cech.quotient_isModCohomologyDisk_of_isPGroup
/-- info: 'TopComb.Cech.quotient_isModCohomologyDisk_of_isPGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotient_isModCohomologyDisk_of_isPGroup

#check TopComb.Cech.quotient_isModCohomologyDisk
/-- info: 'TopComb.Cech.quotient_isModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotient_isModCohomologyDisk

#check TopComb.Cech.subsingleton_vertex_point
/-- info: 'TopComb.Cech.subsingleton_vertex_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_vertex_point

#check TopComb.Cech.isZero_cohomology_point
/-- info: 'TopComb.Cech.isZero_cohomology_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isZero_cohomology_point

#check TopComb.Cech.rankENat_cohomology_point_le
/-- info: 'TopComb.Cech.rankENat_cohomology_point_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rankENat_cohomology_point_le

#check TopComb.Cech.pointCohomologyMap
/-- info: 'TopComb.Cech.pointCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pointCohomologyMap

#check TopComb.Cech.mono_pointCohomologyMap
/-- info: 'TopComb.Cech.mono_pointCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mono_pointCohomologyMap

#check TopComb.Cech.IsAcyclic
/-- info: 'TopComb.Cech.IsAcyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclic

#check TopComb.Cech.surjective_reduction_of_subsingleton
/-- info: 'TopComb.Cech.surjective_reduction_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_reduction_of_subsingleton

#check TopComb.Cech.rankENat_cohomology_eq_zero_of_subsingleton
/-- info: 'TopComb.Cech.rankENat_cohomology_eq_zero_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rankENat_cohomology_eq_zero_of_subsingleton

#check TopComb.Cech.subsingleton_of_rankENat_cohomology_eq_zero
/-- info: 'TopComb.Cech.subsingleton_of_rankENat_cohomology_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_of_rankENat_cohomology_eq_zero

#check TopComb.Cech.surjective_cohomologyMap_fieldCoeff_iff
/-- info: 'TopComb.Cech.surjective_cohomologyMap_fieldCoeff_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_cohomologyMap_fieldCoeff_iff

#check TopComb.Cech.IsAcyclic.isModCohomologyDisk
/-- info: 'TopComb.Cech.IsAcyclic.isModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclic.isModCohomologyDisk

#check TopComb.Cech.surjective_reduction_zero
/-- info: 'TopComb.Cech.surjective_reduction_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_reduction_zero

#check TopComb.Cech.eq_zero_of_prime_smul_eq_zero
/-- info: 'TopComb.Cech.eq_zero_of_prime_smul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_prime_smul_eq_zero

#check TopComb.Cech.IsAcyclic.of_transfer
/-- info: 'TopComb.Cech.IsAcyclic.of_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclic.of_transfer

#check TopComb.Cech.IsAcyclic.quotient
/-- info: 'TopComb.Cech.IsAcyclic.quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclic.quotient
