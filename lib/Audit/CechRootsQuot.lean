module

import TopComb.Cech.RootsQuotPair
import TopComb.Cech.QuotientIntegral
import TopComb.Cech.RootsQuotIntegral

/-! # Axiom audit of the library: the reduction from a circle action to a semifree one

Prints the statements on the circle space `X/μ_N` of a pair `(X, A)` (its fixed set and orbit
space identified with those of `X`, relative to `A`, and the rational comparison of Čech
cohomology), and on the integral Čech cohomology of orbit spaces of finite groups above a degree
(vanishing and finite generation, for groups of prime order, finite commutative groups and `μ_N`),
used in the proofs of Proposition III.10.7 and Theorem III.10.13 of Bredon's *Introduction to
Compact Transformation Groups*, and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CechRootsQuot.lean`. -/

#check TopComb.Cech.rootsMk_mem_image_iff
/-- info: 'TopComb.Cech.rootsMk_mem_image_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsMk_mem_image_iff

#check TopComb.Cech.smul_image_rootsMk_subset
/-- info: 'TopComb.Cech.smul_image_rootsMk_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smul_image_rootsMk_subset

#check TopComb.Cech.isClosed_image_rootsMk
/-- info: 'TopComb.Cech.isClosed_image_rootsMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_image_rootsMk

#check TopComb.Cech.image_rootsMk_fixedPoints
/-- info: 'TopComb.Cech.image_rootsMk_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.image_rootsMk_fixedPoints

#check TopComb.Cech.isClosedMap_rootsMk
/-- info: 'TopComb.Cech.isClosedMap_rootsMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosedMap_rootsMk

#check TopComb.Cech.finitistic_rootsQuot
/-- info: 'TopComb.Cech.finitistic_rootsQuot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finitistic_rootsQuot

#check TopComb.Cech.rootsFixedMap
/-- info: 'TopComb.Cech.rootsFixedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsFixedMap

#check TopComb.Cech.continuous_rootsFixedMap
/-- info: 'TopComb.Cech.continuous_rootsFixedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_rootsFixedMap

#check TopComb.Cech.bijective_rootsFixedMap
/-- info: 'TopComb.Cech.bijective_rootsFixedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_rootsFixedMap

#check TopComb.Cech.isClosedMap_rootsFixedMap
/-- info: 'TopComb.Cech.isClosedMap_rootsFixedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosedMap_rootsFixedMap

#check TopComb.Cech.rootsFixedHomeomorph
/-- info: 'TopComb.Cech.rootsFixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsFixedHomeomorph

#check TopComb.Cech.coe_rootsFixedHomeomorph
/-- info: 'TopComb.Cech.coe_rootsFixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_rootsFixedHomeomorph

#check TopComb.Cech.preimage_rootsFixedHomeomorph
/-- info: 'TopComb.Cech.preimage_rootsFixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_rootsFixedHomeomorph

#check TopComb.Cech.preimage_rootsQuotOrbitHomeomorph_image
/-- info: 'TopComb.Cech.preimage_rootsQuotOrbitHomeomorph_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_rootsQuotOrbitHomeomorph_image

#check TopComb.Cech.preimage_rootsQuotOrbitHomeomorph_image_union_fixedPoints
/-- info: 'TopComb.Cech.preimage_rootsQuotOrbitHomeomorph_image_union_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_rootsQuotOrbitHomeomorph_image_union_fixedPoints

#check TopComb.Cech.rootsFixedCohomologyIso
/-- info: 'TopComb.Cech.rootsFixedCohomologyIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsFixedCohomologyIso

#check TopComb.Cech.rootsFixedCohomologyIso_hom
/-- info: 'TopComb.Cech.rootsFixedCohomologyIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsFixedCohomologyIso_hom

#check TopComb.Cech.rootsQuotOrbitCohomologyIso
/-- info: 'TopComb.Cech.rootsQuotOrbitCohomologyIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsQuotOrbitCohomologyIso

#check TopComb.Cech.rootsQuotOrbitCohomologyIso_hom
/-- info: 'TopComb.Cech.rootsQuotOrbitCohomologyIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsQuotOrbitCohomologyIso_hom

#check TopComb.Cech.rootsQuotOrbitFixedCohomologyIso
/-- info: 'TopComb.Cech.rootsQuotOrbitFixedCohomologyIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsQuotOrbitFixedCohomologyIso

#check TopComb.Cech.rootsQuotOrbitFixedCohomologyIso_hom
/-- info: 'TopComb.Cech.rootsQuotOrbitFixedCohomologyIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsQuotOrbitFixedCohomologyIso_hom

#check TopComb.Cech.rootsMkCohomologyMap
/-- info: 'TopComb.Cech.rootsMkCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsMkCohomologyMap

#check TopComb.Cech.bijective_rootsMkCohomologyMap
/-- info: 'TopComb.Cech.bijective_rootsMkCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_rootsMkCohomologyMap

#check TopComb.Cech.rootsMkCohomologyIso
/-- info: 'TopComb.Cech.rootsMkCohomologyIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsMkCohomologyIso

#check TopComb.Cech.rootsMkCohomologyIso_hom
/-- info: 'TopComb.Cech.rootsMkCohomologyIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsMkCohomologyIso_hom

#check TopComb.Cech.subsingleton_modCohomology_of_int
/-- info: 'TopComb.Cech.subsingleton_modCohomology_of_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_modCohomology_of_int

#check TopComb.Cech.exists_eq_prime_smul_of_subsingleton
/-- info: 'TopComb.Cech.exists_eq_prime_smul_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_eq_prime_smul_of_subsingleton

#check TopComb.Cech.finite_of_moduleFinite_of_nsmul_eq_zero
/-- info: 'TopComb.Cech.finite_of_moduleFinite_of_nsmul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finite_of_moduleFinite_of_nsmul_eq_zero

#check TopComb.Cech.nsmul_eq_zero_modCoeff
/-- info: 'TopComb.Cech.nsmul_eq_zero_modCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nsmul_eq_zero_modCoeff

#check TopComb.Cech.finite_fieldCoeff_iff
/-- info: 'TopComb.Cech.finite_fieldCoeff_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finite_fieldCoeff_iff

#check TopComb.Cech.finite_iff_rankENat_lt_top
/-- info: 'TopComb.Cech.finite_iff_rankENat_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finite_iff_rankENat_lt_top

#check TopComb.Cech.finite_modCohomology_of_int
/-- info: 'TopComb.Cech.finite_modCohomology_of_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finite_modCohomology_of_int

#check TopComb.Cech.subsingleton_quotient_modCohomology_of_finitistic
/-- info: 'TopComb.Cech.subsingleton_quotient_modCohomology_of_finitistic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_quotient_modCohomology_of_finitistic

#check TopComb.Cech.subsingleton_quotient_intCohomology_of_card_eq_prime
/-- info: 'TopComb.Cech.subsingleton_quotient_intCohomology_of_card_eq_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_quotient_intCohomology_of_card_eq_prime

#check TopComb.Cech.finite_quotient_intCohomology_of_card_eq_prime
/-- info: 'TopComb.Cech.finite_quotient_intCohomology_of_card_eq_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finite_quotient_intCohomology_of_card_eq_prime

#check TopComb.Cech.orbitMkHomeomorphOfSubsingleton
/-- info: 'TopComb.Cech.orbitMkHomeomorphOfSubsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMkHomeomorphOfSubsingleton

#check TopComb.Cech.continuousConstSMul_quotient
/-- info: 'TopComb.Cech.continuousConstSMul_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuousConstSMul_quotient

#check TopComb.Cech.preimage_quotOrbitHomeomorph_image
/-- info: 'TopComb.Cech.preimage_quotOrbitHomeomorph_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_quotOrbitHomeomorph_image

#check TopComb.Cech.quotient_induction
/-- info: 'TopComb.Cech.quotient_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotient_induction

#check TopComb.Cech.subsingleton_quotient_intCohomology_of_finitistic
/-- info: 'TopComb.Cech.subsingleton_quotient_intCohomology_of_finitistic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_quotient_intCohomology_of_finitistic

#check TopComb.Cech.finite_quotient_intCohomology_of_finitistic
/-- info: 'TopComb.Cech.finite_quotient_intCohomology_of_finitistic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finite_quotient_intCohomology_of_finitistic

#check TopComb.Cech.subsingleton_rootsQuot_intCohomology
/-- info: 'TopComb.Cech.subsingleton_rootsQuot_intCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_rootsQuot_intCohomology

#check TopComb.Cech.finite_rootsQuot_intCohomology
/-- info: 'TopComb.Cech.finite_rootsQuot_intCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finite_rootsQuot_intCohomology
