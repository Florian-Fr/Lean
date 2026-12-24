module

import TopComb.GCW.LefschetzCompact.FixedPointSum
import TopComb.GCW.LefschetzCompact.Rationalization
import TopComb.GCW.LefschetzCompact.RationalCoefficients
import TopComb.GCW.LefschetzCompact.CechLefschetz
import TopComb.GCW.LefschetzCompact.RepresentationClass
import TopComb.GCW.LefschetzCompact.FreeActions
import TopComb.GCW.LefschetzCompact.DualTrace
import TopComb.GCW.LefschetzCompact.SingularLefschetz
import TopComb.GCW.LefschetzCompact.TranslationLefschetz
import TopComb.GCW.LefschetzCompact.ContinuousClass
import TopComb.GCW.LefschetzCompact.HomologyClass
import TopComb.GCW.LefschetzCompact.UnitSpheres

/-! # Axiom audit of Lefschetz numbers and Euler characteristics for compact Lie groups

The definitions and results of `TopComb/GCW/LefschetzCompact/` (Lefschetz numbers of translations,
free actions of finite groups, equivariant Euler characteristics in representation rings, unit
spheres), after T. tom Dieck, *Transformation Groups*, III (6.17) and IV, Section 2. Each
`#print axioms` is guarded to list no axioms other than Lean's three standard ones. -/

/-! ## `TopComb.GCW.LefschetzCompact.FixedPointSum` -/

#check @TopComb.isFiniteDimRealLieGroup_of_finite_discrete
/--
info: 'TopComb.isFiniteDimRealLieGroup_of_finite_discrete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteDimRealLieGroup_of_finite_discrete

#check @TopComb.fixedOrbitEulerChar_prod_orbit
/--
info: 'TopComb.fixedOrbitEulerChar_prod_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitEulerChar_prod_orbit

#check @TopComb.IsGENR.eulerChar_fixedPoints_eq_sum
/--
info: 'TopComb.IsGENR.eulerChar_fixedPoints_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.eulerChar_fixedPoints_eq_sum

#check @TopComb.fixedOrbitSpaceBotHomeomorph
/--
info: 'TopComb.fixedOrbitSpaceBotHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitSpaceBotHomeomorph

#check @TopComb.fixedOrbitNumber_bot
/--
info: 'TopComb.fixedOrbitNumber_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitNumber_bot

#check @TopComb.IsGENR.eulerChar_orbitSpace_eq_sum
/--
info: 'TopComb.IsGENR.eulerChar_orbitSpace_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.eulerChar_orbitSpace_eq_sum

#check @TopComb.eulerChar_fixedSubMulAction_zpowers
/--
info: 'TopComb.eulerChar_fixedSubMulAction_zpowers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_fixedSubMulAction_zpowers

#check @TopComb.IsGENR.sum_eulerChar_fixedPoints
/--
info: 'TopComb.IsGENR.sum_eulerChar_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.sum_eulerChar_fixedPoints

/-! ## `TopComb.GCW.LefschetzCompact.Rationalization` -/

#check @TopComb.IsRationalIso
/--
info: 'TopComb.IsRationalIso' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRationalIso

#check @TopComb.IsRationalIso.isLocalizedModule
/--
info: 'TopComb.IsRationalIso.isLocalizedModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRationalIso.isLocalizedModule

#check @TopComb.IsRationalIso.finrank_eq
/--
info: 'TopComb.IsRationalIso.finrank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRationalIso.finrank_eq

#check @TopComb.IsRationalIso.finite
/--
info: 'TopComb.IsRationalIso.finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRationalIso.finite

#check @TopComb.IsRationalIso.exists_toCycles_eq
/--
info: 'TopComb.IsRationalIso.exists_toCycles_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRationalIso.exists_toCycles_eq

#check @TopComb.IsRationalIso.homologyMap
/--
info: 'TopComb.IsRationalIso.homologyMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRationalIso.homologyMap

/-! ## `TopComb.GCW.LefschetzCompact.RationalCoefficients` -/

#check @TopComb.Cech.restrictRat
/--
info: 'TopComb.Cech.restrictRat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrictRat

#check @TopComb.Cech.ratCoeff
/--
info: 'TopComb.Cech.ratCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ratCoeff

#check @TopComb.Cech.ratChain
/--
info: 'TopComb.Cech.ratChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ratChain

#check @TopComb.Cech.ratChain_apply
/--
info: 'TopComb.Cech.ratChain_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ratChain_apply

#check @TopComb.Cech.ratChain_single
/--
info: 'TopComb.Cech.ratChain_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ratChain_single

#check @TopComb.Cech.ratChain_hom_ext
/--
info: 'TopComb.Cech.ratChain_hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ratChain_hom_ext

#check @TopComb.Cech.ratCochain
/--
info: 'TopComb.Cech.ratCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ratCochain

#check @TopComb.Cech.ratCochain_ratChain
/--
info: 'TopComb.Cech.ratCochain_ratChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ratCochain_ratChain

#check @TopComb.Cech.ratChain_boundary
/--
info: 'TopComb.Cech.ratChain_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ratChain_boundary

#check @TopComb.Cech.ratChain_map
/--
info: 'TopComb.Cech.ratChain_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ratChain_map

#check @TopComb.Cech.cochainRatLinear
/--
info: 'TopComb.Cech.cochainRatLinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cochainRatLinear

#check @TopComb.Cech.cochainRat
/--
info: 'TopComb.Cech.cochainRat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cochainRat

#check @TopComb.Cech.isRationalIso_cochainRat
/--
info: 'TopComb.Cech.isRationalIso_cochainRat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isRationalIso_cochainRat

#check @TopComb.Cech.nerveToRational
/--
info: 'TopComb.Cech.nerveToRational' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveToRational

#check @TopComb.Cech.isRationalIso_nerveToRational
/--
info: 'TopComb.Cech.isRationalIso_nerveToRational' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isRationalIso_nerveToRational

#check @TopComb.Cech.nerveToRational_naturality
/--
info: 'TopComb.Cech.nerveToRational_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveToRational_naturality

#check @TopComb.Cech.toRationalNatTrans
/--
info: 'TopComb.Cech.toRationalNatTrans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toRationalNatTrans

#check @TopComb.Cech.toRational
/--
info: 'TopComb.Cech.toRational' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toRational

#check @TopComb.Cech.toCohomology_toRational
/--
info: 'TopComb.Cech.toCohomology_toRational' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomology_toRational

#check @TopComb.Cech.preservesColimit_forget_moduleCat
/--
info: 'TopComb.Cech.preservesColimit_forget_moduleCat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preservesColimit_forget_moduleCat

#check @TopComb.Cech.finite_relCell_nerve
/--
info: 'TopComb.Cech.finite_relCell_nerve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finite_relCell_nerve

#check @TopComb.Cech.exists_finite_refinement
/--
info: 'TopComb.Cech.exists_finite_refinement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_finite_refinement

#check @TopComb.Cech.isRationalIso_toRational
/--
info: 'TopComb.Cech.isRationalIso_toRational' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isRationalIso_toRational

#check @TopComb.Cech.toRationalAddHom
/--
info: 'TopComb.Cech.toRationalAddHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toRationalAddHom

#check @TopComb.Cech.finrank_cohomology_rat
/--
info: 'TopComb.Cech.finrank_cohomology_rat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_cohomology_rat

#check @TopComb.Cech.gradedFG_cohomology_rat
/--
info: 'TopComb.Cech.gradedFG_cohomology_rat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gradedFG_cohomology_rat

#check @TopComb.Cech.eulerChar_eq_gradedEulerChar_rat
/--
info: 'TopComb.Cech.eulerChar_eq_gradedEulerChar_rat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_eq_gradedEulerChar_rat

/-! ## `TopComb.GCW.LefschetzCompact.CechLefschetz` -/

#check @TopComb.character_rat_eq_of_zpowers_eq
/--
info: 'TopComb.character_rat_eq_of_zpowers_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.character_rat_eq_of_zpowers_eq

#check @TopComb.eq_of_sum_zpowers_eq
/--
info: 'TopComb.eq_of_sum_zpowers_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_sum_zpowers_eq

#check @TopComb.Cech.lefschetzNumber
/--
info: 'TopComb.Cech.lefschetzNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lefschetzNumber

#check @TopComb.Cech.smulMap
/--
info: 'TopComb.Cech.smulMap' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smulMap

#check @TopComb.Cech.lefschetzNumber_smul_eq_finsum
/--
info: 'TopComb.Cech.lefschetzNumber_smul_eq_finsum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lefschetzNumber_smul_eq_finsum

#check @TopComb.Cech.lefschetzNumber_smul_eq_sum
/--
info: 'TopComb.Cech.lefschetzNumber_smul_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lefschetzNumber_smul_eq_sum

#check @TopComb.Cech.lefschetzNumber_smul_eq_of_zpowers_eq
/--
info: 'TopComb.Cech.lefschetzNumber_smul_eq_of_zpowers_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lefschetzNumber_smul_eq_of_zpowers_eq

#check @TopComb.Cech.lefschetzNumber_smul_one
/--
info: 'TopComb.Cech.lefschetzNumber_smul_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lefschetzNumber_smul_one

#check @TopComb.Cech.sum_lefschetzNumber_smul
/--
info: 'TopComb.Cech.sum_lefschetzNumber_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sum_lefschetzNumber_smul

#check @TopComb.Cech.lefschetzNumber_smul_eq_zero
/--
info: 'TopComb.Cech.lefschetzNumber_smul_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lefschetzNumber_smul_eq_zero

#check @TopComb.IsGENR.lefschetzNumber_smul
/--
info: 'TopComb.IsGENR.lefschetzNumber_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.lefschetzNumber_smul

/-! ## `TopComb.GCW.LefschetzCompact.RepresentationClass` -/

#check @TopComb.coordinateRep
/--
info: 'TopComb.coordinateRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coordinateRep

#check @TopComb.classOfRep
/--
info: 'TopComb.classOfRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classOfRep

#check @TopComb.character_classOfRep
/--
info: 'TopComb.character_classOfRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.character_classOfRep

#check @TopComb.classOfRep_eq_zero
/--
info: 'TopComb.classOfRep_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classOfRep_eq_zero

#check @TopComb.classOfRep_eq_of
/--
info: 'TopComb.classOfRep_eq_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classOfRep_eq_of

#check @TopComb.repEulerClass
/--
info: 'TopComb.repEulerClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repEulerClass

#check @TopComb.repEulerClass_eq_sum
/--
info: 'TopComb.repEulerClass_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repEulerClass_eq_sum

#check @TopComb.character_repEulerClass
/--
info: 'TopComb.character_repEulerClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.character_repEulerClass

#check @TopComb.character_classOfRep_leftRegular
/--
info: 'TopComb.character_classOfRep_leftRegular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.character_classOfRep_leftRegular

/-! ## `TopComb.GCW.LefschetzCompact.FreeActions` -/

#check @TopComb.Cech.preimage_quotientQuotientHomeomorph_image
/--
info: 'TopComb.Cech.preimage_quotientQuotientHomeomorph_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_quotientQuotientHomeomorph_image

#check @TopComb.Cech.free_quotient_of_normal
/--
info: 'TopComb.Cech.free_quotient_of_normal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.free_quotient_of_normal

#check @TopComb.Cech.gradedFG_of_tsum_rankENat_lt_top
/--
info: 'TopComb.Cech.gradedFG_of_tsum_rankENat_lt_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gradedFG_of_tsum_rankENat_lt_top

#check @TopComb.Cech.gradedEulerChar_eq_prime_mul
/--
info: 'TopComb.Cech.gradedEulerChar_eq_prime_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gradedEulerChar_eq_prime_mul

#check @TopComb.Cech.gradedEulerChar_eq_card_mul_of_isPGroup
/--
info: 'TopComb.Cech.gradedEulerChar_eq_card_mul_of_isPGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gradedEulerChar_eq_card_mul_of_isPGroup

#check @TopComb.Cech.gradedFG_cohomology_quotient_rat
/--
info: 'TopComb.Cech.gradedFG_cohomology_quotient_rat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gradedFG_cohomology_quotient_rat

#check @TopComb.Cech.eulerChar_eq_card_mul_quotient
/--
info: 'TopComb.Cech.eulerChar_eq_card_mul_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_eq_card_mul_quotient

#check @TopComb.Cech.character_repEulerClass_cohomologyRep
/--
info: 'TopComb.Cech.character_repEulerClass_cohomologyRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.character_repEulerClass_cohomologyRep

#check @TopComb.Cech.repEulerClass_cohomologyRep_eq
/--
info: 'TopComb.Cech.repEulerClass_cohomologyRep_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.repEulerClass_cohomologyRep_eq

#check @TopComb.onePointQuotientHomeomorph
/--
info: 'TopComb.onePointQuotientHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointQuotientHomeomorph

#check @TopComb.preimage_onePointQuotientHomeomorph_infty
/--
info: 'TopComb.preimage_onePointQuotientHomeomorph_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.preimage_onePointQuotientHomeomorph_infty

#check @TopComb.Cech.cohomologyCompactSupport
/--
info: 'TopComb.Cech.cohomologyCompactSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyCompactSupport

#check @TopComb.Cech.smul_infty_subset
/--
info: 'TopComb.Cech.smul_infty_subset' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smul_infty_subset

#check @TopComb.Cech.onePoint_smul_ne
/--
info: 'TopComb.Cech.onePoint_smul_ne' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePoint_smul_ne

#check @TopComb.Cech.gradedEulerChar_compactSupport_eq_card_mul
/--
info: 'TopComb.Cech.gradedEulerChar_compactSupport_eq_card_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gradedEulerChar_compactSupport_eq_card_mul

#check @TopComb.Cech.repEulerClass_compactSupport_eq
/--
info: 'TopComb.Cech.repEulerClass_compactSupport_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.repEulerClass_compactSupport_eq

/-! ## `TopComb.GCW.LefschetzCompact.DualTrace` -/

#check @TopComb.cocycleHom
/--
info: 'TopComb.cocycleHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cocycleHom

#check @TopComb.d_comp_iCycles_eq_zero
/--
info: 'TopComb.d_comp_iCycles_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.d_comp_iCycles_eq_zero

#check @TopComb.cocycleEval
/--
info: 'TopComb.cocycleEval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cocycleEval

#check @TopComb.homologyπ_cocycleEval
/--
info: 'TopComb.homologyπ_cocycleEval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyπ_cocycleEval

#check @TopComb.exists_toCycles_eq_of_homologyπ_eq_zero
/--
info: 'TopComb.exists_toCycles_eq_of_homologyπ_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_toCycles_eq_of_homologyπ_eq_zero

#check @TopComb.exists_comp_eq_of_ker_le
/--
info: 'TopComb.exists_comp_eq_of_ker_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_comp_eq_of_ker_le

#check @TopComb.toCycles_cocycleEval
/--
info: 'TopComb.toCycles_cocycleEval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toCycles_cocycleEval

#check @TopComb.evalHomology
/--
info: 'TopComb.evalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.evalHomology

#check @TopComb.evalHomology_homologyπ
/--
info: 'TopComb.evalHomology_homologyπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.evalHomology_homologyπ

#check @TopComb.bijective_evalHomology
/--
info: 'TopComb.bijective_evalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_evalHomology

#check @TopComb.evalHomology_cohomologyMap
/--
info: 'TopComb.evalHomology_cohomologyMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.evalHomology_cohomologyMap

#check @TopComb.trace_cohomologyMap_eq
/--
info: 'TopComb.trace_cohomologyMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_cohomologyMap_eq

/-! ## `TopComb.GCW.LefschetzCompact.SingularLefschetz` -/

#check @TopComb.exists_extendScalars_singularHomology
/--
info: 'TopComb.exists_extendScalars_singularHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extendScalars_singularHomology

#check @TopComb.nonempty_singularHomology_linearEquiv
/--
info: 'TopComb.nonempty_singularHomology_linearEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_singularHomology_linearEquiv

#check @TopComb.trace_singularHomologyMap_map
/--
info: 'TopComb.trace_singularHomologyMap_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_singularHomologyMap_map

#check @TopComb.lefschetzNumber_map
/--
info: 'TopComb.lefschetzNumber_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lefschetzNumber_map

#check @TopComb.IsENR.finite_singularHomology_rat
/--
info: 'TopComb.IsENR.finite_singularHomology_rat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.finite_singularHomology_rat

#check @TopComb.IsENR.exists_subsingleton_singularHomology_rat
/--
info: 'TopComb.IsENR.exists_subsingleton_singularHomology_rat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.exists_subsingleton_singularHomology_rat

#check @TopComb.IsENR.lefschetzNumber_rat_eq_cech
/--
info: 'TopComb.IsENR.lefschetzNumber_rat_eq_cech' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.lefschetzNumber_rat_eq_cech

#check @TopComb.IsENR.lefschetzNumber_eq_cech
/--
info: 'TopComb.IsENR.lefschetzNumber_eq_cech' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.lefschetzNumber_eq_cech

#check @TopComb.IsENR.gradedFG_singularHomology
/--
info: 'TopComb.IsENR.gradedFG_singularHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.gradedFG_singularHomology

#check @TopComb.IsGENR.lefschetzNumber_smul_singular
/--
info: 'TopComb.IsGENR.lefschetzNumber_smul_singular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.lefschetzNumber_smul_singular

/-! ## `TopComb.GCW.LefschetzCompact.TranslationLefschetz` -/

#check @TopComb.smulMap_homotopic_mul
/--
info: 'TopComb.smulMap_homotopic_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulMap_homotopic_mul

#check @TopComb.smulMap_homotopic_id
/--
info: 'TopComb.smulMap_homotopic_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulMap_homotopic_id

#check @TopComb.eulerChar_fixedPoints_of_connected_comm
/--
info: 'TopComb.eulerChar_fixedPoints_of_connected_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_fixedPoints_of_connected_comm

#check @TopComb.exists_isOfFinOrder_mul_mem_component
/--
info: 'TopComb.exists_isOfFinOrder_mul_mem_component' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOfFinOrder_mul_mem_component

#check @TopComb.smul_eq_of_mem_closure_zpowers
/--
info: 'TopComb.smul_eq_of_mem_closure_zpowers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_eq_of_mem_closure_zpowers

#check @TopComb.eulerChar_fixedSubMulAction_closure
/--
info: 'TopComb.eulerChar_fixedSubMulAction_closure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_fixedSubMulAction_closure

#check @TopComb.IsGENR.exists_isOfFinOrder_homotopic
/--
info: 'TopComb.IsGENR.exists_isOfFinOrder_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.exists_isOfFinOrder_homotopic

#check @TopComb.IsGENR.lefschetzNumber_smul_of_isOfFinOrder
/--
info: 'TopComb.IsGENR.lefschetzNumber_smul_of_isOfFinOrder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.lefschetzNumber_smul_of_isOfFinOrder

#check @TopComb.IsGENR.lefschetzNumber_smul_compactLie
/--
info: 'TopComb.IsGENR.lefschetzNumber_smul_compactLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.lefschetzNumber_smul_compactLie

/-! ## `TopComb.GCW.LefschetzCompact.ContinuousClass` -/

#check @TopComb.isContinuous_res
/--
info: 'TopComb.isContinuous_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isContinuous_res

#check @TopComb.contRes
/--
info: 'TopComb.contRes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRes

#check @TopComb.contRepRingRes
/--
info: 'TopComb.contRepRingRes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRepRingRes

#check @TopComb.contRepRingRes_of
/--
info: 'TopComb.contRepRingRes_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRepRingRes_of

#check @TopComb.contRepRingToRepRing_res
/--
info: 'TopComb.contRepRingToRepRing_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRepRingToRepRing_res

#check @TopComb.contClassOfRep
/--
info: 'TopComb.contClassOfRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contClassOfRep

#check @TopComb.contRepEulerClass
/--
info: 'TopComb.contRepEulerClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRepEulerClass

#check @TopComb.inflation
/--
info: 'TopComb.inflation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inflation

#check @TopComb.contRepRingToRepRing_inflation
/--
info: 'TopComb.contRepRingToRepRing_inflation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRepRingToRepRing_inflation

#check @TopComb.inflation_classOfRep
/--
info: 'TopComb.inflation_classOfRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inflation_classOfRep

#check @TopComb.inflation_repEulerClass
/--
info: 'TopComb.inflation_repEulerClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inflation_repEulerClass

/-! ## `TopComb.GCW.LefschetzCompact.HomologyClass` -/

#check @TopComb.translationRep
/--
info: 'TopComb.translationRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.translationRep

#check @TopComb.translationRep_eq_one
/--
info: 'TopComb.translationRep_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.translationRep_eq_one

#check @TopComb.componentRep
/--
info: 'TopComb.componentRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.componentRep

#check @TopComb.componentRep_comp_mk
/--
info: 'TopComb.componentRep_comp_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.componentRep_comp_mk

#check @TopComb.componentEulerClass
/--
info: 'TopComb.componentEulerClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.componentEulerClass

#check @TopComb.homologyEulerClass
/--
info: 'TopComb.homologyEulerClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyEulerClass

#check @TopComb.eulerChar_sumSpace
/--
info: 'TopComb.eulerChar_sumSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_sumSpace

#check @TopComb.isOpen_connectedComponentOfOne
/--
info: 'TopComb.isOpen_connectedComponentOfOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_connectedComponentOfOne

#check @TopComb.finite_quotient_connectedComponentOfOne
/--
info: 'TopComb.finite_quotient_connectedComponentOfOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_quotient_connectedComponentOfOne

#check @TopComb.IsGENR.character_componentEulerClass_eq_lefschetzNumber
/--
info: 'TopComb.IsGENR.character_componentEulerClass_eq_lefschetzNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.character_componentEulerClass_eq_lefschetzNumber

#check @TopComb.IsGENR.character_componentEulerClass
/--
info: 'TopComb.IsGENR.character_componentEulerClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.character_componentEulerClass

#check @TopComb.IsGENR.componentEulerClass_eq_iff
/--
info: 'TopComb.IsGENR.componentEulerClass_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.componentEulerClass_eq_iff

#check @TopComb.IsGENR.componentEulerClass_congr
/--
info: 'TopComb.IsGENR.componentEulerClass_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.componentEulerClass_congr

#check @TopComb.IsGENR.componentEulerClass_sum
/--
info: 'TopComb.IsGENR.componentEulerClass_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.componentEulerClass_sum

#check @TopComb.IsGENR.componentEulerClass_prod
/--
info: 'TopComb.IsGENR.componentEulerClass_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.componentEulerClass_prod

#check @TopComb.IsGENR.homologyEulerClass_eq_inflation
/--
info: 'TopComb.IsGENR.homologyEulerClass_eq_inflation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.homologyEulerClass_eq_inflation

#check @TopComb.IsGENR.character_homologyEulerClass
/--
info: 'TopComb.IsGENR.character_homologyEulerClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.character_homologyEulerClass

#check @TopComb.IsGENR.componentEulerClass_of_unique
/--
info: 'TopComb.IsGENR.componentEulerClass_of_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.componentEulerClass_of_unique

#check @TopComb.IsGENR.homologyEulerClass_congr
/--
info: 'TopComb.IsGENR.homologyEulerClass_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.homologyEulerClass_congr

#check @TopComb.IsGENR.homologyEulerClass_sum
/--
info: 'TopComb.IsGENR.homologyEulerClass_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.homologyEulerClass_sum

#check @TopComb.IsGENR.homologyEulerClass_prod
/--
info: 'TopComb.IsGENR.homologyEulerClass_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.homologyEulerClass_prod

#check @TopComb.IsGENR.homologyEulerClass_of_unique
/--
info: 'TopComb.IsGENR.homologyEulerClass_of_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.homologyEulerClass_of_unique

/-! ## `TopComb.GCW.LefschetzCompact.UnitSpheres` -/

#check @TopComb.finrank_repFixedSpace_of_equiv
/--
info: 'TopComb.finrank_repFixedSpace_of_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_repFixedSpace_of_equiv

#check @TopComb.finrank_repFixedSpace_of_equiv_prod
/--
info: 'TopComb.finrank_repFixedSpace_of_equiv_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_repFixedSpace_of_equiv_prod

#check @TopComb.cech_eulerChar_unitSphere
/--
info: 'TopComb.cech_eulerChar_unitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cech_eulerChar_unitSphere

#check @TopComb.isGENR_unitSphere
/--
info: 'TopComb.isGENR_unitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGENR_unitSphere

#check @TopComb.cech_eulerChar_fixed_unitSphere
/--
info: 'TopComb.cech_eulerChar_fixed_unitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cech_eulerChar_fixed_unitSphere

#check @TopComb.sphereUnit
/--
info: 'TopComb.sphereUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereUnit

#check @TopComb.sphereUnit_apply
/--
info: 'TopComb.sphereUnit_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereUnit_apply

#check @TopComb.sphereUnit_sq
/--
info: 'TopComb.sphereUnit_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereUnit_sq

#check @TopComb.sphereUnit_eq_mul
/--
info: 'TopComb.sphereUnit_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereUnit_eq_mul

#check @TopComb.hilbertSum
/--
info: 'TopComb.hilbertSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hilbertSum

#check @TopComb.hilbertSum_apply
/--
info: 'TopComb.hilbertSum_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hilbertSum_apply

#check @TopComb.norm_hilbertSum
/--
info: 'TopComb.norm_hilbertSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_hilbertSum

#check @TopComb.continuous_hilbertSum
/--
info: 'TopComb.continuous_hilbertSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_hilbertSum

#check @TopComb.biprodLinearEquiv
/--
info: 'TopComb.biprodLinearEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.biprodLinearEquiv

#check @TopComb.signInvariant
/--
info: 'TopComb.signInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signInvariant

#check @TopComb.signHom
/--
info: 'TopComb.signHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signHom

#check @TopComb.signHom_of
/--
info: 'TopComb.signHom_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signHom_of

#check @TopComb.signHom_unique
/--
info: 'TopComb.signHom_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signHom_unique
