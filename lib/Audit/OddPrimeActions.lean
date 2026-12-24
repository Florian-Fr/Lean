module

import TopComb.CechBorel.OddPrimeTranslation
import TopComb.CechBorel.OddPrimeGysin
import TopComb.CechBorel.OddPrimeLength
import TopComb.CechBorel.OddPrimeStep
import TopComb.CechBorel.OddPrimeTrivialAction
import TopComb.CechBorel.OddPrimeParity
import TopComb.CechBorel.OddPrimeRing
import TopComb.CechBorel.OddPrimeRingFour
import TopComb.CechBorel.OddPrimeRingParts
import TopComb.CechBorel.OddPrimeEvaluation
import TopComb.CechBorel.OddPrimeNonhomologous
import TopComb.CechBorel.OddPrimeFixedPoint
import TopComb.CechBorel.OddPrimeConnecting
import TopComb.CechBorel.OddPrimeClasses
import TopComb.CechBorel.OddPrimeExceptional
import TopComb.CechBorel.OddPrimeRanks
import TopComb.CechBorel.OddPrimeDifference
import TopComb.CechBorel.OddPrimeTransfer
import TopComb.CechBorel.OddPrimeNaturality
import TopComb.CechBorel.OddPrimeFreeSphere
import TopComb.CechBorel.OddPrimeExclusion
import TopComb.CechBorel.OddPrimeProducts

/-! # Axiom audit of the library: actions of groups of odd prime order

Run with `lake env lean -DwarningAsError=true Audit/OddPrimeActions.lean`.

The theorems concern the fixed point sets of actions of groups of prime order that are trivial on
cohomology, and the actions of groups of odd prime order on spaces with the cohomology of a product
of two spheres (Bredon, *Introduction to Compact Transformation Groups*, Theorems VII.2.2 and
VII.9.1). -/

#check TopComb.CechBorel.cohomologyInMap_smul_eq_coeff
/-- info: 'TopComb.CechBorel.cohomologyInMap_smul_eq_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInMap_smul_eq_coeff

#check TopComb.CechBorel.leftTranslation_shapiroIso
/-- info: 'TopComb.CechBorel.leftTranslation_shapiroIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.leftTranslation_shapiroIso

#check TopComb.CechBorel.coeffCohomologyMap_add_apply
/-- info: 'TopComb.CechBorel.coeffCohomologyMap_add_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffCohomologyMap_add_apply

#check TopComb.CechBorel.coeffCohomologyMap_zero_apply
/-- info: 'TopComb.CechBorel.coeffCohomologyMap_zero_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffCohomologyMap_zero_apply

#check TopComb.CechBorel.coeffCohomologyMap_id_apply
/-- info: 'TopComb.CechBorel.coeffCohomologyMap_id_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffCohomologyMap_id_apply

#check TopComb.CechBorel.coeffCohomologyMap_sum_apply
/-- info: 'TopComb.CechBorel.coeffCohomologyMap_sum_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffCohomologyMap_sum_apply

#check TopComb.CechBorel.cyclicSum_apply
/-- info: 'TopComb.CechBorel.cyclicSum_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cyclicSum_apply

#check TopComb.CechBorel.coeffExact_cyclicSum
/-- info: 'TopComb.CechBorel.coeffExact_cyclicSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffExact_cyclicSum

#check TopComb.CechBorel.exists_sub_eq_of_sum_eq_zero
/-- info: 'TopComb.CechBorel.exists_sub_eq_of_sum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_sub_eq_of_sum_eq_zero

#check TopComb.CechBorel.coeffExact_cyclicConst
/-- info: 'TopComb.CechBorel.coeffExact_cyclicConst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffExact_cyclicConst

#check TopComb.CechBorel.coeffExact_alt
/-- info: 'TopComb.CechBorel.coeffExact_alt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffExact_alt

#check TopComb.CechBorel.altFibre_false
/-- info: 'TopComb.CechBorel.altFibre_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.altFibre_false

#check TopComb.CechBorel.exact_altFibre_altCofibre
/-- info: 'TopComb.CechBorel.exact_altFibre_altCofibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_altFibre_altCofibre

#check TopComb.CechBorel.exact_altCofibre_altConnecting
/-- info: 'TopComb.CechBorel.exact_altCofibre_altConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_altCofibre_altConnecting

#check TopComb.CechBorel.exact_altConnecting_altFibre
/-- info: 'TopComb.CechBorel.exact_altConnecting_altFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exact_altConnecting_altFibre

#check TopComb.CechBorel.altFibre_altCofibre_apply
/-- info: 'TopComb.CechBorel.altFibre_altCofibre_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.altFibre_altCofibre_apply

#check TopComb.CechBorel.shapiroIso_hom_inv
/-- info: 'TopComb.CechBorel.shapiroIso_hom_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.shapiroIso_hom_inv

#check TopComb.CechBorel.altFibre_altCofibre_false
/-- info: 'TopComb.CechBorel.altFibre_altCofibre_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.altFibre_altCofibre_false

#check TopComb.CechBorel.altFibre_altCofibre_true
/-- info: 'TopComb.CechBorel.altFibre_altCofibre_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.altFibre_altCofibre_true

#check TopComb.relLength_add
/-- info: 'TopComb.relLength_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relLength_add

#check TopComb.relLength_le_of_map
/-- info: 'TopComb.relLength_le_of_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relLength_le_of_map

#check TopComb.relLength_map_eq
/-- info: 'TopComb.relLength_map_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relLength_map_eq

#check TopComb.relLength_map_ker_range
/-- info: 'TopComb.relLength_map_ker_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relLength_map_ker_range

#check TopComb.relLength_map_ker_comm
/-- info: 'TopComb.relLength_map_ker_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relLength_map_ker_comm

#check TopComb.relLength_top
/-- info: 'TopComb.relLength_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relLength_top

#check TopComb.relLength_bot
/-- info: 'TopComb.relLength_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relLength_bot

#check TopComb.relLength_mono_right
/-- info: 'TopComb.relLength_mono_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relLength_mono_right

#check TopComb.le_of_relLength_eq_zero
/-- info: 'TopComb.le_of_relLength_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_of_relLength_eq_zero

#check TopComb.length_eq_relLength_add
/-- info: 'TopComb.length_eq_relLength_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.length_eq_relLength_add

#check TopComb.kernelChain_le_ker
/-- info: 'TopComb.kernelChain_le_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kernelChain_le_ker

#check TopComb.relLength_map_ker_eq
/-- info: 'TopComb.relLength_map_ker_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relLength_map_ker_eq

#check TopComb.relLength_kernelChain_succ
/-- info: 'TopComb.relLength_kernelChain_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relLength_kernelChain_succ

#check TopComb.relLength_kernelChain_le
/-- info: 'TopComb.relLength_kernelChain_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relLength_kernelChain_le

#check TopComb.relLength_kernelChain_eq
/-- info: 'TopComb.relLength_kernelChain_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relLength_kernelChain_eq

#check TopComb.relLength_kernelChain_mono
/-- info: 'TopComb.relLength_kernelChain_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relLength_kernelChain_mono

#check TopComb.CechBorel.altMap_connecting
/-- info: 'TopComb.CechBorel.altMap_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.altMap_connecting

#check TopComb.CechBorel.toCech_cohomologyInMap
/-- info: 'TopComb.CechBorel.toCech_cohomologyInMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCech_cohomologyInMap

#check TopComb.CechBorel.altMap_fibre_false
/-- info: 'TopComb.CechBorel.altMap_fibre_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.altMap_fibre_false

#check TopComb.CechBorel.altStep_act
/-- info: 'TopComb.CechBorel.altStep_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.altStep_act

#check TopComb.CechBorel.altSteps_eq_act
/-- info: 'TopComb.CechBorel.altSteps_eq_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.altSteps_eq_act

#check TopComb.CechBorel.altMap_altStep
/-- info: 'TopComb.CechBorel.altMap_altStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.altMap_altStep

#check TopComb.CechBorel.altMap_altSteps
/-- info: 'TopComb.CechBorel.altMap_altSteps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.altMap_altSteps

#check TopComb.CechBorel.exists_altSteps_eq_zero
/-- info: 'TopComb.CechBorel.exists_altSteps_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_altSteps_eq_zero

#check TopComb.CechBorel.smul_preimage_fixedSub
/-- info: 'TopComb.CechBorel.smul_preimage_fixedSub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.smul_preimage_fixedSub

#check TopComb.CechBorel.exists_altSteps_eq_altMap
/-- info: 'TopComb.CechBorel.exists_altSteps_eq_altMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_altSteps_eq_altMap

#check TopComb.CechBorel.altCofibre_altFibre_false
/-- info: 'TopComb.CechBorel.altCofibre_altFibre_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.altCofibre_altFibre_false

#check TopComb.CechBorel.toCech_baseMap
/-- info: 'TopComb.CechBorel.toCech_baseMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCech_baseMap

#check TopComb.CechBorel.altFibre_altBase
/-- info: 'TopComb.CechBorel.altFibre_altBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.altFibre_altBase

#check TopComb.CechBorel.altCofibre_true_eq_zero
/-- info: 'TopComb.CechBorel.altCofibre_true_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.altCofibre_true_eq_zero

#check TopComb.CechBorel.altCofibre_false_eq
/-- info: 'TopComb.CechBorel.altCofibre_false_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.altCofibre_false_eq

#check TopComb.CechBorel.altConnecting_injective_of_trivial
/-- info: 'TopComb.CechBorel.altConnecting_injective_of_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.altConnecting_injective_of_trivial

#check TopComb.CechBorel.length_int_eq_rankENat
/-- info: 'TopComb.CechBorel.length_int_eq_rankENat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.length_int_eq_rankENat

#check TopComb.CechBorel.primeMul_apply
/-- info: 'TopComb.CechBorel.primeMul_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.primeMul_apply

#check TopComb.CechBorel.rankENat_eq_relLength
/-- info: 'TopComb.CechBorel.rankENat_eq_relLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.rankENat_eq_relLength

#check TopComb.CechBorel.altParity_two_mul
/-- info: 'TopComb.CechBorel.altParity_two_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.altParity_two_mul

#check TopComb.CechBorel.sum_altBound
/-- info: 'TopComb.CechBorel.sum_altBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sum_altBound

#check TopComb.CechBorel.altFibre_altCofibre_of_trivial
/-- info: 'TopComb.CechBorel.altFibre_altCofibre_of_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.altFibre_altCofibre_of_trivial

#check TopComb.CechBorel.altFibre_altCofibre_true_of_trivial
/-- info: 'TopComb.CechBorel.altFibre_altCofibre_true_of_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.altFibre_altCofibre_true_of_trivial

#check TopComb.CechBorel.relLength_altFibre_le
/-- info: 'TopComb.CechBorel.relLength_altFibre_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.relLength_altFibre_le

#check TopComb.CechBorel.HasTateBounds.exists_eq
/-- info: 'TopComb.CechBorel.HasTateBounds.exists_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.HasTateBounds.exists_eq

#check TopComb.CechBorel.HasTateBounds.exists_eq_altSteps_add
/-- info: 'TopComb.CechBorel.HasTateBounds.exists_eq_altSteps_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.HasTateBounds.exists_eq_altSteps_add

#check TopComb.CechBorel.relLength_altFibre_eq
/-- info: 'TopComb.CechBorel.relLength_altFibre_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.relLength_altFibre_eq

#check TopComb.CechBorel.altConnecting_eq_zero_of_altSteps
/-- info: 'TopComb.CechBorel.altConnecting_eq_zero_of_altSteps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.altConnecting_eq_zero_of_altSteps

#check TopComb.CechBorel.exists_altConnecting_altFixed
/-- info: 'TopComb.CechBorel.exists_altConnecting_altFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_altConnecting_altFixed

#check TopComb.CechBorel.HasTateBounds.tsum_rank_fixed_le
/-- info: 'TopComb.CechBorel.HasTateBounds.tsum_rank_fixed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.HasTateBounds.tsum_rank_fixed_le

#check TopComb.CechBorel.tsum_rank_fixed_le_of_trivial_int
/-- info: 'TopComb.CechBorel.tsum_rank_fixed_le_of_trivial_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tsum_rank_fixed_le_of_trivial_int

#check TopComb.sum_hom_eq_zero
/-- info: 'TopComb.sum_hom_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_hom_eq_zero

#check TopComb.sum_smul_eq_of_fixed
/-- info: 'TopComb.sum_smul_eq_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_smul_eq_of_fixed

#check TopComb.exists_of_sum_smul_eq_zero
/-- info: 'TopComb.exists_of_sum_smul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_of_sum_smul_eq_zero

#check TopComb.relLength_le_of_inf_le
/-- info: 'TopComb.relLength_le_of_inf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relLength_le_of_inf_le

#check TopComb.relLength_le_of_le_sup
/-- info: 'TopComb.relLength_le_of_le_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relLength_le_of_le_sup

#check TopComb.CechBorel.smulCohomologyMap_modCoeff_apply
/-- info: 'TopComb.CechBorel.smulCohomologyMap_modCoeff_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.smulCohomologyMap_modCoeff_apply

#check TopComb.CechBorel.exists_nsmul_eq_smul_sub
/-- info: 'TopComb.CechBorel.exists_nsmul_eq_smul_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_nsmul_eq_smul_sub

#check TopComb.CechBorel.smulCohomologyMap_eq_of_nsmul_eq_zero
/-- info: 'TopComb.CechBorel.smulCohomologyMap_eq_of_nsmul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.smulCohomologyMap_eq_of_nsmul_eq_zero

#check TopComb.CechBorel.hasTateBounds_of_trivial_mod
/-- info: 'TopComb.CechBorel.hasTateBounds_of_trivial_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.hasTateBounds_of_trivial_mod

#check TopComb.CechBorel.tsum_rank_fixed_le_of_trivial_mod
/-- info: 'TopComb.CechBorel.tsum_rank_fixed_le_of_trivial_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tsum_rank_fixed_le_of_trivial_mod

#check TopComb.OddPrime.exists_apply_of_ne_zero
/-- info: 'TopComb.OddPrime.exists_apply_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.exists_apply_of_ne_zero

#check TopComb.OddPrime.exists_apply_ne_zero
/-- info: 'TopComb.OddPrime.exists_apply_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.exists_apply_ne_zero

#check TopComb.OddPrime.exists_mul_ne_zero_of_apply_ne_zero
/-- info: 'TopComb.OddPrime.exists_mul_ne_zero_of_apply_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.exists_mul_ne_zero_of_apply_ne_zero

#check TopComb.OddPrime.exists_mul_ne_zero
/-- info: 'TopComb.OddPrime.exists_mul_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.exists_mul_ne_zero

#check TopComb.OddPrime.exists_mul_mul_ne_zero
/-- info: 'TopComb.OddPrime.exists_mul_mul_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.exists_mul_mul_ne_zero

#check TopComb.OddPrime.card_le_sum_finrank
/-- info: 'TopComb.OddPrime.card_le_sum_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.card_le_sum_finrank

#check TopComb.OddPrime.mem_of_card_eq
/-- info: 'TopComb.OddPrime.mem_of_card_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.mem_of_card_eq

#check TopComb.OddPrime.exists_smul_eq_of_card_eq
/-- info: 'TopComb.OddPrime.exists_smul_eq_of_card_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.exists_smul_eq_of_card_eq

#check TopComb.OddPrime.ne_zero_of_mul_ne_zero
/-- info: 'TopComb.OddPrime.ne_zero_of_mul_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.ne_zero_of_mul_ne_zero

#check TopComb.OddPrime.isTruncatedPolynomial_two_of_mul_ne_zero
/-- info: 'TopComb.OddPrime.isTruncatedPolynomial_two_of_mul_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.isTruncatedPolynomial_two_of_mul_ne_zero

#check TopComb.OddPrime.isTruncatedPolynomial_three_of_mul_ne_zero
/-- info: 'TopComb.OddPrime.isTruncatedPolynomial_three_of_mul_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.isTruncatedPolynomial_three_of_mul_ne_zero

#check TopComb.OddPrime.injective_of_surjective
/-- info: 'TopComb.OddPrime.injective_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.injective_of_surjective

#check TopComb.OddPrime.SpannedByPair.sub
/-- info: 'TopComb.OddPrime.SpannedByPair.sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.SpannedByPair.sub

#check TopComb.OddPrime.IndependentPair.sub
/-- info: 'TopComb.OddPrime.IndependentPair.sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.IndependentPair.sub

#check TopComb.OddPrime.SpannedByPair.independent
/-- info: 'TopComb.OddPrime.SpannedByPair.independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.SpannedByPair.independent

#check TopComb.OddPrime.eq_zero_of_sum_sphere_product_sign
/-- info: 'TopComb.OddPrime.eq_zero_of_sum_sphere_product_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.eq_zero_of_sum_sphere_product_sign

#check TopComb.OddPrime.even_of_mul_self_ne_zero
/-- info: 'TopComb.OddPrime.even_of_mul_self_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.even_of_mul_self_ne_zero

#check TopComb.OddPrime.exists_sphere_product_basis
/-- info: 'TopComb.OddPrime.exists_sphere_product_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.exists_sphere_product_basis

#check TopComb.OddPrime.component_mul_self_eq_zero
/-- info: 'TopComb.OddPrime.component_mul_self_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.component_mul_self_eq_zero

#check TopComb.OddPrime.connected_classification_aux
/-- info: 'TopComb.OddPrime.connected_classification_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.connected_classification_aux

#check TopComb.OddPrime.connected_classification
/-- info: 'TopComb.OddPrime.connected_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.connected_classification

#check TopComb.OddPrime.exists_pos_of_ne_constant
/-- info: 'TopComb.OddPrime.exists_pos_of_ne_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.exists_pos_of_ne_constant

#check TopComb.OddPrime.projective_part
/-- info: 'TopComb.OddPrime.projective_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.projective_part

#check TopComb.OddPrime.IsSphereAlgebra.mul_eq_zero
/-- info: 'TopComb.OddPrime.IsSphereAlgebra.mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.IsSphereAlgebra.mul_eq_zero

#check TopComb.OddPrime.IsSphereAlgebra.apply_ne_zero
/-- info: 'TopComb.OddPrime.IsSphereAlgebra.apply_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.IsSphereAlgebra.apply_ne_zero

#check TopComb.OddPrime.IsSphereAlgebra.eq_zero_of_even
/-- info: 'TopComb.OddPrime.IsSphereAlgebra.eq_zero_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.IsSphereAlgebra.eq_zero_of_even

#check TopComb.OddPrime.IsSphereAlgebra.exists_constant
/-- info: 'TopComb.OddPrime.IsSphereAlgebra.exists_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.IsSphereAlgebra.exists_constant

#check TopComb.OddPrime.even_generator
/-- info: 'TopComb.OddPrime.even_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.even_generator

#check TopComb.OddPrime.two_spheres
/-- info: 'TopComb.OddPrime.two_spheres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.two_spheres

#check TopComb.CechBorel.borelOf_mul_comm_sign
/-- info: 'TopComb.CechBorel.borelOf_mul_comm_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelOf_mul_comm_sign

#check TopComb.CechBorel.sum_of_apply_prime
/-- info: 'TopComb.CechBorel.sum_of_apply_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sum_of_apply_prime

#check TopComb.CechBorel.toCech_trivialEquiv
/-- info: 'TopComb.CechBorel.toCech_trivialEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCech_trivialEquiv

#check TopComb.CechBorel.evenEval_of_trivialEquiv
/-- info: 'TopComb.CechBorel.evenEval_of_trivialEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evenEval_of_trivialEquiv

#check TopComb.CechBorel.evenEval_pull_mul_base
/-- info: 'TopComb.CechBorel.evenEval_pull_mul_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evenEval_pull_mul_base

#check TopComb.CechBorel.base_mul_pull
/-- info: 'TopComb.CechBorel.base_mul_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.base_mul_pull

#check TopComb.CechBorel.evenEval_one
/-- info: 'TopComb.CechBorel.evenEval_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evenEval_one

#check TopComb.CechBorel.evenEval_pull
/-- info: 'TopComb.CechBorel.evenEval_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evenEval_pull

#check TopComb.CechBorel.evenEval_mul
/-- info: 'TopComb.CechBorel.evenEval_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evenEval_mul

#check TopComb.CechBorel.dehomogenize_mul_right
/-- info: 'TopComb.CechBorel.dehomogenize_mul_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize_mul_right

#check TopComb.CechBorel.dehomogenize_apply
/-- info: 'TopComb.CechBorel.dehomogenize_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize_apply

#check TopComb.CechBorel.mem_evenPart_of_parity
/-- info: 'TopComb.CechBorel.mem_evenPart_of_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.mem_evenPart_of_parity

#check TopComb.CechBorel.dehomogenize_apply_of_lt_prime
/-- info: 'TopComb.CechBorel.dehomogenize_apply_of_lt_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize_apply_of_lt_prime

#check TopComb.CechBorel.dehomogenize_apply_self_prime
/-- info: 'TopComb.CechBorel.dehomogenize_apply_self_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize_apply_self_prime

#check TopComb.CechBorel.evenEval_apply
/-- info: 'TopComb.CechBorel.evenEval_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evenEval_apply

#check TopComb.CechBorel.evenEval_apply_ne_zero
/-- info: 'TopComb.CechBorel.evenEval_apply_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evenEval_apply_ne_zero

#check TopComb.CechBorel.evenEval_apply_self
/-- info: 'TopComb.CechBorel.evenEval_apply_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evenEval_apply_self

#check TopComb.CechBorel.fixedEvenEval_mul
/-- info: 'TopComb.CechBorel.fixedEvenEval_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedEvenEval_mul

#check TopComb.CechBorel.fixedEvenEval_one
/-- info: 'TopComb.CechBorel.fixedEvenEval_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedEvenEval_one

#check TopComb.CechBorel.fixedEvenEval_wAct
/-- info: 'TopComb.CechBorel.fixedEvenEval_wAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedEvenEval_wAct

#check TopComb.CechBorel.fixedEvenEval_of
/-- info: 'TopComb.CechBorel.fixedEvenEval_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedEvenEval_of

#check TopComb.CechBorel.fixedEvenEval_apply_ne_zero
/-- info: 'TopComb.CechBorel.fixedEvenEval_apply_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedEvenEval_apply_ne_zero

#check TopComb.CechBorel.fixedEvenEval_apply_self
/-- info: 'TopComb.CechBorel.fixedEvenEval_apply_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedEvenEval_apply_self

#check TopComb.CechBorel.exists_fixedEvenEval_eq
/-- info: 'TopComb.CechBorel.exists_fixedEvenEval_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_fixedEvenEval_eq

#check TopComb.Cech.cohomologyRing_of_mul_of_comm
/-- info: 'TopComb.Cech.cohomologyRing_of_mul_of_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyRing_of_mul_of_comm

#check TopComb.Cech.ext_cohomologyRingMap_of_isClopen
/-- info: 'TopComb.Cech.ext_cohomologyRingMap_of_isClopen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ext_cohomologyRingMap_of_isClopen

#check TopComb.Cech.IsModCohomologySphere.isSphereAlgebra
/-- info: 'TopComb.Cech.IsModCohomologySphere.isSphereAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsModCohomologySphere.isSphereAlgebra

#check TopComb.OddPrime.SpannedByPair.map
/-- info: 'TopComb.OddPrime.SpannedByPair.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.SpannedByPair.map

#check TopComb.CechBorel.exists_generators_fixedPoints
/-- info: 'TopComb.CechBorel.exists_generators_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_generators_fixedPoints

#check TopComb.CechBorel.sphereProduct_of_totallyNonhomologous
/-- info: 'TopComb.CechBorel.sphereProduct_of_totallyNonhomologous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sphereProduct_of_totallyNonhomologous

#check TopComb.CechBorel.equivariant_of_trivial
/-- info: 'TopComb.CechBorel.equivariant_of_trivial' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.equivariant_of_trivial

#check TopComb.CechBorel.fromBase_natural
/-- info: 'TopComb.CechBorel.fromBase_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fromBase_natural

#check TopComb.CechBorel.baseRingMap_natural
/-- info: 'TopComb.CechBorel.baseRingMap_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.baseRingMap_natural

#check TopComb.CechBorel.dehomogenize_natural
/-- info: 'TopComb.CechBorel.dehomogenize_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize_natural

#check TopComb.CechBorel.equivariant_const
/-- info: 'TopComb.CechBorel.equivariant_const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.equivariant_const

#check TopComb.CechBorel.atPoint_wAct
/-- info: 'TopComb.CechBorel.atPoint_wAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.atPoint_wAct

#check TopComb.CechBorel.atPoint_one
/-- info: 'TopComb.CechBorel.atPoint_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.atPoint_one

#check TopComb.CechBorel.atPoint_wAct_one_ne_zero
/-- info: 'TopComb.CechBorel.atPoint_wAct_one_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.atPoint_wAct_one_ne_zero

#check TopComb.CechBorel.restrict_fixedDehomogenize_eq_zero
/-- info: 'TopComb.CechBorel.restrict_fixedDehomogenize_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.restrict_fixedDehomogenize_eq_zero

#check TopComb.CechBorel.pairPull_eq_zero_of_fixedDehomogenize
/-- info: 'TopComb.CechBorel.pairPull_eq_zero_of_fixedDehomogenize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pairPull_eq_zero_of_fixedDehomogenize

#check TopComb.CechBorel.TTorsion.of_restrict_eq_zero
/-- info: 'TopComb.CechBorel.TTorsion.of_restrict_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.TTorsion.of_restrict_eq_zero

#check TopComb.CechBorel.toCech_finiteTransfer
/-- info: 'TopComb.CechBorel.toCech_finiteTransfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCech_finiteTransfer

#check TopComb.CechBorel.kernelToCech_diffToKernel
/-- info: 'TopComb.CechBorel.kernelToCech_diffToKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.kernelToCech_diffToKernel

#check TopComb.CechBorel.exists_kernelSum
/-- info: 'TopComb.CechBorel.exists_kernelSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_kernelSum

#check TopComb.CechBorel.coeffCohomologyMap_rightPairing
/-- info: 'TopComb.CechBorel.coeffCohomologyMap_rightPairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffCohomologyMap_rightPairing

#check TopComb.CechBorel.classifyingCup_eq_zero_of_odd
/-- info: 'TopComb.CechBorel.classifyingCup_eq_zero_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.classifyingCup_eq_zero_of_odd

#check TopComb.CechBorel.finiteTransfer_eq_zero_of_eq
/-- info: 'TopComb.CechBorel.finiteTransfer_eq_zero_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.finiteTransfer_eq_zero_of_eq

#check TopComb.CechBorel.kernelToCech_eq_zero_of_tTorsion
/-- info: 'TopComb.CechBorel.kernelToCech_eq_zero_of_tTorsion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.kernelToCech_eq_zero_of_tTorsion

#check TopComb.CechBorel.restrict_fromKernelConnecting_ne_zero
/-- info: 'TopComb.CechBorel.restrict_fromKernelConnecting_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.restrict_fromKernelConnecting_ne_zero

#check TopComb.CechBorel.mem_of_lifts_of_lt
/-- info: 'TopComb.CechBorel.mem_of_lifts_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.mem_of_lifts_of_lt

#check TopComb.CechBorel.exists_lift_zero
/-- info: 'TopComb.CechBorel.exists_lift_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_lift_zero

#check TopComb.CechBorel.exists_connecting_eq
/-- info: 'TopComb.CechBorel.exists_connecting_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_connecting_eq

#check TopComb.CechBorel.exists_act_wAct_eq
/-- info: 'TopComb.CechBorel.exists_act_wAct_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_act_wAct_eq

#check TopComb.CechBorel.exists_tTwo_act_wAct_eq
/-- info: 'TopComb.CechBorel.exists_tTwo_act_wAct_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_tTwo_act_wAct_eq

#check TopComb.CechBorel.eq_zero_of_tTwo_act
/-- info: 'TopComb.CechBorel.eq_zero_of_tTwo_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.eq_zero_of_tTwo_act

#check TopComb.CechBorel.exists_atPoint_sub_eq_zero
/-- info: 'TopComb.CechBorel.exists_atPoint_sub_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_atPoint_sub_eq_zero

#check TopComb.CechBorel.act_mem_liftSpan
/-- info: 'TopComb.CechBorel.act_mem_liftSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.act_mem_liftSpan

#check TopComb.CechBorel.exists_lift_atPoint_eq_zero
/-- info: 'TopComb.CechBorel.exists_lift_atPoint_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_lift_atPoint_eq_zero

#check TopComb.CechBorel.exists_connecting_eq_smul
/-- info: 'TopComb.CechBorel.exists_connecting_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_connecting_eq_smul

#check TopComb.CechBorel.exists_cup_ne_zero
/-- info: 'TopComb.CechBorel.exists_cup_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_cup_ne_zero

#check TopComb.CechBorel.apply_zero_eq_zero
/-- info: 'TopComb.CechBorel.apply_zero_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.apply_zero_eq_zero

#check TopComb.CechBorel.fixedDehomogenize_mul_ne_zero
/-- info: 'TopComb.CechBorel.fixedDehomogenize_mul_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedDehomogenize_mul_ne_zero

#check TopComb.CechBorel.fixedDehomogenize_mul_ne_zero'
/-- info: 'TopComb.CechBorel.fixedDehomogenize_mul_ne_zero'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedDehomogenize_mul_ne_zero'

#check TopComb.CechBorel.le_of_fixedDehomogenize_apply_ne_zero
/-- info: 'TopComb.CechBorel.le_of_fixedDehomogenize_apply_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.le_of_fixedDehomogenize_apply_ne_zero

#check TopComb.CechBorel.HasNonzeroProducts.false_of_sphere
/-- info: 'TopComb.CechBorel.HasNonzeroProducts.false_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.HasNonzeroProducts.false_of_sphere

#check TopComb.CechBorel.HasNonzeroProducts.cases_of_even
/-- info: 'TopComb.CechBorel.HasNonzeroProducts.cases_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.HasNonzeroProducts.cases_of_even

#check TopComb.sum_range_eq_evenRank_add_oddRank
/-- info: 'TopComb.sum_range_eq_evenRank_add_oddRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_range_eq_evenRank_add_oddRank

#check TopComb.sum_range_sign_eq
/-- info: 'TopComb.sum_range_sign_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_range_sign_eq

#check TopComb.evenRank_add
/-- info: 'TopComb.evenRank_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.evenRank_add

#check TopComb.oddRank_add
/-- info: 'TopComb.oddRank_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oddRank_add

#check TopComb.evenRank_ite
/-- info: 'TopComb.evenRank_ite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.evenRank_ite

#check TopComb.oddRank_ite
/-- info: 'TopComb.oddRank_ite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oddRank_ite

#check TopComb.le_evenRank
/-- info: 'TopComb.le_evenRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_evenRank

#check TopComb.le_oddRank
/-- info: 'TopComb.le_oddRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_oddRank

#check TopComb.eq_zero_or_of_prime_dvd
/-- info: 'TopComb.eq_zero_or_of_prime_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_or_of_prime_dvd

#check TopComb.CechBorel.gradedEulerChar_eq
/-- info: 'TopComb.CechBorel.gradedEulerChar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.gradedEulerChar_eq

#check TopComb.CechBorel.totalRank_eq_evenRank_add_oddRank
/-- info: 'TopComb.CechBorel.totalRank_eq_evenRank_add_oddRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.totalRank_eq_evenRank_add_oddRank

#check TopComb.CechBorel.evenRank_sub_oddRank_dvd
/-- info: 'TopComb.CechBorel.evenRank_sub_oddRank_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evenRank_sub_oddRank_dvd

#check TopComb.CechBorel.sum_cohomologyRank_le_of_trivial
/-- info: 'TopComb.CechBorel.sum_cohomologyRank_le_of_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sum_cohomologyRank_le_of_trivial

#check TopComb.CechBorel.evenRank_le_of_trivial
/-- info: 'TopComb.CechBorel.evenRank_le_of_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evenRank_le_of_trivial

#check TopComb.CechBorel.oddRank_le_of_trivial
/-- info: 'TopComb.CechBorel.oddRank_le_of_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.oddRank_le_of_trivial

#check TopComb.Cech.IsCohomologySphereProduct.evenRank_eq
/-- info: 'TopComb.Cech.IsCohomologySphereProduct.evenRank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCohomologySphereProduct.evenRank_eq

#check TopComb.OddPrime.eigenvalue_eq_zero
/-- info: 'TopComb.OddPrime.eigenvalue_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.eigenvalue_eq_zero

#check TopComb.OddPrime.eq_zero_of_finrank_le_one
/-- info: 'TopComb.OddPrime.eq_zero_of_finrank_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.eq_zero_of_finrank_le_one

#check TopComb.OddPrime.exists_apply_ne_zero_apply_apply_eq_zero
/-- info: 'TopComb.OddPrime.exists_apply_ne_zero_apply_apply_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddPrime.exists_apply_ne_zero_apply_apply_eq_zero

#check TopComb.CechBorel.translationDiff_apply
/-- info: 'TopComb.CechBorel.translationDiff_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.translationDiff_apply

#check TopComb.CechBorel.iterate_translationDiff
/-- info: 'TopComb.CechBorel.iterate_translationDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.iterate_translationDiff

#check TopComb.CechBorel.cohomologyRingMap_smul_of
/-- info: 'TopComb.CechBorel.cohomologyRingMap_smul_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyRingMap_smul_of

#check TopComb.CechBorel.smulCohomologyMap_eq_id_of_translationDiff
/-- info: 'TopComb.CechBorel.smulCohomologyMap_eq_id_of_translationDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.smulCohomologyMap_eq_id_of_translationDiff

#check TopComb.CechBorel.two_ne_zero_of_ne_two
/-- info: 'TopComb.CechBorel.two_ne_zero_of_ne_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.two_ne_zero_of_ne_two

#check TopComb.CechBorel.exists_translationDiff_ne_zero
/-- info: 'TopComb.CechBorel.exists_translationDiff_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_translationDiff_ne_zero

#check TopComb.CechBorel.exists_lift_of_sphereProduct
/-- info: 'TopComb.CechBorel.exists_lift_of_sphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_lift_of_sphereProduct

#check TopComb.CechBorel.toCech_wAct_one
/-- info: 'TopComb.CechBorel.toCech_wAct_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCech_wAct_one

#check TopComb.CechBorel.totallyNonhomologous_of_lifts
/-- info: 'TopComb.CechBorel.totallyNonhomologous_of_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.totallyNonhomologous_of_lifts

#check TopComb.CechBorel.totallyNonhomologous_of_eq
/-- info: 'TopComb.CechBorel.totallyNonhomologous_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.totallyNonhomologous_of_eq

#check TopComb.CechBorel.exists_lift_and_connecting
/-- info: 'TopComb.CechBorel.exists_lift_and_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_lift_and_connecting

#check TopComb.CechBorel.hasNonzeroProducts_of_even
/-- info: 'TopComb.CechBorel.hasNonzeroProducts_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.hasNonzeroProducts_of_even

#check TopComb.CechBorel.toCech_finiteTransfer_eq_zero
/-- info: 'TopComb.CechBorel.toCech_finiteTransfer_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCech_finiteTransfer_eq_zero

#check TopComb.CechBorel.hasNonzeroProducts_of_translationDiff
/-- info: 'TopComb.CechBorel.hasNonzeroProducts_of_translationDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.hasNonzeroProducts_of_translationDiff

#check TopComb.CechBorel.coeffCohomologyMap_natural
/-- info: 'TopComb.CechBorel.coeffCohomologyMap_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffCohomologyMap_natural

#check TopComb.CechBorel.toKernelConnecting_natural
/-- info: 'TopComb.CechBorel.toKernelConnecting_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toKernelConnecting_natural

#check TopComb.CechBorel.shapiroIso_natural
/-- info: 'TopComb.CechBorel.shapiroIso_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.shapiroIso_natural

#check TopComb.CechBorel.diffToKernel_natural
/-- info: 'TopComb.CechBorel.diffToKernel_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.diffToKernel_natural

#check TopComb.CechBorel.tTorsion_of_free
/-- info: 'TopComb.CechBorel.tTorsion_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tTorsion_of_free

#check TopComb.CechBorel.bijective_crossMap_unitSphere
/-- info: 'TopComb.CechBorel.bijective_crossMap_unitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_crossMap_unitSphere

#check TopComb.CechBorel.exists_freeSphere
/-- info: 'TopComb.CechBorel.exists_freeSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_freeSphere

#check TopComb.CechBorel.IsModCohomologySphere.finiteDimensional
/-- info: 'TopComb.CechBorel.IsModCohomologySphere.finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.IsModCohomologySphere.finiteDimensional

#check TopComb.CechBorel.IsModCohomologySphere.finrank_eq
/-- info: 'TopComb.CechBorel.IsModCohomologySphere.finrank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.IsModCohomologySphere.finrank_eq

#check TopComb.CechBorel.exists_connecting_sphere
/-- info: 'TopComb.CechBorel.exists_connecting_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_connecting_sphere

#check TopComb.Cech.mem_of_crossMap_surjective
/-- info: 'TopComb.Cech.mem_of_crossMap_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_of_crossMap_surjective

#check TopComb.Cech.cohomologyRingMap_mul_ne_zero
/-- info: 'TopComb.Cech.cohomologyRingMap_mul_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyRingMap_mul_ne_zero

#check TopComb.CechBorel.TTorsion.pull
/-- info: 'TopComb.CechBorel.TTorsion.pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.TTorsion.pull

#check TopComb.CechBorel.toKernelConnecting_wAct
/-- info: 'TopComb.CechBorel.toKernelConnecting_wAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toKernelConnecting_wAct

#check TopComb.CechBorel.subsingleton_freeSphere_prod
/-- info: 'TopComb.CechBorel.subsingleton_freeSphere_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.subsingleton_freeSphere_prod

#check TopComb.CechBorel.translationDiff_freeSphere_prod
/-- info: 'TopComb.CechBorel.translationDiff_freeSphere_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.translationDiff_freeSphere_prod

#check TopComb.CechBorel.totallyNonhomologous_of_odd_of_even
/-- info: 'TopComb.CechBorel.totallyNonhomologous_of_odd_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.totallyNonhomologous_of_odd_of_even

#check TopComb.CechBorel.exists_sphere_of_ranks
/-- info: 'TopComb.CechBorel.exists_sphere_of_ranks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_sphere_of_ranks

#check TopComb.CechBorel.fixedPoints_sphereProduct
/-- info: 'TopComb.CechBorel.fixedPoints_sphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedPoints_sphereProduct
