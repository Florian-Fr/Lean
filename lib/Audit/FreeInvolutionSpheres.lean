module

import TopComb.Cech.FreeInvolutionSpheres
import TopComb.Cech.InfiniteSphere
import TopComb.Cech.OrientationIntegral
import TopComb.TransformationGroups.FixedStratumIntegral

/-! # Axiom audit of the library: free involutions on spheres, the infinite sphere and two-torsion

Prints the statements on unit spheres as Čech cohomology spheres, on Smith groups and equivariant
maps out of free spaces, on the chord retraction of `Sⁿ × Sⁿ − Δ`, Theorems III.8.3 and III.8.4 of
Bredon's *Introduction to Compact Transformation Groups* in Čech cohomology, the remark on the
infinite sphere after Corollary III.7.15 (p. 148), and the integral part of the remark after
Proposition IV.3.9 (p. 185), and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/FreeInvolutionSpheres.lean`. -/

#check @TopComb.Cech.surjective_cohomologyRestriction_singleton
/-- info: 'TopComb.Cech.surjective_cohomologyRestriction_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_cohomologyRestriction_singleton

#check @TopComb.Cech.subsingleton_cohomology_singleton
/-- info: 'TopComb.Cech.subsingleton_cohomology_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_singleton

#check @TopComb.Cech.closedConnecting_singleton_eq_zero
/-- info: 'TopComb.Cech.closedConnecting_singleton_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.closedConnecting_singleton_eq_zero

#check @TopComb.Cech.bijective_restrictMap_singleton
/-- info: 'TopComb.Cech.bijective_restrictMap_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_restrictMap_singleton

#check @TopComb.Cech.bijective_cohomologyRestriction_singleton_zero
/-- info: 'TopComb.Cech.bijective_cohomologyRestriction_singleton_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyRestriction_singleton_zero

#check @TopComb.Cech.rankENat_cohomology_singleton_zero
/-- info: 'TopComb.Cech.rankENat_cohomology_singleton_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rankENat_cohomology_singleton_zero

#check @TopComb.Cech.isModCohomologySphere_onePoint
/-- info: 'TopComb.Cech.isModCohomologySphere_onePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isModCohomologySphere_onePoint

#check @TopComb.Cech.isModCohomologySphere_sphere
/-- info: 'TopComb.Cech.isModCohomologySphere_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isModCohomologySphere_sphere

#check @TopComb.Cech.subsingleton_smithCohomology_of_injective_fixed
/-- info: 'TopComb.Cech.subsingleton_smithCohomology_of_injective_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_smithCohomology_of_injective_fixed

#check @TopComb.Cech.cohomologyMap_eq_zero_of_isEmpty_fixedPoints
/-- info: 'TopComb.Cech.cohomologyMap_eq_zero_of_isEmpty_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_eq_zero_of_isEmpty_fixedPoints

#check @TopComb.Cech.chordPoint
/-- info: 'TopComb.Cech.chordPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.chordPoint

#check @TopComb.Cech.sub_ne_zero_of_inner_lt_one
/-- info: 'TopComb.Cech.sub_ne_zero_of_inner_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sub_ne_zero_of_inner_lt_one

#check @TopComb.Cech.inner_lt_one_of_ne
/-- info: 'TopComb.Cech.inner_lt_one_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.inner_lt_one_of_ne

#check @TopComb.Cech.norm_chordPoint
/-- info: 'TopComb.Cech.norm_chordPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.norm_chordPoint

#check @TopComb.Cech.chordPoint_ne
/-- info: 'TopComb.Cech.chordPoint_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.chordPoint_ne

#check @TopComb.Cech.chordPoint_eq_of_norm
/-- info: 'TopComb.Cech.chordPoint_eq_of_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.chordPoint_eq_of_norm

#check @TopComb.Cech.continuous_chordPoint
/-- info: 'TopComb.Cech.continuous_chordPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_chordPoint

#check @TopComb.Cech.DeletedSquare
/-- info: 'TopComb.Cech.DeletedSquare' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.DeletedSquare

#check @TopComb.Cech.norm_coe_sphere
/-- info: 'TopComb.Cech.norm_coe_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.norm_coe_sphere

#check @TopComb.Cech.chordTarget
/-- info: 'TopComb.Cech.chordTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.chordTarget

#check @TopComb.Cech.inner_chordTarget_lt_one
/-- info: 'TopComb.Cech.inner_chordTarget_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.inner_chordTarget_lt_one

#check @TopComb.Cech.chordHomotopyFun
/-- info: 'TopComb.Cech.chordHomotopyFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.chordHomotopyFun

#check @TopComb.Cech.continuous_chordHomotopyFun
/-- info: 'TopComb.Cech.continuous_chordHomotopyFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_chordHomotopyFun

#check @TopComb.Cech.chordHomotopyFun_zero
/-- info: 'TopComb.Cech.chordHomotopyFun_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.chordHomotopyFun_zero

#check @TopComb.Cech.chordHomotopyFun_one
/-- info: 'TopComb.Cech.chordHomotopyFun_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.chordHomotopyFun_one

#check @TopComb.Cech.injective_cohomologyMap_deletedSquare
/-- info: 'TopComb.Cech.injective_cohomologyMap_deletedSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_cohomologyMap_deletedSquare

#check @TopComb.Cech.finitistic_deletedSquare
/-- info: 'TopComb.Cech.finitistic_deletedSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finitistic_deletedSquare

#check @TopComb.Cech.involutionAction
/-- info: 'TopComb.Cech.involutionAction' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.involutionAction

#check @TopComb.Cech.involutionAction_smul
/-- info: 'TopComb.Cech.involutionAction_smul' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.involutionAction_smul

#check @TopComb.Cech.involutionAction_neg_one_smul
/-- info: 'TopComb.Cech.involutionAction_neg_one_smul' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.involutionAction_neg_one_smul

#check @TopComb.Cech.continuousConstSMul_involutionAction
/-- info: 'TopComb.Cech.continuousConstSMul_involutionAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuousConstSMul_involutionAction

#check @TopComb.Cech.mem_fixedPoints_involutionAction
/-- info: 'TopComb.Cech.mem_fixedPoints_involutionAction' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_fixedPoints_involutionAction

#check @TopComb.Cech.nat_card_units_int
/-- info: 'TopComb.Cech.nat_card_units_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nat_card_units_int

#check @TopComb.Cech.mem_zpowers_neg_one
/-- info: 'TopComb.Cech.mem_zpowers_neg_one' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_zpowers_neg_one

#check @TopComb.Cech.deletedSquareSwap
/-- info: 'TopComb.Cech.deletedSquareSwap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.deletedSquareSwap

#check @TopComb.Cech.deletedSquareSwap_involutive
/-- info: 'TopComb.Cech.deletedSquareSwap_involutive' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.deletedSquareSwap_involutive

#check @TopComb.Cech.continuous_deletedSquareSwap
/-- info: 'TopComb.Cech.continuous_deletedSquareSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_deletedSquareSwap

#check @TopComb.Cech.deletedSquareSwap_eq_self_iff
/-- info: 'TopComb.Cech.deletedSquareSwap_eq_self_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.deletedSquareSwap_eq_self_iff

#check @TopComb.Cech.cohomologyMap_eq_zero_of_free_involution
/-- info: 'TopComb.Cech.cohomologyMap_eq_zero_of_free_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_eq_zero_of_free_involution

#check @TopComb.Cech.mul_comm_of_free_sphere
/-- info: 'TopComb.Cech.mul_comm_of_free_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mul_comm_of_free_sphere

#check @TopComb.Cech.isAcyclic_of_contractibleSpace
/-- info: 'TopComb.Cech.isAcyclic_of_contractibleSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclic_of_contractibleSpace

#check @TopComb.Cech.not_finitistic_of_free_involution
/-- info: 'TopComb.Cech.not_finitistic_of_free_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.not_finitistic_of_free_involution

#check @TopComb.Cech.infiniteSphere
/-- info: 'TopComb.Cech.infiniteSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.infiniteSphere

#check @TopComb.Cech.lpShiftFun
/-- info: 'TopComb.Cech.lpShiftFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lpShiftFun

#check @TopComb.Cech.lpShiftFun_zero
/-- info: 'TopComb.Cech.lpShiftFun_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lpShiftFun_zero

#check @TopComb.Cech.lpShiftFun_succ
/-- info: 'TopComb.Cech.lpShiftFun_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lpShiftFun_succ

#check @TopComb.Cech.lp_two_toReal
/-- info: 'TopComb.Cech.lp_two_toReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lp_two_toReal

#check @TopComb.Cech.tsum_lpShiftFun
/-- info: 'TopComb.Cech.tsum_lpShiftFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tsum_lpShiftFun

#check @TopComb.Cech.memℓp_lpShiftFun
/-- info: 'TopComb.Cech.memℓp_lpShiftFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.memℓp_lpShiftFun

#check @TopComb.Cech.lpShift
/-- info: 'TopComb.Cech.lpShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lpShift

#check @TopComb.Cech.lpShift_apply_zero
/-- info: 'TopComb.Cech.lpShift_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lpShift_apply_zero

#check @TopComb.Cech.lpShift_apply_succ
/-- info: 'TopComb.Cech.lpShift_apply_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lpShift_apply_succ

#check @TopComb.Cech.norm_lpShift
/-- info: 'TopComb.Cech.norm_lpShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.norm_lpShift

#check @TopComb.Cech.continuous_lpShift
/-- info: 'TopComb.Cech.continuous_lpShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_lpShift

#check @TopComb.Cech.infiniteSphereNormalize
/-- info: 'TopComb.Cech.infiniteSphereNormalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.infiniteSphereNormalize

#check @TopComb.Cech.infiniteSphereNormalize_apply_eq
/-- info: 'TopComb.Cech.infiniteSphereNormalize_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.infiniteSphereNormalize_apply_eq

#check @TopComb.Cech.exists_lpShift_eq_zero
/-- info: 'TopComb.Cech.exists_lpShift_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_lpShift_eq_zero

#check @TopComb.Cech.lp_exists_combination_eq_zero
/-- info: 'TopComb.Cech.lp_exists_combination_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lp_exists_combination_eq_zero

#check @TopComb.Cech.lp_combination_apply
/-- info: 'TopComb.Cech.lp_combination_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lp_combination_apply

#check @TopComb.Cech.lpUnitVector₀
/-- info: 'TopComb.Cech.lpUnitVector₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lpUnitVector₀

#check @TopComb.Cech.norm_lpUnitVector₀
/-- info: 'TopComb.Cech.norm_lpUnitVector₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.norm_lpUnitVector₀

#check @TopComb.Cech.lpUnitVector₀_apply_zero
/-- info: 'TopComb.Cech.lpUnitVector₀_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lpUnitVector₀_apply_zero

#check @TopComb.Cech.lpUnitVector₀_mem
/-- info: 'TopComb.Cech.lpUnitVector₀_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lpUnitVector₀_mem

#check @TopComb.Cech.lpShift_segment_ne_zero
/-- info: 'TopComb.Cech.lpShift_segment_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lpShift_segment_ne_zero

#check @TopComb.Cech.lpShift_unitVector₀_segment_ne_zero
/-- info: 'TopComb.Cech.lpShift_unitVector₀_segment_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lpShift_unitVector₀_segment_ne_zero

#check @TopComb.Cech.infiniteSphereShift
/-- info: 'TopComb.Cech.infiniteSphereShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.infiniteSphereShift

#check @TopComb.Cech.continuous_infiniteSphere_segment
/-- info: 'TopComb.Cech.continuous_infiniteSphere_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_infiniteSphere_segment

#check @TopComb.Cech.continuous_infiniteSphere_snd
/-- info: 'TopComb.Cech.continuous_infiniteSphere_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_infiniteSphere_snd

#check @TopComb.Cech.infiniteSphereShiftHomotopy
/-- info: 'TopComb.Cech.infiniteSphereShiftHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.infiniteSphereShiftHomotopy

#check @TopComb.Cech.infiniteSphereConstHomotopy
/-- info: 'TopComb.Cech.infiniteSphereConstHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.infiniteSphereConstHomotopy

#check @TopComb.Cech.contractibleSpace_infiniteSphere
/-- info: 'TopComb.Cech.contractibleSpace_infiniteSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.contractibleSpace_infiniteSphere

#check @TopComb.Cech.isAcyclic_infiniteSphere
/-- info: 'TopComb.Cech.isAcyclic_infiniteSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclic_infiniteSphere

#check @TopComb.Cech.infiniteSphereNeg
/-- info: 'TopComb.Cech.infiniteSphereNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.infiniteSphereNeg

#check @TopComb.Cech.continuous_infiniteSphereNeg
/-- info: 'TopComb.Cech.continuous_infiniteSphereNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_infiniteSphereNeg

#check @TopComb.Cech.infiniteSphereNeg_involutive
/-- info: 'TopComb.Cech.infiniteSphereNeg_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.infiniteSphereNeg_involutive

#check @TopComb.Cech.infiniteSphereNeg_ne
/-- info: 'TopComb.Cech.infiniteSphereNeg_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.infiniteSphereNeg_ne

#check @TopComb.Cech.not_finitistic_infiniteSphere
/-- info: 'TopComb.Cech.not_finitistic_infiniteSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.not_finitistic_infiniteSphere

#check @TopComb.Cech.exists_two_torsion_of_map
/-- info: 'TopComb.Cech.exists_two_torsion_of_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_two_torsion_of_map

#check @TopComb.Cech.two_nsmul_eq_zero_of_zmod_two
/-- info: 'TopComb.Cech.two_nsmul_eq_zero_of_zmod_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.two_nsmul_eq_zero_of_zmod_two

#check @TopComb.Cech.injective_toInftyMap_of_isProperMap
/-- info: 'TopComb.Cech.injective_toInftyMap_of_isProperMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_toInftyMap_of_isProperMap

#check @TopComb.Cech.injective_toInftyMap_zmod_two_of_isProperMap
/-- info: 'TopComb.Cech.injective_toInftyMap_zmod_two_of_isProperMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_toInftyMap_zmod_two_of_isProperMap

#check @TopComb.Cech.IsOpenCell.preimage_of_isOpenEmbedding
/-- info: 'TopComb.Cech.IsOpenCell.preimage_of_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOpenCell.preimage_of_isOpenEmbedding

#check @TopComb.Cech.exists_two_torsion_of_not_isOrientable
/-- info: 'TopComb.Cech.exists_two_torsion_of_not_isOrientable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_two_torsion_of_not_isOrientable


#check @TopComb.exists_isOpenCell_injective_toInftyMap_zmod_two
/-- info: 'TopComb.exists_isOpenCell_injective_toInftyMap_zmod_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOpenCell_injective_toInftyMap_zmod_two

#check @TopComb.exists_two_torsion_cohomology_of_subset
/-- info: 'TopComb.exists_two_torsion_cohomology_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_two_torsion_cohomology_of_subset
