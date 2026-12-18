module

import TopComb.Cech.NewmanDiameter

/-! # Axiom audit of the library: Newman's theorem on manifolds

Prints the statements of Theorems III.9.4 and III.9.5 and Corollaries III.9.6 and III.9.7 of
Bredon's *Introduction to Compact Transformation Groups*, with the lemmas of their proofs, and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/CechNewmanManifold.lean`. -/

#check TopComb.exists_prime_pow_mem_of_pow_mem
/-- info: 'TopComb.exists_prime_pow_mem_of_pow_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_prime_pow_mem_of_pow_mem

#check TopComb.exists_prime_pow_mem_of_isClosed
/-- info: 'TopComb.exists_prime_pow_mem_of_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_prime_pow_mem_of_isClosed

#check TopComb.Cech.surjective_toCohomology_comap_onePointCollapse
/-- info: 'TopComb.Cech.surjective_toCohomology_comap_onePointCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_toCohomology_comap_onePointCollapse

#check TopComb.Cech.false_of_forall_orbit_subset_onePointCollapse
/-- info: 'TopComb.Cech.false_of_forall_orbit_subset_onePointCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.false_of_forall_orbit_subset_onePointCollapse

#check TopComb.Cech.isOpen_setOf_forall_smul_mem_of_compactSpace
/-- info: 'TopComb.Cech.isOpen_setOf_forall_smul_mem_of_compactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOpen_setOf_forall_smul_mem_of_compactSpace

#check TopComb.Cech.exists_saturation
/-- info: 'TopComb.Cech.exists_saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_saturation

#check TopComb.Cech.symm_mem_of_mem_chartImage
/-- info: 'TopComb.Cech.symm_mem_of_mem_chartImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.symm_mem_of_mem_chartImage

#check TopComb.Cech.mem_target_of_mem_chartImage
/-- info: 'TopComb.Cech.mem_target_of_mem_chartImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_target_of_mem_chartImage

#check TopComb.Cech.chartMulAction
/-- info: 'TopComb.Cech.chartMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.chartMulAction

#check TopComb.Cech.chartMulAction_smul_coe
/-- info: 'TopComb.Cech.chartMulAction_smul_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.chartMulAction_smul_coe

#check TopComb.Cech.continuous_chartMulAction_smul
/-- info: 'TopComb.Cech.continuous_chartMulAction_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_chartMulAction_smul

#check TopComb.Cech.forall_smul_eq_of_forall_blowUpFun_mem
/-- info: 'TopComb.Cech.forall_smul_eq_of_forall_blowUpFun_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.forall_smul_eq_of_forall_blowUpFun_mem

#check TopComb.Cech.mem_fixedPoints_of_smul_mem
/-- info: 'TopComb.Cech.mem_fixedPoints_of_smul_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_fixedPoints_of_smul_mem

#check TopComb.Cech.blowUpFun_eq_infty
/-- info: 'TopComb.Cech.blowUpFun_eq_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.blowUpFun_eq_infty

#check TopComb.Cech.subsingleton_of_chartedSpace_zero
/-- info: 'TopComb.Cech.subsingleton_of_chartedSpace_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_of_chartedSpace_zero

#check TopComb.Cech.not_subsingleton_of_faithfulSMul
/-- info: 'TopComb.Cech.not_subsingleton_of_faithfulSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.not_subsingleton_of_faithfulSMul

#check TopComb.Cech.isClosed_fixedPoints_of_continuousSMul
/-- info: 'TopComb.Cech.isClosed_fixedPoints_of_continuousSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_fixedPoints_of_continuousSMul

#check TopComb.Cech.interior_fixedPoints_eq_empty
/-- info: 'TopComb.Cech.interior_fixedPoints_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.interior_fixedPoints_eq_empty

#check TopComb.Cech.exists_finite_covering_not_forall_orbit_subset
/-- info: 'TopComb.Cech.exists_finite_covering_not_forall_orbit_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_finite_covering_not_forall_orbit_subset

#check TopComb.Cech.exists_pos_forall_exists_lt_diam_orbit
/-- info: 'TopComb.Cech.exists_pos_forall_exists_lt_diam_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_pos_forall_exists_lt_diam_orbit

#check TopComb.Cech.false_of_forall_dist_le
/-- info: 'TopComb.Cech.false_of_forall_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.false_of_forall_dist_le

#check TopComb.Cech.not_exists_forall_diam_orbit_le
/-- info: 'TopComb.Cech.not_exists_forall_diam_orbit_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.not_exists_forall_diam_orbit_le
