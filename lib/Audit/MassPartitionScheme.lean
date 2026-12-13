module

import TopComb.MassPartition.Scheme
import TopComb.Basic.AverageGroup

/-! # Axiom audit of the library: the `W_k` scheme and the reductions for `Δ(j, k)`

Prints the principal statements of `TopComb/Basic/AverageGroup.lean`,
`TopComb/MassPartition/Reductions.lean` and `TopComb/MassPartition/Scheme.lean` and checks that
each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on
no `sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/MassPartitionScheme.lean`. The
file imports only the modules of the results it checks, not the root `TopComb`. -/

#check TopComb.exists_equivariant_extension_group
/-- info: 'TopComb.exists_equivariant_extension_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_extension_group

#check TopComb.MassPartition.IsMass.sum_measure_affineOrthant
/-- info: 'TopComb.MassPartition.IsMass.sum_measure_affineOrthant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.IsMass.sum_measure_affineOrthant

#check TopComb.MassPartition.IsEquipartitionK.two_pow_mul
/-- info: 'TopComb.MassPartition.IsEquipartitionK.two_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.IsEquipartitionK.two_pow_mul

#check TopComb.MassPartition.IsEquipartitionK.le
/-- info: 'TopComb.MassPartition.IsEquipartitionK.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.IsEquipartitionK.le

#check TopComb.MassPartition.le_ramosBound
/-- info: 'TopComb.MassPartition.le_ramosBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.le_ramosBound

#check TopComb.MassPartition.le_massDelta
/-- info: 'TopComb.MassPartition.le_massDelta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.le_massDelta

#check TopComb.MassPartition.IsMass.restrict
/-- info: 'TopComb.MassPartition.IsMass.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.IsMass.restrict

#check TopComb.MassPartition.MassEquipartPropK.of_two_mul
/-- info: 'TopComb.MassPartition.MassEquipartPropK.of_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.MassEquipartPropK.of_two_mul

#check TopComb.MassPartition.massDelta_succ_le_two_mul
/-- info: 'TopComb.MassPartition.massDelta_succ_le_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massDelta_succ_le_two_mul

#check TopComb.MassPartition.isGroupAct_wkAct
/-- info: 'TopComb.MassPartition.isGroupAct_wkAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isGroupAct_wkAct

#check TopComb.MassPartition.isLinearGroupAct_tgtAct
/-- info: 'TopComb.MassPartition.isLinearGroupAct_tgtAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isLinearGroupAct_tgtAct

#check TopComb.MassPartition.IsWkMapOn.of_generators
/-- info: 'TopComb.MassPartition.IsWkMapOn.of_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.IsWkMapOn.of_generators

#check TopComb.MassPartition.forall_exists_zero_of_subset
/-- info: 'TopComb.MassPartition.forall_exists_zero_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.forall_exists_zero_of_subset

#check TopComb.MassPartition.forall_exists_zero_iff_not_exists_sphere
/-- info: 'TopComb.MassPartition.forall_exists_zero_iff_not_exists_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.forall_exists_zero_iff_not_exists_sphere

#check TopComb.MassPartition.exists_equivariant_extension_wk
/-- info: 'TopComb.MassPartition.exists_equivariant_extension_wk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_equivariant_extension_wk

#check TopComb.MassPartition.IsMass.continuous_measureReal_orthant
/-- info: 'TopComb.MassPartition.IsMass.continuous_measureReal_orthant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.IsMass.continuous_measureReal_orthant

#check TopComb.MassPartition.isWkMapOn_testMap
/-- info: 'TopComb.MassPartition.isWkMapOn_testMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isWkMapOn_testMap

#check TopComb.MassPartition.exists_isEquipartitionK_of_testMap_eq_zero
/-- info: 'TopComb.MassPartition.exists_isEquipartitionK_of_testMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_isEquipartitionK_of_testMap_eq_zero

#check TopComb.MassPartition.exists_testMap_eq_zero_of_isEquipartitionK
/-- info: 'TopComb.MassPartition.exists_testMap_eq_zero_of_isEquipartitionK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_testMap_eq_zero_of_isEquipartitionK

#check TopComb.MassPartition.wkAct_mem_freeConfig
/-- info: 'TopComb.MassPartition.wkAct_mem_freeConfig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.wkAct_mem_freeConfig

#check TopComb.MassPartition.isOpen_freeConfig
/-- info: 'TopComb.MassPartition.isOpen_freeConfig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isOpen_freeConfig

#check TopComb.MassPartition.mem_freeConfig_of_testMap_eq_zero
/-- info: 'TopComb.MassPartition.mem_freeConfig_of_testMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.mem_freeConfig_of_testMap_eq_zero

#check TopComb.MassPartition.exists_testMap_eq_zero_iff_free
/-- info: 'TopComb.MassPartition.exists_testMap_eq_zero_iff_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_testMap_eq_zero_iff_free

#check TopComb.MassPartition.massEquipartPropK_of_forall_exists_zero
/-- info: 'TopComb.MassPartition.massEquipartPropK_of_forall_exists_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massEquipartPropK_of_forall_exists_zero
