module

import TopComb.MassPartition.MomentCurve.ReferenceK
import TopComb.MassPartition.OddEquiparting
import TopComb.Index.Hyperoctahedral.TargetSigns

/-! # Axiom audit of the library: the reference map and the odd-count equipartition theorem

Prints the principal statements of `TopComb/MassPartition/MomentCurve/ReferenceK*.lean`,
`TopComb/MassPartition/OddEquiparting.lean` and `TopComb/Index/Hyperoctahedral/TargetSigns.lean`
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`
(in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/ReferenceK.lean`. The file imports only the modules of
the results it checks, not the root `TopComb`. -/

#check TopComb.MassPartition.binSph
/-- info: 'TopComb.MassPartition.binSph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.binSph

#check TopComb.MassPartition.mem_thetaK_iff
/-- info: 'TopComb.MassPartition.mem_thetaK_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.mem_thetaK_iff

#check TopComb.MassPartition.isWkMapOn_refMapK
/-- info: 'TopComb.MassPartition.isWkMapOn_refMapK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isWkMapOn_refMapK

#check TopComb.MassPartition.isStrictShieldedK_refMapK
/-- info: 'TopComb.MassPartition.isStrictShieldedK_refMapK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isStrictShieldedK_refMapK

#check TopComb.MassPartition.refMapK_eq_zero_iff
/-- info: 'TopComb.MassPartition.refMapK_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.refMapK_eq_zero_iff

#check TopComb.MassPartition.grayZeros_of_refMapK_eq_zero
/-- info: 'TopComb.MassPartition.grayZeros_of_refMapK_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.grayZeros_of_refMapK_eq_zero

#check TopComb.MassPartition.refMapK_ne_zero_of_wall
/-- info: 'TopComb.MassPartition.refMapK_ne_zero_of_wall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.refMapK_ne_zero_of_wall

#check TopComb.MassPartition.eq_of_mem_thetaK_of_wkAct_mem
/-- info: 'TopComb.MassPartition.eq_of_mem_thetaK_of_wkAct_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.eq_of_mem_thetaK_of_wkAct_mem

#check TopComb.MassPartition.exists_wkAct_mem_thetaK
/-- info: 'TopComb.MassPartition.exists_wkAct_mem_thetaK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_wkAct_mem_thetaK

#check TopComb.MassPartition.finite_zeros_thetaK
/-- info: 'TopComb.MassPartition.finite_zeros_thetaK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.finite_zeros_thetaK

#check TopComb.MassPartition.ncard_zeros_thetaK
/-- info: 'TopComb.MassPartition.ncard_zeros_thetaK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.ncard_zeros_thetaK

#check TopComb.MassPartition.refMapK_locInj
/-- info: 'TopComb.MassPartition.refMapK_locInj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.refMapK_locInj

#check TopComb.MassPartition.normPoly_ne
/-- info: 'TopComb.MassPartition.normPoly_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.normPoly_ne

#check TopComb.MassPartition.exists_refGenericK
/-- info: 'TopComb.MassPartition.exists_refGenericK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_refGenericK

#check TopComb.MassPartition.isReferenceK_refMapK
/-- info: 'TopComb.MassPartition.isReferenceK_refMapK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isReferenceK_refMapK

#check TopComb.MassPartition.exists_isReferenceK
/-- info: 'TopComb.MassPartition.exists_isReferenceK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_isReferenceK

#check TopComb.MassPartition.isShieldedK_testMap
/-- info: 'TopComb.MassPartition.isShieldedK_testMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isShieldedK_testMap

#check TopComb.MassPartition.massEquipartPropK_of_odd
/-- info: 'TopComb.MassPartition.massEquipartPropK_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massEquipartPropK_of_odd

#check TopComb.MassPartition.massDelta_eq_ramosBound_of_odd
/-- info: 'TopComb.MassPartition.massDelta_eq_ramosBound_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massDelta_eq_ramosBound_of_odd

#check TopComb.MassPartition.massDelta_two_three
/-- info: 'TopComb.MassPartition.massDelta_two_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massDelta_two_three

#check TopComb.MassPartition.massDelta_four_three
/-- info: 'TopComb.MassPartition.massDelta_four_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massDelta_four_three

#check TopComb.MassPartition.four_le_massDelta_one_four
/-- info: 'TopComb.MassPartition.four_le_massDelta_one_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.four_le_massDelta_one_four

#check TopComb.MassPartition.massDelta_one_four_le
/-- info: 'TopComb.MassPartition.massDelta_one_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massDelta_one_four_le

#check TopComb.MassPartition.eight_le_massDelta_two_four
/-- info: 'TopComb.MassPartition.eight_le_massDelta_two_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.eight_le_massDelta_two_four

#check TopComb.MassPartition.massDelta_two_four_le
/-- info: 'TopComb.MassPartition.massDelta_two_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massDelta_two_four_le

#check TopComb.Hyperoctahedral.det_jtActSub_flip
/-- info: 'TopComb.Hyperoctahedral.det_jtActSub_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.det_jtActSub_flip

#check TopComb.Hyperoctahedral.det_jtActSub_perm
/-- info: 'TopComb.Hyperoctahedral.det_jtActSub_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.det_jtActSub_perm

#check TopComb.Hyperoctahedral.det_jtActSub_swap
/-- info: 'TopComb.Hyperoctahedral.det_jtActSub_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.det_jtActSub_swap

#check TopComb.Hyperoctahedral.det_jtActSub_swap_two
/-- info: 'TopComb.Hyperoctahedral.det_jtActSub_swap_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.det_jtActSub_swap_two
