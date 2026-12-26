module

import TopComb.SpinorBundles.TangentBundles

/-! # Axiom audit of the library: spinor bundles

Prints the statements of `lib/TopComb/SpinorBundles/` on graded irreducible Clifford modules, their
sign cocycles and the real Clifford bundles of real vector bundles, and checks that each depends on
no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/SpinorBundles.lean`. -/

#check TopComb.ZMod2.sgn_zero
/-- info: 'TopComb.ZMod2.sgn_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZMod2.sgn_zero

#check TopComb.ZMod2.sgn_one
/-- info: 'TopComb.ZMod2.sgn_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZMod2.sgn_one

#check TopComb.ZMod2.eq_zero_or_eq_one
/-- info: 'TopComb.ZMod2.eq_zero_or_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZMod2.eq_zero_or_eq_one

#check TopComb.ZMod2.sgn_add
/-- info: 'TopComb.ZMod2.sgn_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZMod2.sgn_add

#check TopComb.ZMod2.sgn_mul_self
/-- info: 'TopComb.ZMod2.sgn_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZMod2.sgn_mul_self

#check TopComb.ZMod2.abs_sgn
/-- info: 'TopComb.ZMod2.abs_sgn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZMod2.abs_sgn

#check TopComb.CliffordRep.gam_mul_add
/-- info: 'TopComb.CliffordRep.gam_mul_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.gam_mul_add

#check TopComb.CliffordRep.gam_mul_of_inner_eq_zero
/-- info: 'TopComb.CliffordRep.gam_mul_of_inner_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.gam_mul_of_inner_eq_zero

#check TopComb.CliffordRep.smul_one_eq_one
/-- info: 'TopComb.CliffordRep.smul_one_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.smul_one_eq_one

#check TopComb.CliffordRep.isLift_id
/-- info: 'TopComb.CliffordRep.isLift_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.isLift_id

#check TopComb.CliffordRep.IsLift.mul
/-- info: 'TopComb.CliffordRep.IsLift.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.IsLift.mul

#check TopComb.CliffordRep.isLift_reflection
/-- info: 'TopComb.CliffordRep.isLift_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.isLift_reflection

#check TopComb.CliffordRep.exists_lift
/-- info: 'TopComb.CliffordRep.exists_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.exists_lift

#check TopComb.CliffordRep.IsDeg.mul
/-- info: 'TopComb.CliffordRep.IsDeg.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.IsDeg.mul

#check TopComb.CliffordRep.IsDeg.star
/-- info: 'TopComb.CliffordRep.IsDeg.star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.IsDeg.star

#check TopComb.CliffordRep.exists_deg
/-- info: 'TopComb.CliffordRep.exists_deg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.exists_deg

#check TopComb.CliffordRep.norm_gam
/-- info: 'TopComb.CliffordRep.norm_gam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.norm_gam

#check TopComb.CliffordRep.gamL_apply
/-- info: 'TopComb.CliffordRep.gamL_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.gamL_apply

#check TopComb.CliffordRep.continuous_gam
/-- info: 'TopComb.CliffordRep.continuous_gam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.continuous_gam

#check TopComb.CliffordRep.gr_mem_unitary
/-- info: 'TopComb.CliffordRep.gr_mem_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.gr_mem_unitary

#check TopComb.CliffordRep.IsDeg.le_norm_sub
/-- info: 'TopComb.CliffordRep.IsDeg.le_norm_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.IsDeg.le_norm_sub

#check TopComb.CliffordRep.exists_near_one
/-- info: 'TopComb.CliffordRep.exists_near_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.exists_near_one

#check TopComb.AlexanderSpanier.eventually_of_smallSets
/-- info: 'TopComb.AlexanderSpanier.eventually_of_smallSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.eventually_of_smallSets

#check TopComb.AlexanderSpanier.smallSets_of_eventually
/-- info: 'TopComb.AlexanderSpanier.smallSets_of_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.smallSets_of_eventually

#check TopComb.AlexanderSpanier.isCocycle_of_local
/-- info: 'TopComb.AlexanderSpanier.isCocycle_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.isCocycle_of_local

#check TopComb.AlexanderSpanier.isCoboundary_of_injective
/-- info: 'TopComb.AlexanderSpanier.isCoboundary_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.isCoboundary_of_injective

#check TopComb.AlexanderSpanier.coboundary_two
/-- info: 'TopComb.AlexanderSpanier.coboundary_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.coboundary_two

#check TopComb.AlexanderSpanier.coboundary_three
/-- info: 'TopComb.AlexanderSpanier.coboundary_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderSpanier.coboundary_three

#check TopComb.CliffordRep.norm_sgn_smul
/-- info: 'TopComb.CliffordRep.norm_sgn_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.norm_sgn_smul

#check TopComb.CliffordRep.sgn_smul_sgn_smul
/-- info: 'TopComb.CliffordRep.sgn_smul_sgn_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.sgn_smul_sgn_smul

#check TopComb.CliffordRep.norm_sub_sgn_smul
/-- info: 'TopComb.CliffordRep.norm_sub_sgn_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.norm_sub_sgn_smul

#check TopComb.CliffordRep.norm_mul_sub_mul_le
/-- info: 'TopComb.CliffordRep.norm_mul_sub_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.norm_mul_sub_mul_le

#check TopComb.CliffordRep.signOf_eq
/-- info: 'TopComb.CliffordRep.signOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.signOf_eq

#check TopComb.CliffordRep.norm_unitary
/-- info: 'TopComb.CliffordRep.norm_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.norm_unitary

#check TopComb.CliffordRep.sgn_smul_mem_unitary
/-- info: 'TopComb.CliffordRep.sgn_smul_mem_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.sgn_smul_mem_unitary

#check TopComb.CliffordRep.eps_pos
/-- info: 'TopComb.CliffordRep.eps_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.eps_pos

#check TopComb.CliffordRep.commutator_le
/-- info: 'TopComb.CliffordRep.commutator_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.commutator_le

#check TopComb.CliffordRep.exists_sign
/-- info: 'TopComb.CliffordRep.exists_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.exists_sign

#check TopComb.CliffordRep.smallSets_forall
/-- info: 'TopComb.CliffordRep.smallSets_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.smallSets_forall

#check TopComb.CliffordRep.IsChart.near
/-- info: 'TopComb.CliffordRep.IsChart.near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.IsChart.near

#check TopComb.CliffordRep.near_conn
/-- info: 'TopComb.CliffordRep.near_conn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.near_conn

#check TopComb.CliffordRep.conn_mem_unitary
/-- info: 'TopComb.CliffordRep.conn_mem_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.conn_mem_unitary

#check TopComb.CliffordRep.IsChart.conn
/-- info: 'TopComb.CliffordRep.IsChart.conn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.IsChart.conn

#check TopComb.CliffordRep.IsChart.signCocycle
/-- info: 'TopComb.CliffordRep.IsChart.signCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.IsChart.signCocycle

#check TopComb.CliffordRep.exists_connection
/-- info: 'TopComb.CliffordRep.exists_connection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.exists_connection

#check TopComb.CliffordRep.IsChart.degCocycle
/-- info: 'TopComb.CliffordRep.IsChart.degCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.IsChart.degCocycle

#check TopComb.CliffordRep.exists_degree
/-- info: 'TopComb.CliffordRep.exists_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.exists_degree

#check TopComb.CliffordRep.IsDeg.sgn_smul
/-- info: 'TopComb.CliffordRep.IsDeg.sgn_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.IsDeg.sgn_smul

#check TopComb.CliffordRep.exists_isAdapted
/-- info: 'TopComb.CliffordRep.exists_isAdapted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.exists_isAdapted

#check TopComb.CliffordRep.IsAdapted.norm_transition_sub
/-- info: 'TopComb.CliffordRep.IsAdapted.norm_transition_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.IsAdapted.norm_transition_sub

#check TopComb.CliffordRep.IsAdapted.continuousAt_transition
/-- info: 'TopComb.CliffordRep.IsAdapted.continuousAt_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.IsAdapted.continuousAt_transition

#check TopComb.ProjectionBundle.IsFrame.adjoint_apply
/-- info: 'TopComb.ProjectionBundle.IsFrame.adjoint_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.IsFrame.adjoint_apply

#check TopComb.ProjectionBundle.IsFrame.apply_adjoint
/-- info: 'TopComb.ProjectionBundle.IsFrame.apply_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.IsFrame.apply_adjoint

#check TopComb.ProjectionBundle.IsFrame.norm_apply
/-- info: 'TopComb.ProjectionBundle.IsFrame.norm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.IsFrame.norm_apply

#check TopComb.ProjectionBundle.IsFrame.norm_adjoint
/-- info: 'TopComb.ProjectionBundle.IsFrame.norm_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.IsFrame.norm_adjoint

#check TopComb.ProjectionBundle.IsFrame.adjoint_pr
/-- info: 'TopComb.ProjectionBundle.IsFrame.adjoint_pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.IsFrame.adjoint_pr

#check TopComb.ProjectionBundle.ofVectors_apply
/-- info: 'TopComb.ProjectionBundle.ofVectors_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.ofVectors_apply

#check TopComb.ProjectionBundle.continuousAt_ofVectors
/-- info: 'TopComb.ProjectionBundle.continuousAt_ofVectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.continuousAt_ofVectors

#check TopComb.ProjectionBundle.isFrame_ofVectors
/-- info: 'TopComb.ProjectionBundle.isFrame_ofVectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.isFrame_ofVectors

#check TopComb.ProjectionBundle.HasRank.exists_orthonormal
/-- info: 'TopComb.ProjectionBundle.HasRank.exists_orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.exists_orthonormal

#check TopComb.ProjectionBundle.HasRank.exists_isFrame
/-- info: 'TopComb.ProjectionBundle.HasRank.exists_isFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.exists_isFrame

#check TopComb.ProjectionBundle.isFrame_gramSchmidt
/-- info: 'TopComb.ProjectionBundle.isFrame_gramSchmidt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.isFrame_gramSchmidt

#check TopComb.ProjectionBundle.continuousAt_ofVectors_gramSchmidt
/-- info: 'TopComb.ProjectionBundle.continuousAt_ofVectors_gramSchmidt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.continuousAt_ofVectors_gramSchmidt

#check TopComb.ProjectionBundle.HasRank.exists_continuousOn_isFrame
/-- info: 'TopComb.ProjectionBundle.HasRank.exists_continuousOn_isFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.exists_continuousOn_isFrame

#check TopComb.ProjectionBundle.exists_continuous_isFrame
/-- info: 'TopComb.ProjectionBundle.exists_continuous_isFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.exists_continuous_isFrame

#check TopComb.CliffordRep.frameMul_apply
/-- info: 'TopComb.CliffordRep.frameMul_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.frameMul_apply

#check TopComb.CliffordRep.continuous_frameMul
/-- info: 'TopComb.CliffordRep.continuous_frameMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.continuous_frameMul

#check TopComb.CliffordRep.spans_frameMul
/-- info: 'TopComb.CliffordRep.spans_frameMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.spans_frameMul

#check TopComb.CliffordRep.exists_lift_frame
/-- info: 'TopComb.CliffordRep.exists_lift_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.exists_lift_frame

#check TopComb.SpinorGluing.glue_mul_mul
/-- info: 'TopComb.SpinorGluing.glue_mul_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpinorGluing.glue_mul_mul

#check TopComb.SpinorGluing.glue_transpose_mul
/-- info: 'TopComb.SpinorGluing.glue_transpose_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpinorGluing.glue_transpose_mul

#check TopComb.SpinorGluing.continuous_glue
/-- info: 'TopComb.SpinorGluing.continuous_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpinorGluing.continuous_glue

#check TopComb.exists_fin_partitionOfUnity
/-- info: 'TopComb.exists_fin_partitionOfUnity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fin_partitionOfUnity

#check TopComb.exists_cliffordBundle_of_module
/-- info: 'TopComb.exists_cliffordBundle_of_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cliffordBundle_of_module

#check TopComb.CliffordRep.exists_eq_one_kronecker
/-- info: 'TopComb.CliffordRep.exists_eq_one_kronecker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliffordRep.exists_eq_one_kronecker

#check TopComb.SignedPerm.xor_assoc
/-- info: 'TopComb.SignedPerm.xor_assoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.xor_assoc

#check TopComb.SignedPerm.xor_comm
/-- info: 'TopComb.SignedPerm.xor_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.xor_comm

#check TopComb.SignedPerm.xor_self
/-- info: 'TopComb.SignedPerm.xor_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.xor_self

#check TopComb.SignedPerm.xor_zero
/-- info: 'TopComb.SignedPerm.xor_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.xor_zero

#check TopComb.SignedPerm.dot_comm
/-- info: 'TopComb.SignedPerm.dot_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.dot_comm

#check TopComb.SignedPerm.dot_xor
/-- info: 'TopComb.SignedPerm.dot_xor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.dot_xor

#check TopComb.SignedPerm.xor_dot
/-- info: 'TopComb.SignedPerm.xor_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.xor_dot

#check TopComb.SignedPerm.dot_zero
/-- info: 'TopComb.SignedPerm.dot_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.dot_zero

#check TopComb.SignedPerm.mat_mul
/-- info: 'TopComb.SignedPerm.mat_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.mat_mul

#check TopComb.SignedPerm.mat_zero
/-- info: 'TopComb.SignedPerm.mat_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.mat_zero

#check TopComb.SignedPerm.add_self
/-- info: 'TopComb.SignedPerm.add_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.add_self

#check TopComb.SignedPerm.add_comm
/-- info: 'TopComb.SignedPerm.add_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.add_comm

#check TopComb.SignedPerm.star_mat
/-- info: 'TopComb.SignedPerm.star_mat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.star_mat

#check TopComb.SignedPerm.mat_mul_self
/-- info: 'TopComb.SignedPerm.mat_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.mat_mul_self

#check TopComb.SignedPerm.mat_anticomm
/-- info: 'TopComb.SignedPerm.mat_anticomm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.mat_anticomm

#check TopComb.SignedPerm.dot_gen
/-- info: 'TopComb.SignedPerm.dot_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.dot_gen

#check TopComb.SignedPerm.dot_gen_add
/-- info: 'TopComb.SignedPerm.dot_gen_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.dot_gen_add

#check TopComb.SignedPerm.comm_foldr
/-- info: 'TopComb.SignedPerm.comm_foldr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.comm_foldr

#check TopComb.SignedPerm.foldr_diagList
/-- info: 'TopComb.SignedPerm.foldr_diagList' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.foldr_diagList

#check TopComb.SignedPerm.foldr_permList
/-- info: 'TopComb.SignedPerm.foldr_permList' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.foldr_permList

#check TopComb.SignedPerm.exists_dot_ne
/-- info: 'TopComb.SignedPerm.exists_dot_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.exists_dot_ne

#check TopComb.SignedPerm.and_pow
/-- info: 'TopComb.SignedPerm.and_pow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.and_pow

#check TopComb.SignedPerm.eq_xor_and
/-- info: 'TopComb.SignedPerm.eq_xor_and' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.eq_xor_and

#check TopComb.SignedPerm.exists_eq_smul_one
/-- info: 'TopComb.SignedPerm.exists_eq_smul_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedPerm.exists_eq_smul_one

#check TopComb.exists_real_cliffordRep
/-- info: 'TopComb.exists_real_cliffordRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_real_cliffordRep

#check TopComb.exists_spinorBundle
/-- info: 'TopComb.exists_spinorBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_spinorBundle

#check TopComb.injective_absPull_incl
/-- info: 'TopComb.injective_absPull_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_absPull_incl

#check TopComb.injective_map_incl
/-- info: 'TopComb.injective_map_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_map_incl

#check TopComb.exists_spinorBundle_of_subsingleton
/-- info: 'TopComb.exists_spinorBundle_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_spinorBundle_of_subsingleton

#check TopComb.exists_tangentFrame
/-- info: 'TopComb.exists_tangentFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tangentFrame

#check TopComb.exists_realTangentModel
/-- info: 'TopComb.exists_realTangentModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_realTangentModel

#check TopComb.RealTangentModel.fiberMap_apply
/-- info: 'TopComb.RealTangentModel.fiberMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealTangentModel.fiberMap_apply

#check TopComb.RealTangentModel.fiberMap_injective
/-- info: 'TopComb.RealTangentModel.fiberMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealTangentModel.fiberMap_injective

#check TopComb.RealTangentModel.range_fiberMap
/-- info: 'TopComb.RealTangentModel.range_fiberMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealTangentModel.range_fiberMap

#check TopComb.RealTangentModel.coe_fiberEquiv
/-- info: 'TopComb.RealTangentModel.coe_fiberEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealTangentModel.coe_fiberEquiv

#check TopComb.RealTangentModel.hasRank
/-- info: 'TopComb.RealTangentModel.hasRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealTangentModel.hasRank

#check TopComb.RealTangentModel.map_toTangent
/-- info: 'TopComb.RealTangentModel.map_toTangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealTangentModel.map_toTangent

#check TopComb.RealTangentModel.continuous_toTangent
/-- info: 'TopComb.RealTangentModel.continuous_toTangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealTangentModel.continuous_toTangent

#check TopComb.RealTangentModel.powerSum_complexify
/-- info: 'TopComb.RealTangentModel.powerSum_complexify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealTangentModel.powerSum_complexify

#check TopComb.RealTangentModel.exists_fiberMap
/-- info: 'TopComb.RealTangentModel.exists_fiberMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealTangentModel.exists_fiberMap

#check TopComb.RealTangentModel.exists_spinorBundle
/-- info: 'TopComb.RealTangentModel.exists_spinorBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealTangentModel.exists_spinorBundle
