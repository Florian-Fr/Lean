module

import TopComb.Cech.EuclideanSpheres

/-!
# Axiom audit for the Čech cohomology of disks and spheres in every dimension

`Cech/EuclideanDisks.lean`: `Ȟⁱ(Dⁿ, Sⁿ⁻¹; M)` for the closed unit disk of a finite-dimensional
real inner product space, through the suspension isomorphisms of the halves of the disk.
`Cech/EuclideanSpheres.lean`: the one-point compactification `V⁺` of such a space, the blow-up
of a ball, the restrictions `Ȟⁱ(V⁺, V⁺ - int B; M) → Ȟⁱ(V⁺, {∞}; M)` and between nested balls,
excision of a ball, `Ȟⁱ(V⁺, {∞}; M)`, finite coverings carrying a finitely generated Čech group,
and naturality for homeomorphisms. Every guarded axiom list is contained in
`[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Cech.UnitDisk

/--
info: 'TopComb.Cech.UnitDisk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.UnitDisk

#check @TopComb.Cech.unitDiskBoundary

/--
info: 'TopComb.Cech.unitDiskBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unitDiskBoundary

#check @TopComb.Cech.norm_le_one_of_unitDisk

/--
info: 'TopComb.Cech.norm_le_one_of_unitDisk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.norm_le_one_of_unitDisk

#check @TopComb.Cech.isClosed_unitDiskBoundary

/--
info: 'TopComb.Cech.isClosed_unitDiskBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_unitDiskBoundary

#check @TopComb.Cech.unitDiskHalf

/--
info: 'TopComb.Cech.unitDiskHalf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unitDiskHalf

#check @TopComb.Cech.isClosed_unitDiskHalf

/--
info: 'TopComb.Cech.isClosed_unitDiskHalf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_unitDiskHalf

#check @TopComb.Cech.unitDiskHalf_union

/--
info: 'TopComb.Cech.unitDiskHalf_union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unitDiskHalf_union

#check @TopComb.Cech.unitDiskPushCoeff

/--
info: 'TopComb.Cech.unitDiskPushCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unitDiskPushCoeff

#check @TopComb.Cech.continuous_unitDiskPushCoeff

/--
info: 'TopComb.Cech.continuous_unitDiskPushCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_unitDiskPushCoeff

#check @TopComb.Cech.norm_add_smul_sq

/--
info: 'TopComb.Cech.norm_add_smul_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.norm_add_smul_sq

#check @TopComb.Cech.inner_add_smul

/--
info: 'TopComb.Cech.inner_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.inner_add_smul

#check @TopComb.Cech.unitDiskPush_estimates

/--
info: 'TopComb.Cech.unitDiskPush_estimates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unitDiskPush_estimates

#check @TopComb.Cech.norm_eq_one_of_sq

/--
info: 'TopComb.Cech.norm_eq_one_of_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.norm_eq_one_of_sq

#check @TopComb.Cech.norm_le_one_of_sq

/--
info: 'TopComb.Cech.norm_le_one_of_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.norm_le_one_of_sq

#check @TopComb.Cech.norm_add_unitDiskPushCoeff_le

/--
info: 'TopComb.Cech.norm_add_unitDiskPushCoeff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.norm_add_unitDiskPushCoeff_le

#check @TopComb.Cech.inner_add_unitDiskPushCoeff_nonneg

/--
info: 'TopComb.Cech.inner_add_unitDiskPushCoeff_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.inner_add_unitDiskPushCoeff_nonneg

#check @TopComb.Cech.unitDiskPush

/--
info: 'TopComb.Cech.unitDiskPush' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unitDiskPush

#check @TopComb.Cech.unitDiskPush_zero

/--
info: 'TopComb.Cech.unitDiskPush_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unitDiskPush_zero

#check @TopComb.Cech.unitDiskPush_one_mem

/--
info: 'TopComb.Cech.unitDiskPush_one_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unitDiskPush_one_mem

#check @TopComb.Cech.unitDiskPush_eq_self

/--
info: 'TopComb.Cech.unitDiskPush_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unitDiskPush_eq_self

#check @TopComb.Cech.unitDiskHomotopy

/--
info: 'TopComb.Cech.unitDiskHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unitDiskHomotopy

#check @TopComb.Cech.subsingleton_cohomology_unitDiskHalf

/--
info: 'TopComb.Cech.subsingleton_cohomology_unitDiskHalf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_unitDiskHalf

#check @TopComb.Cech.inner_eq_zero_of_mem_unitDiskHalf_inter

/--
info: 'TopComb.Cech.inner_eq_zero_of_mem_unitDiskHalf_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.inner_eq_zero_of_mem_unitDiskHalf_inter

#check @TopComb.Cech.unitDiskMiddleHomeomorph

/--
info: 'TopComb.Cech.unitDiskMiddleHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unitDiskMiddleHomeomorph

#check @TopComb.Cech.unitDiskMiddleHomeomorph_preimage

/--
info: 'TopComb.Cech.unitDiskMiddleHomeomorph_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unitDiskMiddleHomeomorph_preimage

#check @TopComb.Cech.unitDiskConnecting

/--
info: 'TopComb.Cech.unitDiskConnecting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unitDiskConnecting

#check @TopComb.Cech.bijective_unitDiskConnecting

/--
info: 'TopComb.Cech.bijective_unitDiskConnecting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_unitDiskConnecting

#check @TopComb.Cech.subsingleton_cohomology_unitDisk_zero

/--
info: 'TopComb.Cech.subsingleton_cohomology_unitDisk_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_unitDisk_zero

#check @TopComb.Cech.unitDiskSuspension

/--
info: 'TopComb.Cech.unitDiskSuspension' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unitDiskSuspension

#check @TopComb.Cech.unitDiskSuspension_apply

/--
info: 'TopComb.Cech.unitDiskSuspension_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unitDiskSuspension_apply

#check @TopComb.Cech.unitVector

/--
info: 'TopComb.Cech.unitVector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unitVector

#check @TopComb.Cech.norm_unitVector

/--
info: 'TopComb.Cech.norm_unitVector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.norm_unitVector

#check @TopComb.Cech.finrank_orthogonal_unitVector

/--
info: 'TopComb.Cech.finrank_orthogonal_unitVector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_orthogonal_unitVector

#check @TopComb.Cech.unitDiskHomeomorphPoint

/--
info: 'TopComb.Cech.unitDiskHomeomorphPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unitDiskHomeomorphPoint

#check @TopComb.Cech.unitDiskHomeomorphPoint_preimage

/--
info: 'TopComb.Cech.unitDiskHomeomorphPoint_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unitDiskHomeomorphPoint_preimage

#check @TopComb.Cech.subsingleton_cohomology_unitDisk

/--
info: 'TopComb.Cech.subsingleton_cohomology_unitDisk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_unitDisk

#check @TopComb.Cech.unitDiskTopEquiv

/--
info: 'TopComb.Cech.unitDiskTopEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unitDiskTopEquiv

#check @TopComb.Cech.onePointBallCompl

/--
info: 'TopComb.Cech.onePointBallCompl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointBallCompl

#check @TopComb.Cech.infty_mem_onePointBallCompl

/--
info: 'TopComb.Cech.infty_mem_onePointBallCompl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.infty_mem_onePointBallCompl

#check @TopComb.Cech.singleton_infty_subset_onePointBallCompl

/--
info: 'TopComb.Cech.singleton_infty_subset_onePointBallCompl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.singleton_infty_subset_onePointBallCompl

#check @TopComb.Cech.coe_mem_onePointBallCompl

/--
info: 'TopComb.Cech.coe_mem_onePointBallCompl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_mem_onePointBallCompl

#check @TopComb.Cech.isClosed_onePointBallCompl

/--
info: 'TopComb.Cech.isClosed_onePointBallCompl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_onePointBallCompl

#check @TopComb.Cech.onePointBallCompl_mono

/--
info: 'TopComb.Cech.onePointBallCompl_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointBallCompl_mono

#check @TopComb.Cech.blowUpFun

/--
info: 'TopComb.Cech.blowUpFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.blowUpFun

#check @TopComb.Cech.onePointBlowUp

/--
info: 'TopComb.Cech.onePointBlowUp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointBlowUp

#check @TopComb.Cech.onePointBlowUp_infty

/--
info: 'TopComb.Cech.onePointBlowUp_infty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointBlowUp_infty

#check @TopComb.Cech.onePointBlowUp_coe

/--
info: 'TopComb.Cech.onePointBlowUp_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointBlowUp_coe

#check @TopComb.Cech.onePointBlowUp_zero

/--
info: 'TopComb.Cech.onePointBlowUp_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointBlowUp_zero

#check @TopComb.Cech.norm_blowUp

/--
info: 'TopComb.Cech.norm_blowUp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.norm_blowUp

#check @TopComb.Cech.le_norm_blowUp

/--
info: 'TopComb.Cech.le_norm_blowUp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.le_norm_blowUp

#check @TopComb.Cech.onePointFar

/--
info: 'TopComb.Cech.onePointFar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointFar

#check @TopComb.Cech.onePointFar_mem_nhds

/--
info: 'TopComb.Cech.onePointFar_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointFar_mem_nhds

#check @TopComb.Cech.onePointFar_subset

/--
info: 'TopComb.Cech.onePointFar_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointFar_subset

#check @TopComb.Cech.coe_mem_onePointFar

/--
info: 'TopComb.Cech.coe_mem_onePointFar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_mem_onePointFar

#check @TopComb.Cech.blowUpFun_mem_onePointFar

/--
info: 'TopComb.Cech.blowUpFun_mem_onePointFar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.blowUpFun_mem_onePointFar

#check @TopComb.Cech.onePointBlowUp_mem_onePointFar

/--
info: 'TopComb.Cech.onePointBlowUp_mem_onePointFar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointBlowUp_mem_onePointFar

#check @TopComb.Cech.eventually_blowUpFun_mem_onePointFar

/--
info: 'TopComb.Cech.eventually_blowUpFun_mem_onePointFar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eventually_blowUpFun_mem_onePointFar

#check @TopComb.Cech.continuous_blowUp

/--
info: 'TopComb.Cech.continuous_blowUp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_blowUp

#check @TopComb.Cech.onePointBlowUpMap

/--
info: 'TopComb.Cech.onePointBlowUpMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointBlowUpMap

#check @TopComb.Cech.onePointBlowUpMap_apply

/--
info: 'TopComb.Cech.onePointBlowUpMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointBlowUpMap_apply

#check @TopComb.Cech.onePointBlowUp_one_eq_infty

/--
info: 'TopComb.Cech.onePointBlowUp_one_eq_infty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointBlowUp_one_eq_infty

#check @TopComb.Cech.onePointBlowUp_mem_onePointBallCompl

/--
info: 'TopComb.Cech.onePointBlowUp_mem_onePointBallCompl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointBlowUp_mem_onePointBallCompl

#check @TopComb.Cech.onePointBlowUpHomotopy

/--
info: 'TopComb.Cech.onePointBlowUpHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointBlowUpHomotopy

#check @TopComb.Cech.onePointBallIso

/--
info: 'TopComb.Cech.onePointBallIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointBallIso

#check @TopComb.Cech.onePointBallIso_hom

/--
info: 'TopComb.Cech.onePointBallIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointBallIso_hom

#check @TopComb.Cech.bijective_restrictMap_onePointBallCompl

/--
info: 'TopComb.Cech.bijective_restrictMap_onePointBallCompl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_restrictMap_onePointBallCompl

#check @TopComb.Cech.bijective_restrictMap_onePointBallCompl_of_subset

/--
info: 'TopComb.Cech.bijective_restrictMap_onePointBallCompl_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_restrictMap_onePointBallCompl_of_subset

#check @TopComb.Cech.onePointClosedBall

/--
info: 'TopComb.Cech.onePointClosedBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointClosedBall

#check @TopComb.Cech.isClosed_onePointClosedBall

/--
info: 'TopComb.Cech.isClosed_onePointClosedBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_onePointClosedBall

#check @TopComb.Cech.onePointClosedBall_union_onePointBallCompl

/--
info: 'TopComb.Cech.onePointClosedBall_union_onePointBallCompl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointClosedBall_union_onePointBallCompl

#check @TopComb.Cech.mem_closedBall_affine

/--
info: 'TopComb.Cech.mem_closedBall_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_closedBall_affine

#check @TopComb.Cech.mem_closedBall_affine_symm

/--
info: 'TopComb.Cech.mem_closedBall_affine_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_closedBall_affine_symm

#check @TopComb.Cech.unitDiskAffineHomeomorph

/--
info: 'TopComb.Cech.unitDiskAffineHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unitDiskAffineHomeomorph

#check @TopComb.Cech.unitDiskBallHomeomorph

/--
info: 'TopComb.Cech.unitDiskBallHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unitDiskBallHomeomorph

#check @TopComb.Cech.unitDiskBallHomeomorph_apply

/--
info: 'TopComb.Cech.unitDiskBallHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unitDiskBallHomeomorph_apply

#check @TopComb.Cech.unitDiskBallHomeomorph_preimage

/--
info: 'TopComb.Cech.unitDiskBallHomeomorph_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unitDiskBallHomeomorph_preimage

#check @TopComb.Cech.onePointBallEquiv

/--
info: 'TopComb.Cech.onePointBallEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointBallEquiv

#check @TopComb.Cech.onePointBallEquiv_apply

/--
info: 'TopComb.Cech.onePointBallEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointBallEquiv_apply

#check @TopComb.Cech.onePointBallTopEquiv

/--
info: 'TopComb.Cech.onePointBallTopEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointBallTopEquiv

#check @TopComb.Cech.subsingleton_cohomology_onePointBallCompl

/--
info: 'TopComb.Cech.subsingleton_cohomology_onePointBallCompl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_onePointBallCompl

#check @TopComb.Cech.onePointSphereEquiv

/--
info: 'TopComb.Cech.onePointSphereEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointSphereEquiv

#check @TopComb.Cech.onePointSphereEquiv_restrictMap

/--
info: 'TopComb.Cech.onePointSphereEquiv_restrictMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointSphereEquiv_restrictMap

#check @TopComb.Cech.subsingleton_cohomology_onePoint

/--
info: 'TopComb.Cech.subsingleton_cohomology_onePoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_onePoint

#check @TopComb.Cech.exists_covering_forall_mem_range

/--
info: 'TopComb.Cech.exists_covering_forall_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_covering_forall_mem_range

#check @TopComb.Cech.exists_finite_surjective_toCohomology

/--
info: 'TopComb.Cech.exists_finite_surjective_toCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_finite_surjective_toCohomology

#check @TopComb.Cech.exists_finite_surjective_toCohomology_onePoint

/--
info: 'TopComb.Cech.exists_finite_surjective_toCohomology_onePoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_finite_surjective_toCohomology_onePoint

#check @TopComb.Cech.exists_finite_surjective_toCohomology_onePoint_int

/--
info: 'TopComb.Cech.exists_finite_surjective_toCohomology_onePoint_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_finite_surjective_toCohomology_onePoint_int

#check @TopComb.Cech.exists_finite_surjective_toCohomology_onePoint_mod

/--
info: 'TopComb.Cech.exists_finite_surjective_toCohomology_onePoint_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_finite_surjective_toCohomology_onePoint_mod

#check @TopComb.Cech.exists_finite_surjective_toCohomology_onePoint_field

/--
info: 'TopComb.Cech.exists_finite_surjective_toCohomology_onePoint_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_finite_surjective_toCohomology_onePoint_field

#check @TopComb.Cech.restrictMap_onePointBallCompl_naturality

/--
info: 'TopComb.Cech.restrictMap_onePointBallCompl_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrictMap_onePointBallCompl_naturality

#check @TopComb.Cech.onePointBallCompl_subset_preimage_onePointCongr

/--
info: 'TopComb.Cech.onePointBallCompl_subset_preimage_onePointCongr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.onePointBallCompl_subset_preimage_onePointCongr

#check @TopComb.Cech.restrictMap_onePointBallCompl_naturality_homeomorph

/--
info: 'TopComb.Cech.restrictMap_onePointBallCompl_naturality_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrictMap_onePointBallCompl_naturality_homeomorph

#check @TopComb.Cech.euclideanDiskTopEquiv

/--
info: 'TopComb.Cech.euclideanDiskTopEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.euclideanDiskTopEquiv

#check @TopComb.Cech.subsingleton_cohomology_euclideanDisk

/--
info: 'TopComb.Cech.subsingleton_cohomology_euclideanDisk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_euclideanDisk

#check @TopComb.Cech.euclideanSphereEquiv

/--
info: 'TopComb.Cech.euclideanSphereEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.euclideanSphereEquiv

#check @TopComb.Cech.subsingleton_cohomology_euclideanSphere

/--
info: 'TopComb.Cech.subsingleton_cohomology_euclideanSphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_euclideanSphere

#check @TopComb.Cech.euclideanBallTopEquiv

/--
info: 'TopComb.Cech.euclideanBallTopEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.euclideanBallTopEquiv
