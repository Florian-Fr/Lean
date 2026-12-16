module

import TopComb.TransformationGroups.LinearSlice

/-!
# Axiom audit for slices of orthogonal actions

Slices at the points of `ℝⁿ` for orthogonal actions of compact Lie groups: Lemma II.5.1 and
Corollaries II.5.2 and II.5.3 of G. E. Bredon, *Introduction to Compact Transformation Groups*.
-/

#check TopComb.orthogonalOp_one
/--
info: 'TopComb.orthogonalOp_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalOp_one

#check TopComb.orthogonalOp_mul
/--
info: 'TopComb.orthogonalOp_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalOp_mul

#check TopComb.orthogonalOp_mul_apply
/--
info: 'TopComb.orthogonalOp_mul_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalOp_mul_apply

#check TopComb.orthogonalMulAction_smul
/--
info: 'TopComb.orthogonalMulAction_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalMulAction_smul

#check TopComb.orthogonalOp_mem_unitary
/--
info: 'TopComb.orthogonalOp_mem_unitary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalOp_mem_unitary

#check TopComb.dist_orthogonalMulAction_smul
/--
info: 'TopComb.dist_orthogonalMulAction_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dist_orthogonalMulAction_smul

#check TopComb.continuous_orthogonalOp
/--
info: 'TopComb.continuous_orthogonalOp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orthogonalOp

#check TopComb.continuousSMul_orthogonalMulAction
/--
info: 'TopComb.continuousSMul_orthogonalMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_orthogonalMulAction

#check TopComb.contMDiff_orthogonalOp
/--
info: 'TopComb.contMDiff_orthogonalOp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_orthogonalOp

#check TopComb.mem_orthogonalNormal_self
/--
info: 'TopComb.mem_orthogonalNormal_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_orthogonalNormal_self

#check TopComb.smul_mem_orthogonalNormal
/--
info: 'TopComb.smul_mem_orthogonalNormal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mem_orthogonalNormal

#check TopComb.smul_orthogonalNormalBall_subset
/--
info: 'TopComb.smul_orthogonalNormalBall_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_orthogonalNormalBall_subset

#check TopComb.exists_localCrossSection_isOpenEmbedding
/--
info: 'TopComb.exists_localCrossSection_isOpenEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_localCrossSection_isOpenEmbedding

#check TopComb.exists_isSlice_orthogonalNormalBall
/--
info: 'TopComb.exists_isSlice_orthogonalNormalBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isSlice_orthogonalNormalBall

#check TopComb.exists_isOpenEmbedding_twistedSMul_orthogonalNormalBall
/--
info: 'TopComb.exists_isOpenEmbedding_twistedSMul_orthogonalNormalBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOpenEmbedding_twistedSMul_orthogonalNormalBall

#check TopComb.exists_retraction_orthogonalNormalBall
/--
info: 'TopComb.exists_retraction_orthogonalNormalBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_retraction_orthogonalNormalBall
