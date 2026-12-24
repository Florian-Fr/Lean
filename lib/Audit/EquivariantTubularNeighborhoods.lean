module

import TopComb.TransformationGroups.EquivariantTubularNeighborhood.NormalBundle
import TopComb.TransformationGroups.EquivariantTubularNeighborhood.TubularNeighborhood

/-! Axiom audit of equivariant normal bundles and tubular neighbourhoods, tom Dieck I.(5.18) 5. -/

#check @TopComb.contMDiffSMul_of_continuousSMul
/--
info: 'TopComb.contMDiffSMul_of_continuousSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffSMul_of_continuousSMul

#check @TopComb.inner_smul_smul_of_norm_smul
/--
info: 'TopComb.inner_smul_smul_of_norm_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_smul_smul_of_norm_smul

#check @TopComb.smul_mem_normalSubspace
/--
info: 'TopComb.smul_mem_normalSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mem_normalSubspace

#check @TopComb.normalBundleMulAction
/--
info: 'TopComb.normalBundleMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalBundleMulAction

#check @TopComb.mfderiv_injective_of_isSmoothEmbedding
/--
info: 'TopComb.mfderiv_injective_of_isSmoothEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_injective_of_isSmoothEmbedding

#check @TopComb.embeddingNormalFiberBundle
/--
info: 'TopComb.embeddingNormalFiberBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.embeddingNormalFiberBundle

#check @TopComb.isSmoothEmbedding_normalBundle
/--
info: 'TopComb.isSmoothEmbedding_normalBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothEmbedding_normalBundle

#check @TopComb.mdifferentiable_smul_of_contMDiffSMul
/--
info: 'TopComb.mdifferentiable_smul_of_contMDiffSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mdifferentiable_smul_of_contMDiffSMul

#check @TopComb.embeddingNormalMulAction
/--
info: 'TopComb.embeddingNormalMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.embeddingNormalMulAction

#check @TopComb.contMDiffSMul_normalBundle
/--
info: 'TopComb.contMDiffSMul_normalBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffSMul_normalBundle

#check @TopComb.embeddingNormalBundle
/--
info: 'TopComb.embeddingNormalBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.embeddingNormalBundle

#check @TopComb.exists_homeomorph_embeddingNormalBundle
/--
info: 'TopComb.exists_homeomorph_embeddingNormalBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_embeddingNormalBundle

#check @TopComb.exists_diffeomorph_invariant_normalTube
/--
info: 'TopComb.exists_diffeomorph_invariant_normalTube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_diffeomorph_invariant_normalTube

#check @TopComb.exists_equivariant_diffeomorph_normalBundle
/--
info: 'TopComb.exists_equivariant_diffeomorph_normalBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_diffeomorph_normalBundle

#check @TopComb.exists_equivariant_retraction
/--
info: 'TopComb.exists_equivariant_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_retraction
